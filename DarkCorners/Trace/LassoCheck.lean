module

public import DarkCorners.Trace.Lasso
public import DarkCorners.Problems.Basic
public meta import DarkCorners.Trace.Lasso
public meta import Lean

/-!
# `lasso_check`

`lasso_check` proves a goal about the statements that a lasso satisfies. The
goal is made from `Holds ⟨i, l.trace⟩ stmts ks`, `l.trace.satisfies φ`,
`(Temporal.ghosted st body).holds l.trace`, and the operators "and" and "not".

The tactic has three steps:

1. It finds the definitions that the goal uses, and the definitions that
   those use, if they are not from this library, Lean or Mathlib: the
   problems, the tables, the formulas and the updates of the ghosts of the
   example. It does not unfold a lasso, a state or a trace.
2. `simp only` with those definitions and a fixed set of lemmas. The lemmas
   change each statement into its check of a finite number of instants
   (`Lasso.satisfies_iff`, `Lasso.ghosted_iff`) and unfold the check. For a
   statement with a ghost, `decide` proves the condition that the ghost has the
   same value at the start of the loop and after one turn. So the type of the
   ghost must have a decidable equality. If the condition is false, the lasso
   is not sufficient for the ghost: write one more turn of the loop in `pre`.
   Before this step, a statement of a different signature (`Stmt.subst`)
   becomes the first statement for the lasso with the phenomena of that
   signature only (`Lasso.restrict`).
3. `decide` for each part of the conjunction that is left. For a part "not
   all of these are true", `decide` for the first one that is false.

`lasso_check [d₁, d₂, …]` gives more definitions or lemmas to step 2.

The tactic is not a part of what a person must trust: the kernel checks the
proof that it makes.
-/

public meta section

open Lean Meta Elab Tactic

namespace DarkCorners.Trace

/-- The roots of the modules whose definitions the tactic does not unfold. -/
def lassoLibraryRoots : List Name :=
  [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `DarkCorners]

/-- The definition `c` is from the example: its module is not of the library,
of Lean or of Mathlib. -/
def fromExample (c : Name) : MetaM Bool := do
  let env ← getEnv
  match env.getModuleIdxFor? c with
  | none => return true
  | some idx =>
    let module := env.header.moduleNames[idx.toNat]!
    return !lassoLibraryRoots.contains module.getRoot

/-- The head of the result type of `c` is one of `heads`. -/
def resultHeadIn (c : Name) (heads : List Name) : MetaM Bool := do
  let info ← getConstInfo c
  forallTelescopeReducing info.type fun _ r => do
    let r ← whnfR r
    return match r.getAppFn with
      | .const n _ => heads.contains n
      | _ => false

/-- The definitions to unfold: those that `e` uses, and those that they use. -/
partial def lassoDefinitions (e : Expr) : StateT NameSet MetaM Unit := do
  for c in e.getUsedConstants do
    if (← get).contains c then continue
    let some info := (← getEnv).find? c | continue
    let .defnInfo d := info | continue
    if c.isInternalDetail || (← isInstance c) || (← isMatcher c) then continue
    unless ← fromExample c do continue
    if ← resultHeadIn c [``Lasso, ``Trace] then continue
    modify (·.insert c)
    lassoDefinitions d.value

/-- `decide` for one part of a disjunction: the first part that is true. -/
syntax "lasso_some" : tactic
macro_rules
  | `(tactic| lasso_some) =>
    `(tactic| first | decide | (apply Or.inl; decide) | (apply Or.inr; lasso_some))

/-- A goal "not all of these are true": Lean cannot always find how to decide
a long conjunction. So the tactic shows one part that is false. -/
syntax "lasso_some_false" : tactic
macro_rules
  | `(tactic| lasso_some_false) => `(tactic| (simp only [not_and_or]; lasso_some))

/-- `lasso_check`: see the module documentation. -/
syntax (name := lassoCheck) "lasso_check" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

@[tactic lassoCheck] def evalLassoCheck : Tactic := fun stx => do
  let extra : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) :=
    match stx with
    | `(tactic| lasso_check [$ds,*]) => ds.getElems
    | _ => #[]
  let goal ← instantiateMVars (← getMainTarget)
  let (_, names) ← (lassoDefinitions goal).run {}
  let mut lemmas := extra
  for c in names.toList do
    let id := mkCIdent c
    lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| $id:ident))
  -- the statements of a different signature: before the formulas are read
  evalTactic (← `(tactic|
    set_option linter.unusedSimpArgs false in
      try simp only [
        holds_union, holds_insert, holds_singleton,
        Stmt.formal, Stmt.informal, Stmt.ofLtl,
        Lasso.stmt_satisfies, satisfies_formula, Lasso.formal_satisfies, Lasso.informal_satisfies,
        KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, Table.sum,
        Function.comp_apply, Stmt.subst, Formula.map, Statement.subst, Lasso.satisfies_subst,
        and_assoc, $lemmas,*]))
  evalTactic (← `(tactic|
    set_option linter.unusedSimpArgs false in
      simp (disch := decide) only [
        holds_union, holds_insert, holds_singleton,
        Stmt.formal, Stmt.informal, Stmt.ofLtl,
        Ltl.formalism_satisfies, Models.satisfies, satisfies_formula,
        KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, Table.sum,
        Temporal.ofLtl_holds, Lasso.satisfies_iff, Lasso.ghosted_iff,
        Ltl.within_or, Ltl.within_implies, Ltl.within,
        forall_eq_some_iff, forall_some_eq_iff,
        and_assoc, $lemmas,*]))
  for g in ← getUnsolvedGoals do
    let t ← instantiateMVars (← g.getType)
    if (t.find? (·.isConstOf ``Temporal.ghosted)).isSome then
      throwError "lasso_check: a statement with a ghost is left. The ghost does not have the \
        same value at the start of the loop and after one turn, or Lean cannot decide the \
        equality of two values of the ghost (give its type `deriving DecidableEq`)."
    if (t.find? (·.isConstOf ``Ltl.sat)).isSome || (t.find? (·.isConstOf ``Temporal.holds)).isSome then
      throwError "lasso_check: a statement is left that is not a formula for a lasso:{indentExpr t}"
  evalTactic (← `(tactic| all_goals (and_intros <;> first | decide | lasso_some_false)))

end DarkCorners.Trace
