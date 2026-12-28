module

public import DarkCorners.Alloy.Run
public import DarkCorners.Trace.LassoCheck
public meta import DarkCorners.Trace.LassoCheck

/-!
# An instance of Alloy as a behavior that Lean checks

Alloy gives an instance for a query: a finite sequence of states with a loop
back. This file writes the instance as a `Lasso` of the library, with a
theorem: the behavior of the lasso is an instance of the query
(`Alloy.Query.FoundAt`). The tactic `alloy_check` proves the theorem, and the
kernel checks the proof.

So a result "Alloy found a behavior" becomes a theorem of Lean. It does not
depend on the export, on Alloy, or on the code that reads the instance: if
one of them is wrong, the theorem has no proof and the build fails.

A result "Alloy found nothing" does not become a theorem. It is true within
the bounds only.

## The parts

- `Alloy.witnessText`: the Lean text of a lasso and its theorem, from an
  instance.
- `alloy_check`: the tactic. It calculates the lists of statements of the
  query, and then uses `lasso_check`.
- `alloy_module% e`: the module `e` with its Lean text, for a generator.

## Limits

- The statements are formulas of `Ltl` or `Temporal` (`lasso_check`).
- A ghost is not read from the instance. Lean calculates its history from the
  behavior.
- The informal statements get the interpretation that the generator gives.
-/

public section

open DarkCorners

namespace Alloy

/-! ## Values -/

/-- The Lean term of a value of a sort. -/
private def atomTerm : Ty → String → Except String String
  | .bool, "True" => pure "true"
  | .bool, "False" => pure "false"
  | .nat, n => if !n.isEmpty && n.all Char.isDigit then pure n else throw s!"{n} is not a natural number"
  | .char, a =>
    match a.toList with
    | ['C', '_', c] => pure s!"'{c}'"
    | 'C' :: '_' :: 'u' :: ds => pure s!"(Char.ofNat {String.ofList ds})"
    | _ => throw s!"the character {a} is not in the statements"
  | _, a => throw s!"the export does not know the value {a}"

/-- The Lean term of the value of a field. -/
def valueTerm (ty : Ty) (v : Tuples) : Except String String :=
  match ty, v with
  | .option _, [] => pure "none"
  | .option t, [[a]] => do return s!"(some {← atomTerm t a})"
  | .list t, ts => do
    let pairs ← ts.mapM fun
      | [i, a] => do return (i.toNat!, ← atomTerm t a)
      | _ => throw "a list with a wrong form"
    let sorted := pairs.toArray.qsort (·.1 < ·.1)
    return "[" ++ ", ".intercalate (sorted.toList.map (·.2)) ++ "]"
  | t, [[a]] => atomTerm t a
  | _, _ => throw "a field with a wrong form"

/-- How a generator writes Lean text for a signature. -/
structure Names (Sig : Signature) where
  /-- The Lean term of the signature. -/
  sig : String
  /-- The Lean pattern of a phenomenon. -/
  pattern : Sig.Phenomenon → String
  /-- The Lean term of the table of statements. -/
  stmts : String
  /-- The Lean term of the interpretation of the informal statements. -/
  interpretation : String

variable {Sig : Signature} [Typed Sig]

/-- The Lean term of a state. -/
def stateTerm (names : Names Sig) (s : InstanceState) : Except String String := do
  let cases ← (Report.phenomena Sig).mapM fun p => do
    let field := s!"World.{sanitize (Sig.phenomenonName p)}"
    let some v := s.field field | throw s!"the instance has no field {field}"
    let term ← (valueTerm (Typed.hasTy p).ty v).mapError fun e => s!"{field}: {e}"
    return s!"| {names.pattern p} => {term}"
  return s!"(fun p => match p with {" ".intercalate cases})"

/-- The Lean term of the lasso of an instance. -/
def lassoTerm (names : Names Sig) (i : Instance) : Except String String := do
  let states ← i.states.mapM (stateTerm names)
  let pre := states.take i.loop
  let first :: rest := states.drop i.loop | throw "the loop has no state"
  let list (l : List String) := "[" ++ ",\n     ".intercalate l ++ "]"
  return s!"  pre := {list pre}\n  first := {first}\n  rest := {list rest}"

/-- The Lean text for one instance: the lasso `name`, and the theorem
`name_found`. `module` is the Lean term of the module, and `place` is the
place of the query in it. -/
def witnessText (names : Names Sig) (name comment module : String) (place : Nat) (i : Instance) :
    Except String String := do
  return s!"/-- {comment} -/\ndef {name} : Lasso {names.sig} where\n{← lassoTerm names i}\n\n" ++
    s!"theorem {name}_found :\n    (({module}).query {place}).FoundAt {names.stmts}\n" ++
    s!"      (⟨{names.interpretation}, {name}.trace⟩ : Structure {names.sig} (Trace {names.sig})) := by\n" ++
    "  alloy_check\n"

end Alloy

/-- `alloy_module% e` is the pair of `e` and its Lean text. -/
syntax "alloy_module% " term : term

macro_rules
  | `(alloy_module% $e) => do
    let text := (e.raw.reprint.getD "").trimAscii.toString
    `(($e, $(Lean.quote text)))

end

public meta section

open Lean Meta Elab Tactic

namespace Alloy

/-- Replace each list of statements of the goal by its value: a list that
is written out. -/
def evalKeyLists (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    -- an application with each argument: the last one is the list
    let .const c _ := e.getAppFn | return .continue
    if c != ``Holds && c != ``Alloy.NoneHold then return .continue
    if e.getAppNumArgs != (← getConstInfo c).type.getForallArity then return .continue
    return .done (mkApp e.appFn! (← Meta.reduce e.appArg!)))

/-- `alloy_check` proves that the behavior of a lasso is an instance of a
query: a goal `q.FoundAt stmts ⟨i, l.trace⟩`. -/
syntax (name := alloyCheck) "alloy_check" : tactic

@[tactic alloyCheck] def evalAlloyCheck : Tactic := fun _ => do
  evalTactic (← `(tactic| unfold Alloy.Query.FoundAt))
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  replaceMainGoal [← g.change (← evalKeyLists t)]
  evalTactic (← `(tactic| simp only [Alloy.NoneHold, and_true]))
  evalTactic (← `(tactic| lasso_check [Alloy.holds_cons, Alloy.holds_nil]))

end Alloy

end
