import DarkCorners.Trace.Basic
import Lean

/-!
# `action%` and `atom%`

`action% fun s s' => …` makes an `Action` from a Lean relation between a
state `s` and the next state `s'`. A read of a phenomenon is written
`s .name` (the value now) or `s' .name` (the value at the next instant).

`atom% fun s => …` is the short form for an action that reads one state.

The elaborator calculates three fields:

- `scope`: the phenomena that the body reads.
- `depends`: the proof that the body reads only those phenomena.
- `term`: the body as data (`DarkCorners.IR`), for reports and tools. If the
  body uses an operator that the translation does not know, the term is one
  literal: the Lean term as Lean prints it, on one line.

# `#export`

`#export a` shows the stored term of the action `a` as text, for tools. The
names of the phenomena are those of the signature, as in a report. Nothing
proves that the text and `holds` have the same meaning.
-/

open Lean Meta Elab Term Command

namespace DarkCorners.Trace

/-- `e` is a read of a phenomenon: `s c` or `s' c`. The result is the head
variable and the argument. -/
def read? (s s' : FVarId) (e : Expr) : Option (FVarId × Expr) :=
  if e.isApp && e.appFn!.isFVarOf s then some (s, e.appArg!.consumeMData)
  else if e.isApp && e.appFn!.isFVarOf s' then some (s', e.appArg!.consumeMData)
  else none

/-- Unfold each definition that takes a state as an argument. After this
step, each read of a phenomenon is visible in the term. -/
def expandHelpers (s s' : FVarId) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let e := e.headBeta
    if (read? s s' e).isSome then
      return .done e
    if e.getAppFn.isConst && e.getAppArgs.any (fun a => a.isFVarOf s || a.isFVarOf s') then
      match ← unfoldDefinition? e with
      | some e' => return .visit e'.headBeta
      | none => throwError "action%: cannot find the phenomena that{indentExpr e}\nreads"
    return .continue e)

/-- The phenomena that the body reads, as constructor names. -/
def collectReads (s s' : FVarId) (e : Expr) : MetaM (Array Name) := do
  let reads ← IO.mkRef (#[] : Array Name)
  e.forEach fun sub => do
    if let some (_, p) := read? s s' sub then
      match p with
      | .const c _ => reads.modify fun cs => if cs.contains c then cs else cs.push c
      | _ => throwError "action%: the phenomenon in a read must be a constant, not{indentExpr p}"
  reads.get

/-- A type as data: `Char`, `Nat`, `Bool`, `List α`, `Option α`. A different
type is a literal with its Lean text. -/
partial def typeIR (t : Expr) : MetaM IR := do
  let t := (← whnfR t).consumeMData
  match_expr t with
  | Char => return .app "Char" []
  | Nat => return .app "Nat" []
  | Bool => return .app "Bool" []
  | List a => return .app "List" [← typeIR a]
  | Option a => return .app "Option" [← typeIR a]
  | _ => return .lit (toString (← ppExpr t))

/-- The operator that marks a read of a phenomenon in the result of `toIR`.
Its arguments are the name of the constant and the prime. -/
def readMark : String := "%read"

/-- Translate the body. Fail if the body uses an operator that is not known.
A read of a phenomenon is `readMark` with the constant: its name is given
later. -/
partial def toIR (s s' : FVarId) (e : Expr) : MetaM IR := do
  let e := e.consumeMData.headBeta
  match_expr e with
  | And a b => return .app "and" [← toIR s s' a, ← toIR s s' b]
  | Or a b => return .app "or" [← toIR s s' a, ← toIR s s' b]
  | Not a => return .app "not" [← toIR s s' a]
  | Iff a b => return .app "iff" [← toIR s s' a, ← toIR s s' b]
  | Eq _ a b => return .app "=" [← toIR s s' a, ← toIR s s' b]
  | Ne _ a b => return .app "not" [.app "=" [← toIR s s' a, ← toIR s s' b]]
  | True => return .lit "true"
  | False => return .lit "false"
  | HAppend.hAppend _ _ _ _ a b => return .app "++" [← toIR s s' a, ← toIR s s' b]
  | HAdd.hAdd _ _ _ _ a b => return .app "+" [← toIR s s' a, ← toIR s s' b]
  | LE.le _ _ a b => return .app "<=" [← toIR s s' a, ← toIR s s' b]
  | LT.lt _ _ a b => return .app "<" [← toIR s s' a, ← toIR s s' b]
  | Char.ofNat n =>
    match n.nat? <|> n.rawNatLit? with
    | some k => return .lit s!"'{Char.ofNat k}'"
    | none => throwError "cannot export {e}"
  | _ =>
    if e.isArrow then
      return .app "=>" [← toIR s s' e.bindingDomain!, ← toIR s s' e.bindingBody!]
    -- a quantifier over a value: the bound variable keeps its name
    if e.isForall then
      return ← withLocalDeclD e.bindingName! e.bindingDomain! fun x => do
        let body ← toIR s s' (e.bindingBody!.instantiate1 x)
        return .app "forall" [.var (toString e.bindingName!), ← typeIR e.bindingDomain!, body]
    if e.isFVar then
      return .var (toString (← e.fvarId!.getUserName))
    if let some k := e.nat? then
      return .lit (toString k)
    if let .lit (.strVal str) := e then
      return .lit (repr str).pretty
    -- a read of a phenomenon; a read of the next state has a prime
    if let some (x, .const c _) := read? s s' e then
      return .app readMark [.lit c.toString, .lit (if x == s' then "'" else "")]
    -- a constructor of an inductive type, without its type parameters
    if let .const c _ := e.getAppFn then
      if let some (.ctorInfo cv) := (← getEnv).find? c then
        let args := e.getAppArgs
        let fields := args.extract cv.numParams args.size
        return .app c.getString! (← fields.toList.mapM (toIR s s'))
    throwError "cannot export {e}"

/-- The Lean syntax that makes a term again. `name` is the identifier of the
function that gives the name of a phenomenon. -/
partial def quoteIR (name : Ident) : IR → TermElabM (TSyntax `term)
  | .var n => `(DarkCorners.IR.var $(quote n))
  | .lit t => `(DarkCorners.IR.lit $(quote t))
  | .app op args => do
    if op == readMark then
      if let [.lit c, .lit prime] := args then
        return ← `(DarkCorners.IR.var ($name $(mkCIdent c.toName) ++ $(quote prime)))
    let as ← args.toArray.mapM (quoteIR name)
    `(DarkCorners.IR.app $(quote op) [$as,*])

/-- The common part of `action%` and `atom%`. `arity` is the number of
states that the user's function takes: 2 for `action%`, 1 for `atom%`. -/
def elabAction (t : Syntax) (expectedType : Expr) (arity : Nat) : TermElabM Expr := do
  let ty ← whnfR expectedType
  let sig ← match_expr ty with
    | Action sig => pure sig
    | _ => throwError "the expected type must be `Action Sig`, not{indentExpr ty}"
  -- The type of a state, with the phenomenon type of `sig` calculated.
  -- Then `s .name` finds the constructor `name`.
  let phen ← whnf (← mkAppM ``Signature.Phenomenon #[sig])
  let den ← mkAppM ``Signature.denotation #[sig]
  let snap ← withLocalDeclD `p phen fun p => mkForallFVars #[p] (mkApp den p)
  let prop := mkSort Level.zero
  let relTy ← if arity == 2 then mkArrow snap (← mkArrow snap prop) else mkArrow snap prop
  let rel ← elabTermEnsuringType t relTy
  synthesizeSyntheticMVarsNoPostponing
  let rel ← instantiateMVars rel
  -- For `atom%`, add the next state as a second argument that is not used.
  let rel ← if arity == 2 then pure rel else
    withLocalDeclD `s snap fun s => withLocalDeclD `s' snap fun s' =>
      mkLambdaFVars #[s, s'] (mkApp rel s).headBeta
  let (holds, reads, term) ← lambdaTelescope rel fun xs body => do
    unless xs.size = 2 do
      throwError "expected a function of the form `fun s s' => …` or `fun s => …`"
    let s := xs[0]!.fvarId!
    let s' := xs[1]!.fvarId!
    let body ← expandHelpers s s' body
    let reads ← collectReads s s' body
    let term ← try
        toIR s s' body
      catch _ =>
        -- on one line
        let chars := (toString (← ppExpr body)).toList.foldl (fun acc c =>
          if c.isWhitespace then (if acc.head? == some ' ' then acc else ' ' :: acc)
          else c :: acc) []
        pure (IR.lit (String.ofList chars.reverse))
    return (← mkLambdaFVars xs body, reads, term)
  let holdsStx ← exprToSyntax holds
  let mut scopeStx ← `((∅ : PhenSet _))
  for c in reads.reverse do
    scopeStx ← `(insert $(mkCIdent c) $scopeStx)
  -- The proof of `depends`. The hypotheses `h` and `h'` say that the states
  -- agree on the scope. For each phenomenon that the body reads, they give one
  -- equation, and `simp` rewrites the reads with these equations.
  let mut eqs : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for c in reads do
    eqs := eqs.push (← `(Lean.Parser.Tactic.simpLemma| h $(mkCIdent c) (by decide)))
    eqs := eqs.push (← `(Lean.Parser.Tactic.simpLemma| h' $(mkCIdent c) (by decide)))
  let dependsStx ← `(by
    intro s₁ s₁' s₂ s₂' h h'
    first
      | exact Iff.rfl
      | simp only [$eqs,*])
  let name := mkIdent `phenomenonName
  let stx ← `(Action.mk $holdsStx $scopeStx $dependsStx (fun $name => $(← quoteIR name term)))
  elabTermEnsuringType stx expectedType

/-- `action% fun s s' => …`: see the module documentation. -/
elab "action% " t:term : term <= expectedType =>
  elabAction t expectedType 2

/-- `atom% fun s => …`: an action that reads one state. -/
elab "atom% " t:term : term <= expectedType =>
  elabAction t expectedType 1

/-- The stored term of an action as text, with the names of the phenomena
from the signature. -/
unsafe def exportActionUnsafe (action : Expr) : MetaM String := do
  let sig ← match_expr ← whnfR (← inferType action) with
    | Action sig => pure sig
    | _ => throwError "cannot export: not an action"
  let text ← mkAppM ``DarkCorners.IR.render
    #[← mkAppM ``Action.term #[action, ← mkAppM ``Signature.phenomenonName #[sig]]]
  evalExpr String (mkConst ``String) (← instantiateMVars text)

@[implemented_by exportActionUnsafe]
opaque exportAction (action : Expr) : MetaM String

/-- `#export a`: show the stored term of the action `a` as text. -/
elab "#export " t:term : command =>
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    logInfo (← exportAction (← instantiateMVars e))

end DarkCorners.Trace
