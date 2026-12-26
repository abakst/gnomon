import DarkCorners.Trace.Temporal
import Lean

/-!
# `action%`, `atom%` and `gstep%`

`action% fun s s' => …` makes an `Action` from a Lean relation between a
state `s` and the next state `s'`. A read of a phenomenon is written
`s .name` (the value now) or `s' .name` (the value at the next instant).

`atom% fun s => …` is the short form for an action that reads one state.

Each of the two can also read a ghost, as the first variable:
`action% fun g s s' => …` and `atom% fun g s => …`. The type of the ghost comes
from the expected type, `Action Sig G`. The ghost is not a phenomenon, and it is
not in the scope.

`gstep% (init := e) fun g s s' => …` makes a `GStep`, the update of a ghost: its
first value is `e`, and the body is its next value.

The elaborator calculates three fields:

- `scope`: the phenomena that the body reads.
- `depends`: the proof that the body reads only those phenomena.
- `term`: the body as data (`DarkCorners.IR`), for reports and tools. If the
  body uses an operator that the translation does not know, the term is one
  literal: the Lean term as Lean prints it, on one line. In a term, the ghost
  has the name `$ghosts`, and its field `x` has the name `$ghosts.x`. The
  application of a definition is the name of the definition with its explicit
  arguments.

A statement has one ghost. To have more than one value, make the ghost a
structure: each field is then a ghost with its own name. Or make a `GStep` for
each one, and use `GStep.prod`.

If the translation needs the content of a definition, a field or a parameter,
the term is `(as short full)`. `short` is for a reader. `full` is for a tool that
must know the meaning (`DarkCorners.Alloy`): it has no definitions, and each
parameter has its value.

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
    let takesState := e.getAppArgs.any (fun a => a.isFVarOf s || a.isFVarOf s')
    -- a field of a structure that is a function of a state, as `GStep.next`
    if let .proj _ i x := e.getAppFn then
      if takesState then
        if let some f ← projectCore? (← whnf x) i then
          return .visit (f.beta e.getAppArgs)
    if e.getAppFn.isConst && takesState then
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

/-- The operators that have a meaning in a term. The name of a definition must
not be one of them. -/
def reservedOps : List String :=
  ["forall", "iff", "=>", "unless", "or", "and", "not", "always", "eventually", "next",
   "=", "<=", "<", "++", "+", "ite", "min", "max", "mk", "cons", "nil", "some", "none",
   "true", "false", "Char", "Nat", "Bool", "List", "Option", "informal", "ghost", "ghosted",
   "-", "as", "the", "fields", "field", "unknown", "prod", readMark]

/-- The operator that marks a value of a parameter in the result of `toIR`. Its
argument is an index in `Mode.values`. -/
def valueMark : String := "%value"

/-- How `toIR` translates definitions. -/
structure Mode where
  /-- Replace each definition by its content, for a tool. If not, a definition
  is its name, for a reader. -/
  unfold : Bool := false
  /-- The variables outside the action: the parameters of its definition. -/
  outer : LocalContext := {}
  /-- The values of the parameters that the term has. -/
  values : IO.Ref (Array Expr)

/-- `e` is a number, a Boolean or a character that only the parameters
determine, and Lean can calculate it. -/
def isParameterValue (m : Mode) (e : Expr) : MetaM Bool := do
  if e.hasMVar || e.hasLooseBVars then return false
  unless (collectFVars {} e).fvarIds.all m.outer.contains do return false
  let env ← getEnv
  if e.getUsedConstants.any (isNoncomputable env) then return false
  let ty ← whnfR (← inferType e)
  return ty.isConstOf ``Nat || ty.isConstOf ``Bool || ty.isConstOf ``Char

/-- A Boolean term as a proposition, and a proposition as a Boolean term. -/
def truth : IR → IR
  | .app "ite" [p, .app "true" [], .app "false" []] => p
  | b => .app "=" [b, .app "true" []]

def ofTruth (p : IR) : IR := .app "ite" [p, .app "true" [], .app "false" []]

/-- Replace a variable in a term. -/
partial def substVar (x : String) (v : IR) : IR → IR
  | .var y => if x == y then v else .var y
  | .primed y => .primed y
  | .lit t => .lit t
  | .app op args => .app op (args.map (substVar x v))

/-- The name of the definition `c` in a term: its last part, or its full name
if the last part has a meaning in a term. `none` if there is no such name, or if
`c` is not a definition that a person names. -/
def definitionName? (c : Name) : MetaM (Option String) := do
  let env ← getEnv
  let some info := env.find? c | return none
  unless info matches .defnInfo _ | .opaqueInfo _ do return none
  if c.isInternalDetail || (← isMatcher c) || isAuxRecursor env c || isNoConfusion env c then
    return none
  -- the operation of a class, such as `*`, reads better as Lean prints it
  if let some proj ← getProjectionFnInfo? c then
    if proj.fromClass then return none
  let .str _ short := c | return none
  if !reservedOps.contains short then return some short
  let full := c.toString
  return if reservedOps.contains full then none else some full

/-- Translate the body. Fail if the body uses an operator that is not known.
A read of a phenomenon is `readMark` with the constant: its name is given
later. -/
partial def toIR (m : Mode) (s s' : FVarId) (e : Expr) : MetaM IR := do
  let e := e.consumeMData.headBeta
  if m.unfold then
    if let some t ← boolIR? e then return t
  match_expr e with
  | And a b => return .app "and" [← toIR m s s' a, ← toIR m s s' b]
  | Or a b => return .app "or" [← toIR m s s' a, ← toIR m s s' b]
  | Not a => return .app "not" [← toIR m s s' a]
  | Iff a b => return .app "iff" [← toIR m s s' a, ← toIR m s s' b]
  | Eq _ a b => return .app "=" [← toIR m s s' a, ← toIR m s s' b]
  | Ne _ a b => return .app "not" [.app "=" [← toIR m s s' a, ← toIR m s s' b]]
  | True => return .lit "true"
  | False => return .lit "false"
  | HAppend.hAppend _ _ _ _ a b => return .app "++" [← toIR m s s' a, ← toIR m s s' b]
  | HAdd.hAdd _ _ _ _ a b => return .app "+" [← toIR m s s' a, ← toIR m s s' b]
  | LE.le _ _ a b => return .app "<=" [← toIR m s s' a, ← toIR m s s' b]
  | LT.lt _ _ a b => return .app "<" [← toIR m s s' a, ← toIR m s s' b]
  | GE.ge _ _ a b => return .app "<=" [← toIR m s s' b, ← toIR m s s' a]
  | GT.gt _ _ a b => return .app "<" [← toIR m s s' b, ← toIR m s s' a]
  | HSub.hSub ty _ _ _ a b =>
    unless (← whnfR ty).isConstOf ``Nat do throwError "cannot export {e}"
    return .app "-" [← toIR m s s' a, ← toIR m s s' b]
  | Min.min _ _ a b => return .app "min" [← toIR m s s' a, ← toIR m s s' b]
  | Max.max _ _ a b => return .app "max" [← toIR m s s' a, ← toIR m s s' b]
  | ite _ c _ a b => return .app "ite" [← toIR m s s' c, ← toIR m s s' a, ← toIR m s s' b]
  | Char.ofNat n =>
    match n.nat? <|> n.rawNatLit? with
    | some k => return .lit s!"'{Char.ofNat k}'"
    | none => throwError "cannot export {e}"
  | _ =>
    if e.isArrow then
      return .app "=>" [← toIR m s s' e.bindingDomain!, ← toIR m s s' e.bindingBody!]
    -- a quantifier over a value: the bound variable keeps its name
    if e.isForall then
      return ← withLocalDeclD e.bindingName! e.bindingDomain! fun x => do
        let body ← toIR m s s' (e.bindingBody!.instantiate1 x)
        return .app "forall" [.var (toString e.bindingName!), ← typeIR e.bindingDomain!, body]
    if e.isFVar then
      if m.unfold && (← isParameterValue m e) then return ← value e
      return .var ((← e.fvarId!.getUserName).toString (escape := false))
    if let some k := e.nat? <|> e.rawNatLit? then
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
        return .app c.getString! (← fields.toList.mapM (toIR m s s'))
    if m.unfold then return ← unfolded e
    -- the names of a pattern, as in `fun ⟨a, b⟩ s => …`: `a` is a field
    if (← matchMatcherApp? e).isSome then
      let e' ← whnfCore e
      if e' != e then return ← toIR m s s' e'
    if let .proj S i x := e then
      if let .var x ← toIR m s s' x then
        return .var s!"{x}.{(getStructureFields (← getEnv) S)[i]!}"
    if let .const c _ := e.getAppFn then
      -- a field of a variable, such as a field of the ghost
      if let some proj ← getProjectionFnInfo? c then
        if !proj.fromClass && e.getAppNumArgs == proj.numParams + 1 then
          if let .var x ← toIR m s s' e.appArg! then return .var s!"{x}.{c.getString!}"
      -- the application of a definition, with its explicit arguments
      if let some name ← definitionName? c then
        let args := e.getAppArgs
        let info ← getFunInfoNArgs e.getAppFn args.size
        let mut out := #[]
        for h : i in [0:args.size] do
          let explicit := (info.paramInfo[i]?.map (·.isExplicit)).getD true
          if explicit && !(← isType args[i]) && !(← isProof args[i]) then
            out := out.push (← toIR m s s' args[i])
        return .app name out.toList
    throwError "cannot export {e}"
where
  value (e : Expr) : MetaM IR := do
    let i ← m.values.modifyGet fun vs => (vs.size, vs.push e)
    return .app valueMark [.lit (toString i)]
  /-- The operations of `Bool`, with those of propositions. -/
  boolIR? (e : Expr) : MetaM (Option IR) := do
    let sub := toIR m s s'
    match_expr e with
    | and a b => return some (ofTruth (.app "and" [truth (← sub a), truth (← sub b)]))
    | or a b => return some (ofTruth (.app "or" [truth (← sub a), truth (← sub b)]))
    | not a => return some (ofTruth (.app "not" [truth (← sub a)]))
    | Decidable.decide p _ => return some (ofTruth (← sub p))
    | BEq.beq ty _ a b =>
      -- for these types, `==` is equality
      let ty ← whnfR ty
      unless ty.isConstOf ``Nat || ty.isConstOf ``Bool || ty.isConstOf ``Char do
        throwError "cannot export {e}"
      return some (ofTruth (.app "=" [← sub a, ← sub b]))
    | Eq ty a b =>
      let ty ← whnfR ty
      if ty.isProp then return some (.app "iff" [← sub a, ← sub b])
      if isStructure (← getEnv) (ty.getAppFn.constName?.getD .anonymous) then
        throwError "cannot export an equality of structures: {e}"
      if b.isConstOf ``Bool.true then return some (truth (← sub a))
      return none
    | Nat.succ a => return some (.app "+" [← sub a, .lit "1"])
    | _ => return none
  /-- If `e` selects a value with `if` or `match`, translate each value with
  `k`. A `match` can select by a Boolean or by an option. -/
  branch? (e : Expr) (k : Expr → MetaM IR) : MetaM (Option IR) := do
    if e.isAppOfArity ``ite 5 then
      let args := e.getAppArgs
      return some (.app "ite" [← toIR m s s' args[1]!, ← k args[3]!, ← k args[4]!])
    let some app ← matchMatcherApp? e | return none
    for h : i in [0:app.discrs.size] do
      let d := app.discrs[i]
      let d' ← whnfCore d
      if (← isConstructorApp? d').isSome then continue
      let with' (v : Expr) : MetaM Expr := do
        let e := { app with discrs := app.discrs.set! i v }.toExpr
        whnfCore e
      let ty ← whnfR (← inferType d)
      match_expr ty with
      | Bool =>
        return some (.app "ite" [truth (← toIR m s s' d'),
          ← k (← with' (mkConst ``Bool.true)), ← k (← with' (mkConst ``Bool.false))])
      | Option a =>
        let us := ty.getAppFn.constLevels!
        let x := s!"%{← mkFreshId}"
        let some' ← withLocalDeclD (.mkSimple x) a fun v => do
          k (← with' (mkApp2 (mkConst ``Option.some us) a v))
        let d ← toIR m s s' d'
        return some (.app "ite" [.app "=" [d, .app "none" []],
          ← k (← with' (mkApp (mkConst ``Option.none us) a)), substVar x (.app "the" [d]) some'])
      | _ =>
        let some v ← constructor? d' | throwError "cannot export the match {e}"
        let e ← with' v
        if let some t ← branch? e k then return some t
        return some (← k e)
    return none
  /-- `e` as the application of a constructor, if its definitions give one. -/
  constructor? (e : Expr) : MetaM (Option Expr) := do
    let e ← whnfCore e
    if (← isConstructorApp? e).isSome then return some e
    match ← unfoldDefinition? e with
    | some e => constructor? e
    | none => return none
  /-- A field of the structure `x`. `field` makes the field of a structure. -/
  fieldIR (x : Expr) (field : Expr → Expr) : MetaM IR := do
    let x ← whnfCore x
    if (← isConstructorApp? x).isSome then
      -- the projection of a constructor
      let e := field x
      let e := (← unfoldDefinition? e).getD e
      return ← toIR m s s' (← whnfCore e)
    if let some t ← branch? x (fun b => fieldIR b field) then return t
    match ← unfoldDefinition? x with
    | some x => fieldIR x field
    | none => throwError "cannot export {field x}"
  /-- Translate a term with its definitions replaced by their contents. -/
  unfolded (e : Expr) : MetaM IR := do
    if ← isParameterValue m e then return ← value e
    let e' ← whnfCore e
    if e' != e then return ← toIR m s s' e'
    if let some t ← branch? e (toIR m s s') then return t
    if let .proj S i x := e then return ← fieldIR x (.proj S i)
    if let .const c _ := e.getAppFn then
      if let some proj ← getProjectionFnInfo? c then
        if !proj.fromClass && e.getAppNumArgs == proj.numParams + 1 then
          return ← fieldIR e.appArg! (mkApp e.appFn!)
    match ← unfoldDefinition? e with
    | some e => toIR m s s' e
    | none => throwError "cannot export {e}"

/-- A field of a ghost, or the whole ghost if it has no fields. -/
structure Leaf where
  /-- Its name in a term. -/
  name : String
  type : Expr
  /-- Its value in a ghost. -/
  get : Expr → MetaM Expr

/-- Replace a ghost of type `ty` by a variable for each of its fields. `k` gets
the ghost that is made from the variables. -/
partial def withLeaves {α : Type} (name : String) (ty : Expr) (get : Expr → MetaM Expr)
    (k : Expr → Array Leaf → MetaM α) : MetaM α := do
  let ty' ← whnfD ty
  let env ← getEnv
  let single := withLocalDeclD (.mkSimple name) ty fun x => k x #[⟨name, ty, get⟩]
  let .const S us := ty'.getAppFn | single
  unless isStructure env S do return ← single
  let ctor := getStructureCtor env S
  let made := mkAppN (mkConst ctor.name us) ty'.getAppArgs
  -- a structure with a proof is one value
  let hasProof ← forallTelescope (← inferType made) fun xs _ => xs.anyM isProof
  if hasProof then return ← single
  let rec go (fields : List Name) (made : Expr) (leaves : Array Leaf) : MetaM α := do
    match fields with
    | [] => k made leaves
    | f :: fs =>
      let .forallE _ fieldTy _ _ ← whnf (← inferType made) | throwError "cannot export the type {ty}"
      withLeaves s!"{name}.{f}" fieldTy (fun e => do mkProjection (← get e) f) fun x more =>
        go fs (mkApp made x) (leaves ++ more)
  go (getStructureFields env S).toList made #[]

/-- The Lean syntax that makes a term again. `name` is the identifier of the
function that gives the name of a phenomenon. `values` has the parameters: Lean
calculates each one when it makes the term. -/
partial def quoteIR (name : Ident) (values : Array Expr) : IR → TermElabM (TSyntax `term)
  | .var n => `(DarkCorners.IR.var $(quote n))
  | .primed n => `(DarkCorners.IR.primed $(quote n))
  | .lit t => `(DarkCorners.IR.lit $(quote t))
  | .app op args => do
    if op == readMark then
      if let [.lit c, .lit prime] := args then
        if prime.isEmpty then
          return ← `(DarkCorners.IR.var ($name $(mkCIdent c.toName)))
        else
          return ← `(DarkCorners.IR.primed ($name $(mkCIdent c.toName)))
    if op == valueMark then
      if let [.lit i] := args then
        let e := values[i.toNat!]!
        let v ← exprToSyntax e
        let ty ← whnfR (← inferType e)
        if ty.isConstOf ``Bool then return ← `(DarkCorners.IR.app (toString ($v : Bool)) [])
        if ty.isConstOf ``Char then
          return ← `(DarkCorners.IR.lit ("'" ++ String.singleton $v ++ "'"))
        return ← `(DarkCorners.IR.lit (toString ($v : Nat)))
    let as ← args.toArray.mapM (quoteIR name values)
    `(DarkCorners.IR.app $(quote op) [$as,*])

/-- The number of variables of `fun x y … => …`, or `none` if the term does not
have this form. -/
partial def binderCount? (t : Syntax) : TermElabM (Option Nat) := do
  match t with
  | `(($t)) => binderCount? t
  | `(fun $bs* => $body) =>
    let (vars, _, _) ← liftMacroM <| expandFunBinders bs body
    return some (vars.size + ((← binderCount? body).getD 0))
  | _ => return none

/-- The names of the variables of `fun x y … => …`. -/
def lambdaNames : Expr → List Name
  | .lam n _ b _ => n :: lambdaNames b
  | _ => []

/-- What `elabRelation` calculates from the function of the user. -/
structure Relation where
  /-- The function of the ghost, the state and the next state. -/
  fn : Term
  /-- The phenomena that the body reads, as a term of type `PhenSet Sig`. -/
  scope : Term
  /-- The proof that the body reads only those phenomena. -/
  depends : Term
  /-- The body as data. -/
  term : IR
  /-- For the update of a ghost: each field with its type, its first value and
  its next value. -/
  fields : IR

/-- Text on one line. -/
def oneLine (text : String) : String :=
  String.ofList (text.toList.foldl (fun acc c =>
    if c.isWhitespace then (if acc.head? == some ' ' then acc else ' ' :: acc)
    else c :: acc) []).reverse

/-- A term as data for a reader, or one literal if the translation does not know
it. -/
def irOrText (m : Mode) (s s' : FVarId) (e : Expr) : MetaM IR := do
  try
    toIR { m with unfold := false } s s' e
  catch _ =>
    let text := oneLine (toString (← ppExpr e))
    return .lit (text.replace s!"«{ghostName}»" ghostName)

/-- The common part of `action%`, `atom%` and `gstep%`. `t` is a function of the
ghost, if `ghost` is true, and of `arity` states. Its result has the type
`result`. `init` is the first value, for the update of a ghost. -/
def elabRelation (t : Syntax) (sig G result : Expr) (ghost : Bool) (arity : Nat)
    (values : IO.Ref (Array Expr)) (init : Option Expr := none) :
    TermElabM Relation := do
  -- The type of a state, with the phenomenon type of `sig` calculated.
  -- Then `s .name` finds the constructor `name`.
  let phen ← whnf (← mkAppM ``Signature.Phenomenon #[sig])
  let den ← mkAppM ``Signature.denotation #[sig]
  let snap ← withLocalDeclD `p phen fun p => mkForallFVars #[p] (mkApp den p)
  let relTy ← if arity == 2 then mkArrow snap (← mkArrow snap result) else mkArrow snap result
  let relTy ← if ghost then mkArrow G relTy else pure relTy
  let rel ← elabTermEnsuringType t relTy
  synthesizeSyntheticMVarsNoPostponing
  let rel ← instantiateMVars rel
  -- The variables have the names that the user gave them.
  let names := lambdaNames rel
  let named (i : Nat) (default : Name) : Name := (names[i]?).getD default
  let first := if ghost then 1 else 0
  let mode : Mode := { outer := ← getLCtx, values }
  let (fn, reads, term, fields) ←
    withLocalDeclD (if ghost then named 0 `g else `g) G fun g =>
    withLocalDeclD (named first `s) snap fun state =>
    withLocalDeclD (if arity == 2 then named (first + 1) `s' else `s') snap fun next => do
      let s := state.fvarId!
      let s' := next.fvarId!
      -- Give the user's function the variables that it takes.
      let args := (if ghost then #[g] else #[]) ++ #[state] ++ (if arity == 2 then #[next] else #[])
      let body ← expandHelpers s s' (rel.beta args)
      let reads ← collectReads s s' body
      -- In the term, the ghost has the same name in each part of a statement.
      let short ← withLCtx ((← getLCtx).setUserName g.fvarId! (.mkSimple ghostName))
        (← getLocalInstances) do irOrText mode s s' body
      -- The term for a tool: a variable for each field of the ghost.
      let full := { mode with unfold := true }
      let (term, fields) ← withLeaves ghostName G pure fun ghost leaves => (do
        let body := body.replaceFVar g ghost
        match init with
        | none =>
          let term ← try
              let t ← toIR full s s' body
              pure (if t.render == short.render then short else .app "as" [short, t])
            catch _ => pure short
          return (term, .app "fields" [])
        | some init =>
          let fields ← try
              let fields ← leaves.toList.mapM fun l => do
                return .app "field" [.var l.name, ← typeIR l.type,
                  ← toIR full s s' (← l.get init), ← toIR full s s' (← l.get body)]
              pure (.app "fields" fields)
            catch err =>
              pure (.app "unknown" [.lit (oneLine (← err.toMessageData.toString))])
          return (short, fields) : MetaM (IR × IR))
      return (← mkLambdaFVars #[g, state, next] body, reads, term, fields)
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
  let dependsStx ← if reads.isEmpty then
      `(by intros; rfl)
    else
      `(by
        intro g s₁ s₁' s₂ s₂' h h'
        simp only [$eqs,*])
  return { fn := ⟨← exprToSyntax fn⟩, scope := scopeStx, depends := dependsStx, term,
           fields }

/-- `action%` and `atom%`. `arity` is the number of states that the user's
function takes: 2 for `action%`, 1 for `atom%`. If the expected type is a
formula (`Ltl Sig G`), the result is the formula `.action` of the action. -/
partial def elabAction (t : Syntax) (expectedType : Expr) (arity : Nat) : TermElabM Expr := do
  let ty ← whnfR expectedType
  let (sig, G) ← match_expr ty with
    | Action sig G => pure (sig, ← instantiateMVars G)
    | Ltl sig G =>
      let a ← elabAction t (← mkAppM ``Action #[sig, G]) arity
      return ← mkAppM ``Ltl.action #[a]
    | _ => throwError "the expected type must be `Action Sig`, `Action Sig G` or `Ltl Sig G`, not{indentExpr ty}"
  if G.getAppFn.isMVar then tryPostpone
  let isUnit := G.isConstOf ``Unit
  let ghost ← match ← binderCount? t with
    | some n => pure (decide (n > arity))
    | none => pure !(G.getAppFn.isMVar || isUnit)
  let values ← IO.mkRef #[]
  let r ← elabRelation t sig G (mkSort Level.zero) ghost arity values
  let name := mkIdent `phenomenonName
  let term ← quoteIR name (← values.get) r.term
  let stx ← `(Action.mk $(r.fn) $(r.scope) $(r.depends) (fun $name => $term))
  elabTermEnsuringType stx expectedType

/-- `action% fun s s' => …` or `action% fun g s s' => …`: see the module
documentation. -/
elab "action% " t:term : term <= expectedType =>
  elabAction t expectedType 2

/-- `atom% fun s => …` or `atom% fun g s => …`: an action that reads one
state. -/
elab "atom% " t:term : term <= expectedType =>
  elabAction t expectedType 1

/-- `gstep% (init := e) fun g s s' => …`: the update of a ghost. See the module
documentation. -/
elab "gstep% " "(" &"init" " := " init:term ")" t:term : term <= expectedType => do
  let ty ← whnfR expectedType
  let (sig, G) ← match_expr ty with
    | GStep sig G => pure (sig, ← instantiateMVars G)
    | _ => throwError "the expected type must be `GStep Sig G`, not{indentExpr ty}"
  let init ← elabTermEnsuringType init G
  synthesizeSyntheticMVarsNoPostponing
  let init ← instantiateMVars init
  -- the first value reads no state
  let none := (⟨.anonymous⟩ : FVarId)
  let values ← IO.mkRef #[]
  let r ← elabRelation t sig G G true 2 values init
  let initTerm ← irOrText { values } none none init
  let name := mkIdent `phenomenonName
  let term ← quoteIR name (← values.get) (.app "ghost" [initTerm, r.term, r.fields])
  let stx ← `(GStep.mk $(← exprToSyntax init) $(r.fn) $(r.scope) $(r.depends)
    (fun $name => $term))
  elabTermEnsuringType stx expectedType

/-- The stored term of an action or of a formula as text, with the names of the phenomena
from the signature. -/
unsafe def exportActionUnsafe (action : Expr) : MetaM String := do
  let name (sig : Expr) := mkAppM ``Signature.phenomenonName #[sig]
  let term ← match_expr ← whnfR (← inferType action) with
    | Action sig _ => mkAppM ``Action.term #[action, ← name sig]
    | Ltl sig _ => mkAppM ``Ltl.term #[← name sig, action]
    | _ => throwError "cannot export: not an action and not a formula"
  let text ← mkAppM ``DarkCorners.IR.render #[term]
  evalExpr String (mkConst ``String) (← instantiateMVars text)

@[implemented_by exportActionUnsafe]
opaque exportAction (action : Expr) : MetaM String

/-- `#export a`: show the stored term of the action or formula `a` as text. -/
elab "#export " t:term : command =>
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    logInfo (← exportAction (← instantiateMVars e))

end DarkCorners.Trace
