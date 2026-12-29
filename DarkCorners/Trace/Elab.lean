module

public import DarkCorners.Trace.Temporal
public meta import DarkCorners.Trace.Temporal
public meta import DarkCorners.Core.IR
public meta import Lean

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
  arguments. The term has the content of each definition that it names, for a
  reader: `(with term (define name (params x y) content) …)`. A report shows
  them below the statement. A definition of Lean or of Mathlib has no content
  there. For a tool, a `match` on a type with a finite number of values is
  one value for each of them: each constructor has no argument, or each of
  its arguments has such a type.

A statement has one ghost. To have more than one value, make the ghost a
structure: each field is then a ghost with its own name. If the structure
extends a structure, a field of the parent is a field of the ghost, with the
same name: two ghosts can share some fields and the functions that read them. Or make a `GStep` for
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

public meta section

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
   "-", "as", "the", "fields", "field", "unknown", "prod", "with", "define", "library", "params",
   "struct", "update", ":=", "let", "match", "case", "==", "!=", "fun", readMark]

/-- The operator that marks a value of a parameter in the result of `toIR`. Its
argument is an index in `Mode.values`. -/
def valueMark : String := "%value"

/-- The operator that marks the name of a definition in the result of `toIR`,
before `nameDefinitions` gives the name for a reader. The full name of the
definition follows it. -/
def definitionMark : String := "%def:"

/-- The name of the definition `c` for a reader, in a term that names the
constants `seen`: its last part. If the last part has a meaning in a term, or
if a different constant of the term has the same last part, the name has the
part before also, as in `Hist.next`. -/
def displayName (seen : Array Name) (c : Name) : String :=
  let last : Name → Option String
    | .str _ x => some x
    | _ => none
  match c with
  | .str parent short =>
    if !reservedOps.contains short && !seen.any (fun d => d != c && last d == some short) then short
    else match last parent with
      | some p => s!"{p}.{short}"
      | none => c.toString
  | _ => c.toString

/-- Give each definition of a term its name for a reader. -/
partial def nameDefinitions (seen : Array Name) : IR → IR
  | .lit t =>
    if t.startsWith definitionMark then
      .lit (displayName seen (t.drop definitionMark.length).toString.toName)
    else .lit t
  | .app op args =>
    let op := if op.startsWith definitionMark then
        displayName seen (op.drop definitionMark.length).toString.toName
      else op
    .app op (args.map (nameDefinitions seen))
  | t => t

/-- Run `k` with a different name for each of the variables `xs`: a variable
with no name, or with the name of a variable before it, gets a number. -/
def withDistinctNames {α : Type} (xs : Array Expr) (k : MetaM α) : MetaM α := do
  let mut lctx ← getLCtx
  let ids := xs.map (·.fvarId!)
  let mut used : Array String := #[]
  for d in lctx do
    unless ids.contains d.fvarId do
      used := used.push (d.userName.eraseMacroScopes.toString (escape := false))
  for x in xs do
    let base := (lctx.get! x.fvarId!).userName.eraseMacroScopes.toString (escape := false)
    let mut name := base
    let mut i := 1
    while used.contains name do
      name := s!"{base}_{i}"
      i := i + 1
    used := used.push name
    lctx := lctx.setUserName x.fvarId! (.mkSimple name)
  withLCtx lctx (← getLocalInstances) k

/-- How `toIR` translates definitions. -/
structure Mode where
  /-- Replace each definition by its content, for a tool. If not, a definition
  is its name, for a reader. -/
  unfold : Bool := false
  /-- The variables outside the action: the parameters of its definition. -/
  outer : LocalContext := {}
  /-- The values of the parameters that the term has. -/
  values : IO.Ref (Array Expr)
  /-- Translate the content of a definition, for a reader: a Boolean value is
  a proposition, a structure has the names of its fields, and `let` and
  `match` have their own forms. -/
  logic : Bool := false
  /-- A structure has the names of its fields, and no other part of `logic`.
  The first value of a ghost uses it. -/
  named : Bool := false
  /-- The definitions and the constructors that the term names: `toIR` adds
  each one, and the name of a definition has `definitionMark`. -/
  helpers : Option (IO.Ref (Array Name)) := none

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

/-- The name of the field `f` of the value with the name `x`, in a structure
`S`. If `S` extends a structure, the field of `S` for that structure has no
name of its own: a field of the parent is a field of `S`. -/
def fieldPath (env : Environment) (S : Name) (x : String) (f : Name) : String :=
  if (isSubobjectField? env S f).isSome then x else s!"{x}.{f}"

/-- Translate the body. Fail if the body uses an operator that is not known.
A read of a phenomenon is `readMark` with the constant: its name is given
later. -/
partial def toIR (m : Mode) (s s' : FVarId) (e : Expr) : MetaM IR := do
  let e := e.consumeMData.headBeta
  if m.unfold || m.logic then
    if let some t ← boolIR? e then return t
  if m.logic then
    if let .letE x ty v body _ := e then
      let value ← toIR m s s' v
      return ← withLocalDeclD x ty fun y => withDistinctNames #[y] do
        return .app "let" [← toIR m s s' y, value, ← toIR m s s' (body.instantiate1 y)]
    if e.isLambda then
      return ← lambdaTelescope e fun xs body => withDistinctNames xs do
        let names ← xs.toList.mapM (toIR m s s')
        return .app "fun" (names ++ [← toIR m s s' body])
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
      return .var ((← e.fvarId!.getUserName).eraseMacroScopes.toString (escape := false))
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
        let values ← fields.toList.mapM (toIR m s s')
        if let some helpers := m.helpers then helpers.modify (·.push c)
        if (m.logic || m.named) && args.size == cv.numParams + cv.numFields then
          if let some t ← record? cv.induct values then return t
        return .app c.getString! values
    if m.unfold then return ← unfolded e
    if m.logic then
      if let some t ← branch? e (toIR m s s') then return t
    -- the names of a pattern, as in `fun ⟨a, b⟩ s => …`: `a` is a field
    if (← matchMatcherApp? e).isSome then
      let e' ← whnfCore e
      if e' != e then return ← toIR m s s' e'
    if let .proj S i x := e then
      if let .var x ← toIR m s s' x then
        return .var (fieldPath (← getEnv) S x (getStructureFields (← getEnv) S)[i]!)
    if let .const c _ := e.getAppFn then
      -- a field of a variable, such as a field of the ghost
      if let some proj ← getProjectionFnInfo? c then
        if !proj.fromClass && e.getAppNumArgs == proj.numParams + 1 then
          if let .var x ← toIR m s s' e.appArg! then
            return .var (fieldPath (← getEnv) c.getPrefix x (.mkSimple c.getString!))
        -- a field that is a function, with its arguments
        if m.logic && !proj.fromClass && e.getAppNumArgs > proj.numParams + 1 then
          let args := e.getAppArgs
          let n := proj.numParams + 1
          if let .var f ← toIR m s s' (mkAppN e.getAppFn (args.extract 0 n)) then
            return .app f (← (args.extract n args.size).toList.mapM (toIR m s s'))
      -- the application of a definition, with its explicit arguments
      if let some name ← definitionName? c then
        let mut name := name
        if let some helpers := m.helpers then
          if (← getProjectionFnInfo? c).isNone then
            helpers.modify (·.push c)
            name := definitionMark ++ c.toString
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
        if m.logic then return some (ofTruth (.app "==" [← sub a, ← sub b]))
        throwError "cannot export {e}"
      return some (ofTruth (.app "=" [← sub a, ← sub b]))
    | bne ty _ a b =>
      let ty ← whnfR ty
      unless ty.isConstOf ``Nat || ty.isConstOf ``Bool || ty.isConstOf ``Char do
        if m.logic then return some (ofTruth (.app "!=" [← sub a, ← sub b]))
        return none
      return some (ofTruth (.app "not" [.app "=" [← sub a, ← sub b]]))
    | Eq ty a b =>
      let ty ← whnfR ty
      if ty.isProp then return some (.app "iff" [← sub a, ← sub b])
      if !m.logic && isStructure (← getEnv) (ty.getAppFn.constName?.getD .anonymous) then
        throwError "cannot export an equality of structures: {e}"
      if b.isConstOf ``Bool.true then return some (truth (← sub a))
      -- for a tool: an equality of two constants is true or false. It is
      -- there after a `match` on a value with an argument (`call f`).
      if !m.logic && !a.hasFVar && !b.hasFVar && !ty.isConstOf ``Bool then
        let a' ← whnfCore a
        let b' ← whnfCore b
        if (← isConstructorApp? a').isSome && (← isConstructorApp? b').isSome then
          return some (.lit (if ← isDefEq a' b' then "true" else "false"))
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
      -- for a reader: one value for each constructor, with names for its arguments
      if m.logic && !ty.isConstOf ``Bool && (← constructor? d').isNone then
        let .const T us := ty.getAppFn | throwError "cannot export the match {e}"
        let some (.inductInfo info) := (← getEnv).find? T
          | throwError "cannot export the match {e}"
        unless info.numIndices == 0 do throwError "cannot export the match {e}"
        let params := ty.getAppArgs
        let value ← toIR m s s' d'
        let cases ← info.ctors.mapM fun c => do
          let cty ← instantiateForall (← inferType (mkConst c us)) params
          let one (v : Expr) : MetaM IR := do
            let e ← with' v
            let t ← match ← branch? e k with
              | some t => pure t
              | none => k e
            return IR.app "case" [← toIR m s s' v, t]
          -- one case, with names for the arguments of the constructor
          let named : MetaM (List IR) := forallTelescope cty fun xs _ => withDistinctNames xs do
            return [← one (mkAppN (mkConst c us) (params ++ xs))]
          -- the `match` has a pattern inside the pattern (`call read_sensor`):
          -- one case for each value of the arguments
          let each : MetaM (Option (List IR)) := forallTelescope cty fun xs _ => do
            if xs.isEmpty then return none
            let mut choices : List (List Expr) := [[]]
            for x in xs do
              let some vs ← enumeration? (← whnfR (← inferType x)) | return none
              choices := choices.flatMap fun a => vs.map fun v => a ++ [v]
            return some (← choices.mapM fun args =>
              one (mkAppN (mkConst c us) (params ++ args.toArray)))
          try named catch ex =>
            match ← each with
            | some cases => pure cases
            | none => throw ex
        return some (.app "match" (value :: cases.flatten))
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
        if let some v ← constructor? d' then
          let e ← with' v
          if let some t ← branch? e k then return some t
          return some (← k e)
        -- a type with constructors that have no arguments: one value for each
        let some ctors ← enumeration? ty | throwError "cannot export the match {e}"
        let value ← toIR m s s' d'
        let cases ← ctors.mapM fun c => do
          let e ← with' c
          let t ← match ← branch? e k with
            | some t => pure t
            | none => k e
          return (← toIR m s s' c, t)
        -- for a tool: a chain of `if`
        match cases.reverse with
        | [] => throwError "cannot export the match {e}"
        | (_, last) :: before =>
          return some (before.foldl (fun rest (c, t) => .app "ite" [.app "=" [value, c], t, rest])
            last)
    return none
  /-- The values of the type, if it has a finite number: each constructor has
  no argument, or each argument has such a type. The type is not recursive. -/
  enumeration? (ty : Expr) (seen : List Name := []) : MetaM (Option (List Expr)) := do
    let .const T _ := ty | return none
    if seen.contains T then return none
    let some (.inductInfo info) := (← getEnv).find? T | return none
    unless info.numParams == 0 && info.numIndices == 0 && !info.ctors.isEmpty do return none
    let mut values : List Expr := []
    for c in info.ctors do
      let some (.ctorInfo cv) := (← getEnv).find? c | return none
      -- each choice of the arguments: the type of each one is an enumeration
      let some choices ← forallTelescope cv.type fun xs _ => do
          let mut choices : List (List Expr) := [[]]
          for x in xs do
            let some vs ← enumeration? (← whnfR (← inferType x)) (T :: seen) | return none
            choices := choices.flatMap fun a => vs.map fun v => a ++ [v]
          return some choices
        | return none
      values := values ++ choices.map fun args => mkAppN (mkConst c) args.toArray
    return some values
  /-- A structure with the names of its fields. If some fields keep the value
  that they have in a variable, the term has the other fields only. A pair
  has no names. -/
  record? (S : Name) (values : List IR) : MetaM (Option IR) := do
    let env ← getEnv
    unless isStructure env S do return none
    if S == ``Prod || S == ``PProd || S == ``MProd || S == ``Sigma || S == ``PSigma then
      return none
    let names := (getStructureFields env S).toList.map (·.toString)
    unless names.length == values.length do return none
    -- The fields of a parent structure are fields of this structure.
    let fields := (names.zip values).flatMap fun (f, v) =>
      match (isSubobjectField? env S (.mkSimple f)).isSome, v with
      | true, .app "struct" inner =>
        inner.filterMap fun
          | .app ":=" [.lit g, w] => some (g, w)
          | _ => none
      | _, _ => [(f, v)]
    -- the variable that gives the value of a field that does not change
    let base? := fields.findSome? fun (f, v) =>
      match v with
      | .var x => if x.endsWith ("." ++ f) then some (x.dropEnd (f.length + 1)).toString else none
      | _ => none
    let mk (f : String) (v : IR) : IR := .app ":=" [.lit f, v]
    match base? with
    | some base =>
      let changed := fields.filter fun (f, v) => v.render != s!"{base}.{f}"
      if changed.isEmpty then return some (.var base)
      return some (.app "update" (.var base :: changed.map fun (f, v) => mk f v))
    | none => return some (.app "struct" (fields.map fun (f, v) => mk f v))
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
      withLeaves (fieldPath env S name f) fieldTy (fun e => do mkProjection (← get e) f) fun x more =>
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

/-- The definitions that a term names, and the definitions that their contents
name: each one as `(define name (params x y) body)`. `body` is the content
for a reader. If the translation does not know the content, `body` is the
Lean term as Lean prints it, on one line. -/
partial def definitionsOf (values : IO.Ref (Array Expr)) (start : Array Name) :
    MetaM (List IR × Array Name) := do
  let none := (⟨.anonymous⟩ : FVarId)
  let mut todo := start.toList
  let mut done : Array Name := #[]
  let mut out : Array IR := #[]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if done.contains c then continue
    done := done.push c
    let some _ ← definitionName? c | continue
    let some value := (← getConstInfo c).value? | continue
    -- a definition of Lean or of Mathlib has no content in a report
    let env ← getEnv
    if let some i := env.getModuleIdxFor? c then
      if [`Init, `Lean, `Std, `Mathlib, `Batteries].contains env.header.moduleNames[i.toNat]!.getRoot then
        continue
    -- a definition of this library is the same for each development: a report
    -- shows it one time
    let library := match env.getModuleIdxFor? c with
      | some i => env.header.moduleNames[i.toNat]!.getRoot == `DarkCorners
      | .none => false
    let helpers ← IO.mkRef #[]
    let mode : Mode := { values, logic := true, helpers := some helpers }
    -- the variables of the place of the statement are not variables of the definition
    let d ← withLCtx {} {} <| lambdaTelescope value fun xs body => withDistinctNames xs do
      let mut params := #[]
      for x in xs do
        if (← x.fvarId!.getBinderInfo).isExplicit && !(← isType x) && !(← isProof x) then
          params := params.push (← toIR mode none none x)
      let body ← try
          toIR mode none none body
        catch _ =>
          pure (.lit (oneLine (toString (← ppExpr body))))
      return IR.app (if library then "library" else "define")
        [.lit (definitionMark ++ c.toString), .app "params" params.toList, body]
    out := out.push d
    todo := todo ++ (← helpers.get).toList
  return (out.toList, done)

/-- A term with the definitions that it names. -/
def withDefinitions (t : IR) (defs : List IR) : IR :=
  if defs.isEmpty then t else .app "with" (t :: defs)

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
      let helpers ← IO.mkRef #[]
      let short ← withLCtx ((← getLCtx).setUserName g.fvarId! (.mkSimple ghostName))
        (← getLocalInstances) do irOrText { mode with helpers := some helpers } s s' body
      -- The definitions that the term names, for a reader.
      let (defs, seen) ← definitionsOf values (← helpers.get)
      let short := nameDefinitions seen short
      let defs := defs.map (nameDefinitions seen)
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
          return (withDefinitions term defs, .app "fields" [])
        | some init =>
          let fields ← try
              let fields ← leaves.toList.mapM fun l => do
                return .app "field" [.var l.name, ← typeIR l.type,
                  ← toIR full s s' (← l.get init), ← toIR full s s' (← l.get body)]
              pure (.app "fields" fields)
            catch err =>
              pure (.app "unknown" [.lit (oneLine (← err.toMessageData.toString))])
          return (withDefinitions short defs, fields) : MetaM (IR × IR))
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
  let initTerm ← irOrText { values, named := true } none none init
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
