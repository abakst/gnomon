module

public import DarkCorners.Core
public import DarkCorners.Problems
public import DarkCorners.Trace
public import DarkCorners.Report

/-!
# Export to Alloy 6

`Alloy.problem P` is a problem as the text of an Alloy 6 module, with three
commands:

- `run possible`: a behavior that satisfies `W` and `S`;
- `run nonvacuous`: a behavior that satisfies `W` and not `R`;
- `check adequate`: no behavior satisfies `W` and `S` and not `R`.

`run possible` is not the claim "consistent" of the library
(`ConsistencyNotion`): it shows only that `W` and `S` can be true together.
It is also the guard of `check adequate`. If it finds no behavior, then
`check adequate` finds no counterexample for an empty reason, and its result
says nothing. See "Limits".

`Alloy.statements stmts ks` is a list of statements as a module, with one
command that looks for a behavior that satisfies all of them.

Each command is one `Alloy.Query`: look for a behavior in which some
statements are true and other statements are not all true. An `Alloy.Module`
is a list of queries. The modules of this file:

| Module | The question |
| --- | --- |
| `problem` | Can `W` and `S` be true together? Does `W` alone give `R`? Do `W` and `S` give `R`? |
| `statements` | Can the statements be true together? |
| `difference` | Which behavior does one list of statements permit, and the other list not? |
| `blame` | Which statement does an observation refute? |
| `dependence` | Which statements of `W` does the design need? |
| `specDependence` | Which statements of `S` do the requirements need? |
| `derived` | Which statements do the other statements give? |

The export is a tool for the user: a way to look at behaviors of a statement
or a problem. It is not evidence. Nothing proves that the Alloy text and the
Lean formulas have the same meaning, and Alloy looks only at behaviors within
its bounds.

## What a module has

- `one sig World`: one `var` field for each phenomenon.
- `one sig Inf`: one field for each informal statement. An informal statement
  is true or false in a behavior, and Alloy selects which.
- `one sig Ghost_<name>`: the ghost of the statement `<name>`, with one `var`
  field for each of its fields, and facts for the first value and the update.
  The facts select one history for each behavior, so they exclude no behavior
  within the bounds. They are the same in each command. Statements that use
  the same ghost share its signature, which has the name of the first statement.
  Each part of a `GStep.prod` has its own signature.
- `pred st_<name>`: one predicate for each statement.
- `pred W`, `pred S`, `pred R`: the conjunctions.

## Types

The export must know the type of each phenomenon: give an instance of
`Alloy.Typed Sig`. The types that it knows:

| Lean | Alloy |
| --- | --- |
| `Bool` | `one Bool` (`True`, `False`) |
| `Nat` | `one Int`, not negative |
| `Char` | `one Char`: one atom for each character in the statements, and `C_other` |
| `Option α` | `lone` of the sort of `α` |
| `List α` | `seq` of the sort of `α` |
| an enumeration `E` | `one E`: one atom for each value: `E_c` for a constructor `c` with no argument, `E_c_a` for `c a` |

`α` in `Option α` and `List α` must be `Bool`, `Nat`, `Char` or an
enumeration. For an enumeration, give an instance of `Alloy.HasTy` with
`Ty.enum`: `alloy_enum% E` (`DarkCorners.Alloy.Witness`) writes it. A ghost
can use an enumeration that is the type of a phenomenon.

An enumeration is a type with a finite number of values: each constructor
has no argument, or each of its arguments has a type that is an enumeration.
The type must not be recursive. Each value is one atom. A statement can have
a constructor with constant arguments (`call read_sensor`), and a `match` on
a value of the type. A constructor with an argument that is not a constant
(`call d`) is not in the export.

## Limits

This section has each known limit of the export and of the check of an
instance in Lean (`DarkCorners.Alloy.Witness`, `lasso_check`). A limit of one
example is in the file of that example, with a reference to this section.

### What a result says

1. The export is not evidence. Nothing proves that the Alloy text and the
   Lean formulas have the same meaning.
2. A result "Alloy found a behavior" becomes a theorem, after Lean checks the
   behavior. A result "Alloy found nothing" does not: it is true within the
   bounds only, and only if the export is correct.
3. Each command has bounds (`Alloy.Bounds`): a bit width for an integer, a
   maximum length for a list, a maximum number of states. `Char` has only the
   atoms of the module.
4. Alloy looks at behaviors. It can check "adequate". It cannot check the
   game form of "consistent": that claim is about strategies.

### Which behaviors Alloy finds

5. Alloy finds only a behavior that repeats: a finite sequence of states with
   a loop back. A statement such as "the counter increases at each instant"
   has no such behavior, and Alloy finds nothing. The same is true for a
   ghost that counts with no maximum. A `check` then finds no counterexample,
   for an empty reason. So each module with a `check` has the command
   `run possible`: read its result first.
6. A start of a behavior with no loop back is not sufficient for a theorem.
   The theorems are about a behavior with no end, and Lean must show that the
   statements with "always" are true for all of it. A way to remove this limit,
   not built: Alloy finds the start with a counter that stops at a maximum, a
   rule gives the rest (the counter adds a fixed number in each turn of the
   loop), and Lean proves the statements by induction.
7. A behavior in which an integer or a ghost goes out of the bit width is
   not looked at.
8. The number of states is a bound that matters. If the shortest behavior of
   a problem is longer than the bound, `run possible` finds nothing, and the
   time of Alloy increases quickly with the bound. See the lander with steps
   for a measured case.

### What the export can print

9. The type of each phenomenon must be in the table of types. An option or a
   list has only `Bool`, `Nat`, `Char` or an enumeration inside.
10. A term with an operator that the export does not know gives an error. No
    module is written with a part left out.
11. A ghost can have the types of the table, or be a structure of them. Its
    update can use definitions, `if`, `match` on a Boolean or an option, and
    the operations of `Bool`. An update that is a calculation on a list, such
    as a state machine that runs on a list of events, gives an error.
12. A ghost can use an enumeration only if that enumeration is the type of a
    phenomenon: the export collects the enumerations from the phenomena.
13. If two enumerations have a constructor with the same name, the export
    uses the first enumeration for that name. Give different names.
14. The names of the phenomena in the terms are the names of the
    constructors. `Signature.phenomenonName` must give the same names.
15. An informal statement is one Boolean that Alloy selects. Its meaning is
    not exported.

### What Lean can check

16. The statements must be formulas of `Ltl` or `Temporal`: `lasso_check`
    has no check for a different meaning.
17. Lean does not read a ghost from the instance. It calculates the history
    of the ghost from the behavior. The type of the ghost must have a
    decidable equality, and the ghost must have the same value at the start
    of the loop and after one turn.
18. The informal statements get the interpretation that the generator gives
    (in the examples: all true). Alloy's selection for them is not read.
19. Each action must be decidable for a given state. A quantifier on a type
    with no end, such as `Char`, is checked only in the form "for each `c`,
    if the option is `some c`, then …" (`forall_eq_some_iff`). A different
    form does not end or gives an error.
20. The number of instants that the check reads is `N` to the power of the
    depth of the temporal operators, where `N` is the number of states and
    the period of the loop together. A long instance with a deep formula can
    take minutes or not end.
21. The reader of an instance reads the text output of Alloy 6.2. The JSON
    output does not give the state of the loop back.
22. The generator must give the Lean pattern of each phenomenon.
    `Alloy.domainPattern` is for names of the form `domain_phenomenon` only.
-/

@[expose] public section

open DarkCorners

namespace Alloy

open DarkCorners (IR)

/-! ## Types -/

/-- The types that the export knows. -/
inductive Ty where
  | bool
  | nat
  | char
  | option (t : Ty)
  | list (t : Ty)
  /-- An enumeration: its name, and its values. A value is the name of a
  constructor with no argument, or a constructor with its arguments, such as
  `call read_sensor`. -/
  | enum (name : String) (constructors : List String)

/-- A Lean type that the export knows. -/
class HasTy (α : Type) where
  ty : Ty

instance : HasTy Bool := ⟨.bool⟩
instance : HasTy Nat := ⟨.nat⟩
instance : HasTy Char := ⟨.char⟩
instance {α : Type} [HasTy α] : HasTy (Option α) := ⟨.option (HasTy.ty α)⟩
instance {α : Type} [HasTy α] : HasTy (List α) := ⟨.list (HasTy.ty α)⟩

/-- A signature whose phenomena have types that the export knows. For a
signature with an enumeration of phenomena:

    instance : Alloy.Typed Sig := ⟨fun p => by cases p <;> infer_instance⟩ -/
class Typed (Sig : Signature) where
  hasTy : ∀ p : Sig.Phenomenon, HasTy (Sig.denotation p)

/-- The sort of a value that is one atom. -/
def sort : Ty → Except String String
  | .bool => pure "Bool"
  | .nat => pure "Int"
  | .char => pure "Char"
  | .enum n _ => pure n
  | .option _ => throw "the export does not know an option inside a different type"
  | .list _ => throw "the export does not know a list inside a different type"

/-- The declaration of a field that holds a value of the type. -/
def field : Ty → Except String String
  | .option t => do return "lone " ++ (← sort t)
  | .list t => do return "seq " ++ (← sort t)
  | t => do return "one " ++ (← sort t)

/-- The condition that the natural numbers in the field `f` are not negative,
if the type has natural numbers. -/
def natFact (f : String) : Ty → Option String
  | .nat => some s!"{f} >= 0"
  | .option .nat => some s!"all n_ : {f} | n_ >= 0"
  | .list .nat => some s!"all n_ : Int.({f}) | n_ >= 0"
  | _ => none

/-! ## Names -/

def reserved : List String :=
  ["abstract", "all", "and", "as", "assert", "but", "check", "disj", "else", "exactly", "extends",
   "fact", "for", "fun", "iden", "iff", "implies", "in", "Int", "int", "let", "lone", "module", "no",
   "none", "not", "one", "open", "or", "pred", "run", "set", "sig", "some", "sum", "univ", "seq",
   "this", "var", "after", "always", "eventually", "before", "historically", "once", "until",
   "releases", "since", "triggered", "steps", "expect", "String", "Bool", "True", "False", "World",
   "Inf", "Char", "enum", "private", "W", "S", "R"]

/-- A name that Alloy accepts. -/
def sanitize (s : String) : String :=
  let s := String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')
  let s := if s.isEmpty || !(s.toList.head?.map Char.isAlpha).getD false then "v_" ++ s else s
  if reserved.contains s then s ++ "_" else s

/-- The atom of a character. -/
def charAtom (c : Char) : String :=
  if c.isAlphanum then s!"C_{c}" else s!"C_u{c.toNat}"

/-- The character of a literal such as `'h'`. -/
def charOf? (lit : String) : Option Char :=
  match lit.toList with
  | ['\'', c, '\''] => some c
  | _ => none

/-! ## Terms -/

/-- The characters in the literals of a term. -/
partial def chars : IR → List Char
  | .lit t => (charOf? t).toList
  | .var _ => []
  | .primed _ => []
  | .app _ args => args.flatMap chars

/-- The names of the informal statements of a term. -/
partial def informals : IR → List String
  | .app "informal" (.var n :: _) => [n]
  | .app _ args => args.flatMap informals
  | _ => []

/-- What the translation of a term knows: the names of the phenomena, and the
bound variables. -/
structure Ctx where
  phenomena : List String
  bound : List String := []
  /-- The enumerations: the name of each one, and its constructors. -/
  enums : List (String × List String) := []

/-- The enumerations in a type. -/
def Ty.enums : Ty → List (String × List String)
  | .enum n cs => [(n, cs)]
  | .option t | .list t => t.enums
  | _ => []

/-- The atom of a value of an enumeration. A value is a constructor, or a
constructor with its arguments, such as `call read_sensor`: each character
that is not a letter or a digit becomes `_` in the atom. -/
def enumAtom (enum value : String) : String :=
  s!"{enum}_" ++ String.ofList (value.toList.map fun c => if c.isAlphanum then c else '_')

/-- The atom of a name, if it is a value of an enumeration. -/
def Ctx.constructor? (ctx : Ctx) (c : String) : Option String :=
  (ctx.enums.find? (·.2.contains c)).map fun (n, _) => enumAtom n c

/-- A term that is a constructor with constant arguments, as the text of a
value of an enumeration: `call read_sensor`, or `outer (call read_sensor)`.
`alloy_enum%` writes each value of an enumeration in the same form. -/
partial def valueLabel? : IR → Option String
  | .app c [] => some c
  | .app c args => do
    let parts ← args.mapM fun a => do
      let l ← valueLabel? a
      return if l.contains ' ' then s!"({l})" else l
    return " ".intercalate (c :: parts)
  | _ => none

/-! ### Ghosts -/

/-- The type of a field of a ghost. -/
def tyOf (enums : List (String × List String)) : IR → Except String Ty
  | .app "Bool" [] => pure .bool
  | .app "Nat" [] => pure .nat
  | .app "Char" [] => pure .char
  | .app "Option" [t] => .option <$> tyOf enums t
  | .app "List" [t] => .list <$> tyOf enums t
  | t@(.app n []) | t@(.lit n) =>
    match enums.find? (·.1 == n) with
    | some (n, cs) => pure (.enum n cs)
    | none => throw s!"the export does not know the type {t.render}"
  | t => throw s!"the export does not know the type {t.render}"

/-- A field of a ghost: its name in Alloy, its type, its first value and its next
value. -/
structure GhostField where
  name : String
  ty : Ty
  init : IR
  next : IR

/-- A ghost: the name of its signature, and its fields. -/
structure Ghost where
  name : String
  /-- The term that it is made from. Two ghosts with the same term are one. -/
  source : String
  /-- The statements that use it. -/
  users : List String
  fields : List GhostField

/-- The operator that marks a field of a ghost, by its name in Alloy. -/
def ghostMark : String := "%ghost"

/-- Replace the variables of a ghost by the fields of their signatures, and select
the form of the term for tools. `parts` has the name of each part of the ghost,
with the name of its signature. -/
partial def rename (parts : List (String × String)) : IR → Except String IR
  | .app "as" [_, full] => rename parts full
  | .app "with" (t :: _) => rename parts t
  | .app op args => .app op <$> args.mapM (rename parts)
  | .lit t => pure (.lit t)
  | .primed x => pure (.primed x)
  | .var x =>
    if x != ghostName && !x.startsWith (ghostName ++ ".") then pure (.var x)
    else
      match parts.find? fun (path, _) => x == path || x.startsWith (path ++ ".") with
      | some (path, sig) =>
        -- a ghost with no fields has the field `value`
        let f := (x.drop (path.length + 1)).toString
        pure (.app ghostMark [.lit s!"{sig}.{if f.isEmpty then "value" else sanitize f}"])
      | none => throw s!"the export does not know the ghost {x}"

/-- The signatures of a ghost with the name `path`, one for each part. A part that
is in the state already is not made again. -/
partial def signatures (enums : List (String × List String)) (statement path : String) :
    IR → StateT (Array Ghost) (Except String) (List (String × String))
  | .app "prod" [a, b] => do
    return (← signatures enums statement (path ++ ".fst") a) ++
      (← signatures enums statement (path ++ ".snd") b)
  | .app "unknown" [.lit reason] =>
    throw s!"the export does not know the update of the ghost: {reason}"
  | source@(.app "fields" fields) => do
    let key := source.render
    if let some old := (← get).find? (·.source == key) then
      modify (·.map fun g =>
        if g.source != key || g.users.contains statement then g
        else { g with users := g.users ++ [statement] })
      return [(path, old.name)]
    -- a name that is not in use
    let base := s!"Ghost_{sanitize statement}"
    let used := (← get).map (·.name)
    let names := base :: (List.range used.size).map fun i => s!"{base}_{i + 2}"
    let name := (names.find? (!used.contains ·)).getD base
    let parts := [(ghostName, name)]
    let fields ← fields.mapM fun
      | .app "field" [x, ty, init, next] => do
        let .app _ [.lit field] ← rename parts x | throw "a ghost with no name"
        return { name := field, ty := ← tyOf enums ty
                 init := ← rename parts init, next := ← rename parts next }
      | f => throw s!"the export does not know the ghost {f.render}"
    modify (·.push { name, source := key, users := [statement], fields })
    return [(path, name)]
  | t => throw s!"the export does not know the ghost {t.render}"

/-- Replace the ghosts of a statement by the fields of their signatures. The state
has the ghosts of all the statements. -/
partial def separate (enums : List (String × List String)) (statement : String) :
    IR → StateT (Array Ghost) (Except String) IR
  | .app "ghosted" [.app "ghost" [_, _, source], body] => do
    rename (← signatures enums statement ghostName source) body
  | .app "as" [_, full] => separate enums statement full
  | .app "with" (t :: _) => separate enums statement t
  | .app op args => return .app op (← args.mapM (separate enums statement))
  | t => return t

/-- A term that is a value. `cond` translates the condition of an `if`. -/
partial def exprWith (cond : IR → Except String String) (ctx : Ctx) :
    IR → Except String String
  | .var n =>
    if ctx.bound.contains n then pure (sanitize n)
    else if ctx.phenomena.contains n then pure s!"World.{sanitize n}"
    else throw s!"`{n}` is not a phenomenon and not a bound variable"
  | .primed n =>
    if ctx.phenomena.contains n then pure s!"World.{sanitize n}'"
    else throw s!"`{n}` is not a phenomenon"
  | .lit t =>
    match charOf? t with
    | some c => pure (charAtom c)
    | none =>
      if !t.isEmpty && t.all Char.isDigit then pure t
      else if let some atom := ctx.constructor? t then pure atom
      else throw s!"the export does not know the literal {t}"
  | .app "true" [] => pure "True"
  | .app "false" [] => pure "False"
  | .app "none" [] => pure "none"
  | .app "some" [x] => exprWith cond ctx x
  | .app "+" [a, b] => do return s!"plus[{← exprWith cond ctx a}, {← exprWith cond ctx b}]"
  | .app "++" [a, b] => do
    let a ← exprWith cond ctx a
    if let some xs := b.listElems? then
      -- `a` and then a list of known length: each element at its index plus
      -- the length of `a`. Alloy solves this form much faster than the general one.
      let es ← xs.mapM (exprWith cond ctx)
      return "(" ++ " + ".intercalate
        (a :: es.zipIdx.map fun (x, i) => s!"(plus[#({a}), {i}] -> {x})") ++ ")"
    -- `a` and then `b`: each element of `b` at its index plus the length of `a`
    let b ← exprWith cond ctx b
    return s!"({a} + \{ i_ : Int, e_ : univ | some j_ : Int | (j_ -> e_) in {b} and i_ = plus[#({a}), j_] })"
  | .app "-" [a, b] => do
    -- the difference of natural numbers is not negative
    let a ← exprWith cond ctx a
    let b ← exprWith cond ctx b
    return s!"(({a} >= {b}) implies minus[{a}, {b}] else 0)"
  | .app "min" [a, b] => do
    let a ← exprWith cond ctx a
    let b ← exprWith cond ctx b
    return s!"(({a} <= {b}) implies {a} else {b})"
  | .app "max" [a, b] => do
    let a ← exprWith cond ctx a
    let b ← exprWith cond ctx b
    return s!"(({a} <= {b}) implies {b} else {a})"
  | .app "ite" [c, a, b] => do
    return s!"({← cond c} implies {← exprWith cond ctx a} else {← exprWith cond ctx b})"
  -- the value in an option: an option is a set with one atom or none
  | .app "the" [x] => exprWith cond ctx x
  | e@(.app op args) =>
    if op == ghostMark then
      match args with
      | [.lit f] => pure f
      | _ => throw "a ghost with no name"
    else
    if let (some atom, true) := (ctx.constructor? op, args.isEmpty) then pure atom else
    -- a constructor with constant arguments is one value of an enumeration
    if let some atom := (valueLabel? e).bind ctx.constructor? then pure atom else
    match e.listElems? with
    | some [] => pure "(none -> none)"
    | some xs => do
      let es ← xs.mapM (exprWith cond ctx)
      return "(" ++ " + ".intercalate (es.zipIdx.map fun (x, i) => s!"({i} -> {x})") ++ ")"
    | none => throw s!"the export does not know the operator `{op}` in a value"

/-- The sort of the bound variable of a quantifier, and a condition on it. -/
def binder (x : String) : IR → Except String (String × Option String)
  | .app "Char" [] => pure ("Char", none)
  | .app "Bool" [] => pure ("Bool", none)
  | .app "Nat" [] => pure ("Int", some s!"{x} >= 0")
  | t => throw s!"the export does not know a quantifier over {t.render}"

/-- The same, with the enumerations. -/
def Ctx.binder (ctx : Ctx) (x : String) : IR → Except String (String × Option String)
  | t@(.app n []) => if ctx.enums.any (·.1 == n) then pure (n, none) else Alloy.binder x t
  | t => Alloy.binder x t

/-- A term that is a formula. -/
partial def prop (ctx : Ctx) : IR → Except String String
  | .lit "true" => pure "(no none)"
  | .lit "false" => pure "(some none)"
  | .app "and" [a, b] => do return s!"({← prop ctx a} and {← prop ctx b})"
  | .app "or" [a, b] => do return s!"({← prop ctx a} or {← prop ctx b})"
  | .app "=>" [a, b] => do return s!"({← prop ctx a} implies {← prop ctx b})"
  | .app "iff" [a, b] => do return s!"({← prop ctx a} iff {← prop ctx b})"
  | .app "not" [a] => do return s!"(not {← prop ctx a})"
  | .app "always" [a] => do return s!"(always {← prop ctx a})"
  | .app "eventually" [a] => do return s!"(eventually {← prop ctx a})"
  | .app "next" [a] => do return s!"(after {← prop ctx a})"
  | .app "unless" [a, b] => do
    -- weak until: `until` in Alloy 6 is strong
    let a ← prop ctx a
    let b ← prop ctx b
    return s!"((always {a}) or ({a} until {b}))"
  | .app "=" [a, b] => do return s!"({← exprWith (prop ctx) ctx a} = {← exprWith (prop ctx) ctx b})"
  | .app "<=" [a, b] => do return s!"({← exprWith (prop ctx) ctx a} <= {← exprWith (prop ctx) ctx b})"
  | .app "<" [a, b] => do return s!"({← exprWith (prop ctx) ctx a} < {← exprWith (prop ctx) ctx b})"
  | .app "informal" (.var n :: _) => pure s!"(Inf.{sanitize n} = True)"
  | .app "forall" [.var x, ty, body] => do
    let x' := sanitize x
    let (sort, cond) ← ctx.binder x' ty
    let body ← prop { ctx with bound := x :: ctx.bound } body
    match cond with
    | none => return s!"(all {x'} : {sort} | {body})"
    | some c => return s!"(all {x'} : {sort} | ({c}) implies {body})"
  | .app "ite" [c, a, b] => do
    return s!"({← prop ctx c} implies {← prop ctx a} else {← prop ctx b})"
  | .lit t => throw s!"the export cannot read the action `{t}`"
  | e => throw s!"the export does not know the formula {e.render}"

/-- A term that is a value. -/
def expr (ctx : Ctx) : IR → Except String String :=
  exprWith (prop ctx) ctx

/-- The signature and the facts of a ghost. The first fact is about the first
instant. -/
def Ghost.text (ctx : Ctx) (g : Ghost) : Except String (List String) := do
  let short (f : GhostField) := (f.name.drop (g.name.length + 1)).toString
  let fields ← g.fields.mapM fun f => return s!"  var {short f} : {← field f.ty}"
  let inits ← g.fields.mapM fun f => return s!"  {f.name} = {← expr ctx f.init}"
  let nexts ← g.fields.mapM fun f => return s!"  always ({f.name}' = {← expr ctx f.next})"
  let nats := g.fields.filterMap fun f => (natFact f.name f.ty).map fun c => s!"  always ({c})"
  let shared := if g.users.length > 1 then
    [s!"// The statements that use it: {", ".intercalate g.users}."] else []
  return shared ++ [s!"one sig {g.name} \{", ",\n".intercalate fields, "}",
    s!"fact \{"] ++ inits ++ nexts ++ nats ++ ["}"]

/-! ## Modules -/

/-- The bounds of a command. -/
structure Bounds where
  /-- The number of atoms of each signature without its own bound. -/
  scope : Nat := 4
  /-- The bit width of an integer: 5 gives -16 to 15. -/
  intBits : Nat := 5
  /-- The maximum length of a list. -/
  seqLength : Nat := 4
  /-- The maximum number of states of a behavior, before the loop back. -/
  steps : Nat := 10

def Bounds.text (b : Bounds) : String :=
  s!"for {b.scope} but {b.intBits} Int, {b.seqLength} seq, 1..{b.steps} steps"

section
variable {Sig : Signature} {A : Type} [Scope Sig A] [Report.Render A] [Typed Sig]
variable {K : Type} [DecidableEq K] [KeyName K]

/-- A command of a module: `run` or `check`, its name and its body. -/
structure Command where
  kind : String
  name : String
  body : String

/-- The field of the signature `Verdict` for a statement. -/
def verdictField (k : K) : String := s!"is_{sanitize (KeyName.name k)}"

/-- The text of a module: the signatures for the phenomena, one predicate for
each statement of `ks`, the lines `extra`, and the commands. `verdicts` has
the statements whose value an instance shows (the signature `Verdict`). -/
def moduleText (stmts : Table K (Stmt Sig A)) (title : String) (ks : List K)
    (extra : List String) (commands : List Command) (bounds : Bounds) (verdicts : List K := []) :
    Except String String := do
  let phenomena := Report.phenomena Sig
  let enums := (phenomena.flatMap fun p => (Typed.hasTy p).ty.enums).foldl
    (fun acc e => if acc.any (·.1 == e.1) then acc else acc ++ [e]) []
  let ctx : Ctx := { phenomena := phenomena.map Sig.phenomenonName, enums }
  let (terms, ghosts) ← StateT.run (s := (#[] : Array Ghost)) <| ks.mapM fun k => do
    let term := Report.Render.ir (stmts k).statement
    let name := KeyName.name k
    let t ← fun gs => (separate enums name term gs).mapError fun e => s!"statement {name}: {e}"
    return (k, t)
  let ghosts := ghosts.toList
  -- the signatures
  let updates := ghosts.flatMap fun g => g.fields.flatMap fun f => [f.init, f.next]
  let cs := (terms.flatMap (fun (_, t) => chars t) ++ updates.flatMap chars).eraseDups
  let charSigs := ", ".intercalate (cs.map charAtom ++ ["C_other"])
  let fields ← phenomena.mapM fun p => do
    let ty ← (field (Typed.hasTy p).ty).mapError fun e =>
      s!"phenomenon {Sig.phenomenonName p}: {e}"
    return s!"  var {sanitize (Sig.phenomenonName p)} : {ty}"
  let natFacts := phenomena.filterMap fun p =>
    (natFact s!"World.{sanitize (Sig.phenomenonName p)}" (Typed.hasTy p).ty).map fun c =>
      s!"fact \{ always ({c}) }"
  let infs := (terms.flatMap fun (_, t) => informals t).eraseDups
  let infSig :=
    if infs.isEmpty then []
    else ["", "// An informal statement is true or false in a behavior.",
      "one sig Inf {", ",\n".intercalate (infs.map fun n => s!"  {sanitize n} : one Bool"), "}"]
  let ghostText ← ghosts.mapM fun g =>
    (g.text ctx).mapError fun e => s!"{g.name}: {e}"
  let ghostText := if ghosts.isEmpty then [] else
    ["", "// The ghosts. A behavior determines the value of each one at each instant."] ++
      ghostText.flatten
  -- the statements
  let preds ← terms.mapM fun (k, t) => do
    let body ← (prop ctx t).mapError fun e => s!"statement {KeyName.name k}: {e}"
    return s!"// {(stmts k).text}\npred st_{sanitize (KeyName.name k)} \{\n  {body}\n}"
  let lines : List String :=
    [s!"// {title}", "// Generated by DarkCorners. Do not edit.", "",
     "abstract sig Bool {}", "one sig True, False extends Bool {}", "",
     "abstract sig Char {}", s!"one sig {charSigs} extends Char \{}", ""] ++
    enums.flatMap (fun (n, cs) =>
      [s!"abstract sig {n} \{}",
       s!"one sig {", ".intercalate (cs.map (enumAtom n))} extends {n} \{}", ""]) ++ [
     "// The phenomena. A behavior gives a value to each one at each instant.",
     "one sig World {", ",\n".intercalate fields, "}"] ++
    (if natFacts.isEmpty then [] else "" :: "// Natural numbers are not negative." :: natFacts) ++
    infSig ++ ghostText ++ [""] ++
    preds.intersperse "" ++ [""] ++
    (if verdicts.isEmpty then [] else
      ["// The value of each statement that a query makes false. An instance shows",
       "// which statements are false in it.",
       "one sig Verdict {",
       ",\n".intercalate (verdicts.map fun k => s!"  {verdictField k} : one Bool"), "}"] ++
      verdicts.map (fun k =>
        s!"fact \{ (Verdict.{verdictField k} = True) iff st_{sanitize (KeyName.name k)} }") ++ [""]) ++
    extra ++ [""] ++
    commands.map fun c => s!"{c.kind} {c.name} \{ {c.body} } {bounds.text}"
  return "\n".intercalate lines ++ "\n"

/-- The conjunction of the statements of a list of keys. -/
def conj (ks : List K) : String :=
  if ks.isEmpty then "(no none)"
  else " and ".intercalate (ks.map fun k => s!"st_{sanitize (KeyName.name k)}")

/-! ## Queries

Each command of a module is one query: look for a behavior in which some
statements are true and other statements are not all true. The functions of
the next section give the queries of a module from a problem or from lists of
statements. -/

/-- A list of statements. A part with a name is a predicate of the module. A
part with no name is written out in each command. -/
structure Part (K : Type) where
  name : String := ""
  keys : List K

/-- A query: look for a behavior in which each statement of each part of
`holds` is true, and each part of `fails` has a statement that is false.

If `refutes` is true, the query is a `check` in Alloy: "the parts of `holds`
give some part of `fails`", and an instance is a counterexample. If it is
false, the query is a `run`. The two forms look for the same behaviors. -/
structure Query (K : Type) where
  name : String
  holds : List (Part K)
  fails : List (Part K) := []
  refutes : Bool := false

/-- No list of `kss` has all its statements true in `m`. -/
def NoneHold {M X : Type} [Models M X] (m : M) (stmts : Table K X) : List (List K) → Prop
  | [] => True
  | ks :: rest => ¬ Holds m stmts ks ∧ NoneHold m stmts rest

omit [DecidableEq K] [KeyName K] in
theorem holds_nil {M X : Type} [Models M X] (m : M) (stmts : Table K X) :
    Holds m stmts [] ↔ True := by simp [Holds]

omit [DecidableEq K] [KeyName K] in
theorem holds_cons {M X : Type} [Models M X] (m : M) (stmts : Table K X) (k : K) (ks : List K) :
    Holds m stmts (k :: ks) ↔ Models.satisfies m (stmts k) ∧ Holds m stmts ks := by
  simp [Holds]

/-- The model `m` is an instance of the query: it satisfies each part of
`holds` and no part of `fails`. Alloy does not prove this of the instance
that it gives. Lean can check it (`DarkCorners.Alloy.Witness`). -/
def Query.FoundAt {M X : Type} [Models M X] (q : Query K) (stmts : Table K X) (m : M) : Prop :=
  Holds m stmts (q.holds.flatMap (·.keys)) ∧ NoneHold m stmts (q.fails.map (·.keys))

/-- The query has an instance. -/
def Query.Found {M X : Type} [Models M X] (q : Query K) (stmts : Table K X) : Prop :=
  ∃ m : M, q.FoundAt stmts m

/-- The queries of a module. -/
structure Module (K : Type) where
  title : String
  queries : List (Query K)

/-- The query at the place `i` of the module. -/
def Module.query (m : Module K) (i : Nat) : Query K :=
  m.queries.getD i ⟨"", [], [], false⟩

def Part.text (p : Part K) : String :=
  if p.name.isEmpty then conj p.keys else p.name

/-- The Alloy command of a query. -/
def Query.command (q : Query K) : Command :=
  let join (sep : String) (l : List String) := if l.isEmpty then "(no none)" else sep.intercalate l
  if q.refutes then
    ⟨"check", q.name, s!"({join " and " (q.holds.map Part.text)}) implies " ++
      (match q.fails.map Part.text with
       | [f] => f
       | fs => s!"({join " or " fs})")⟩
  else
    ⟨"run", q.name, join " and " (q.holds.map Part.text ++ q.fails.map fun p => s!"not {p.text}")⟩

/-- The text of a module: one predicate for each statement, one for each part
with a name, and one command for each query. The signature `Verdict` has the
value of each statement of a part of `fails`: a reader of an instance sees
there which statements are false. -/
def Module.text (stmts : Table K (Stmt Sig A)) (m : Module K) (bounds : Bounds := {}) :
    Except String String :=
  let parts := m.queries.flatMap fun q => q.holds ++ q.fails
  let named := (parts.filter (!·.name.isEmpty)).foldl
    (fun acc p => if acc.any (·.name == p.name) then acc else acc ++ [p]) []
  moduleText stmts m.title (parts.flatMap (·.keys)).eraseDups
    (named.map fun p => s!"pred {p.name} \{ {conj p.keys} }")
    (m.queries.map Query.command) bounds
    (m.queries.flatMap fun q => q.fails.flatMap (·.keys)).eraseDups

/-! ## The modules -/

/-- A list of statements. The query looks for a behavior that satisfies all of
them. -/
def Module.statements (title : String) (ks : List K) : Module K :=
  ⟨title, [{ name := "all_true", holds := [⟨"", ks⟩] }]⟩

/-- The difference of two lists of statements, with two queries. `only_first`
looks for a behavior that the first list permits and the second list does
not. `only_second` is the reverse. `first` and `second` are the names of the
two predicates. -/
def Module.difference (title first second : String) (ks₁ ks₂ : List K) : Module K :=
  let p₁ : Part K := ⟨sanitize first, ks₁⟩
  let p₂ : Part K := ⟨sanitize second, ks₂⟩
  ⟨title, [{ name := s!"only_{p₁.name}", holds := [p₁], fails := [p₂] },
           { name := s!"only_{p₂.name}", holds := [p₂], fails := [p₁] }]⟩

/-- An observation and a list of statements that it refutes. The query
`together` looks for a behavior that satisfies the observation and each
statement: it must find nothing. For each statement `k`, the query
`without_k` looks for a behavior that satisfies the observation and each
statement but `k`. If only `without_k` finds a behavior, the observation
refutes `k`, within the bounds. -/
def Module.blame (title : String) (observation ks : List K) : Module K :=
  let obs : Part K := ⟨"observation", observation⟩
  ⟨title, { name := "together", holds := [obs, ⟨"", ks⟩] } ::
    ks.map fun k =>
      { name := s!"without_{sanitize (KeyName.name k)}", holds := [obs, ⟨"", ks.filter (· ≠ k)⟩] }⟩

/-- The statements of a list that the other statements of the list give. The
query `possible` is the guard. For each statement `k`, the query `derived_k`
is the check "the other statements give `k`": no counterexample shows that `k`
adds nothing, within the bounds. -/
def Module.derived (title : String) (ks : List K) : Module K :=
  ⟨title, { name := "possible", holds := [⟨"", ks⟩] } ::
    ks.map fun k =>
      { name := s!"derived_{sanitize (KeyName.name k)}", refutes := true
        holds := [⟨"", ks.filter (· ≠ k)⟩], fails := [⟨"", [k]⟩] }⟩

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] {Γ : Context F}

/-- A problem with a solution, with three queries.

- `possible`: a behavior that satisfies `W` and `S`. It is the guard of
  `adequate`.
- `nonvacuous`: a behavior that satisfies `W` and not `R`.
- `adequate`: the check "`W` and `S` give `R`". -/
def Module.problem (P : Problem Γ) (Sol : Solution Γ.K) : Module Γ.K :=
  let W : Part Γ.K := ⟨"W", P.W⟩
  let S : Part Γ.K := ⟨"S", Sol.S⟩
  let R : Part Γ.K := ⟨"R", P.R⟩
  ⟨s!"The problem {P.name}",
    [{ name := "possible", holds := [W, S] },
     { name := "nonvacuous", holds := [W], fails := [R] },
     { name := "adequate", holds := [W, S], fails := [R], refutes := true }]⟩

/-- The statements of `W` that a solution needs. The query `adequate` is the
check with all of `W`. For each statement `w` of `W`, the query `needs_w` is
the check without `w`: a counterexample shows that the solution needs `w`. No
counterexample shows nothing outside the bounds. The query `possible` is the
guard: if no behavior satisfies `W` and `S`, each check passes for an empty
reason. -/
def Module.dependence [DecidableEq Γ.K] [KeyName Γ.K] (P : Problem Γ) (Sol : Solution Γ.K) :
    Module Γ.K :=
  let S : Part Γ.K := ⟨"S", Sol.S⟩
  let R : Part Γ.K := ⟨"R", P.R⟩
  ⟨s!"What the solution of {P.name} needs of W",
    { name := "possible", holds := [⟨"", P.W⟩, S] } ::
    { name := "adequate", holds := [⟨"", P.W⟩, S], fails := [R], refutes := true } ::
    P.W.map fun w =>
      { name := s!"needs_{sanitize (KeyName.name w)}", refutes := true
        holds := [⟨"", P.W.filter (· ≠ w)⟩, S], fails := [R] }⟩

/-- The statements of the specification that the requirements need. For each
statement `s` of `S`, the query `needs_s` is the check without `s`: a
counterexample shows that the requirements need `s`. No counterexample shows
that `W` and the other statements of `S` give `R`, within the bounds: `s` is
there for a different reason, or for no reason. -/
def Module.specDependence [DecidableEq Γ.K] [KeyName Γ.K] (P : Problem Γ) (Sol : Solution Γ.K) :
    Module Γ.K :=
  let W : Part Γ.K := ⟨"W", P.W⟩
  let R : Part Γ.K := ⟨"R", P.R⟩
  ⟨s!"What the requirements of {P.name} need of S",
    { name := "possible", holds := [W, ⟨"", Sol.S⟩] } ::
    { name := "adequate", holds := [W, ⟨"", Sol.S⟩], fails := [R], refutes := true } ::
    Sol.S.map fun s =>
      { name := s!"needs_{sanitize (KeyName.name s)}", refutes := true
        holds := [W, ⟨"", Sol.S.filter (· ≠ s)⟩], fails := [R] }⟩

end

/-! ## The modules as text -/

/-- `Module.statements` as text. -/
def statements (stmts : Table K (Stmt Sig A)) (title : String) (ks : List K)
    (bounds : Bounds := {}) : Except String String :=
  (Module.statements title ks).text stmts bounds

/-- `Module.difference` as text. -/
def difference (stmts : Table K (Stmt Sig A)) (title : String)
    (first second : String) (ks₁ ks₂ : List K) (bounds : Bounds := {}) :
    Except String String :=
  (Module.difference title first second ks₁ ks₂).text stmts bounds

/-- `Module.blame` as text. -/
def blame (stmts : Table K (Stmt Sig A)) (title : String) (observation ks : List K)
    (bounds : Bounds := {}) : Except String String :=
  (Module.blame title observation ks).text stmts bounds

/-- `Module.derived` as text. -/
def derived (stmts : Table K (Stmt Sig A)) (title : String) (ks : List K)
    (bounds : Bounds := {}) : Except String String :=
  (Module.derived title ks).text stmts bounds

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Report.Render (F S)]
variable {Γ : Context F} [Typed Γ.signature]

/-- `Module.problem` as text. -/
def problem (P : Problem Γ) (Sol : Solution Γ.K) (bounds : Bounds := {}) : Except String String :=
  (Module.problem P Sol).text Γ.stmts bounds

/-- `Module.dependence` as text. -/
def dependence (P : Problem Γ) (Sol : Solution Γ.K) (bounds : Bounds := {}) :
    Except String String :=
  (Module.dependence P Sol).text Γ.stmts bounds

/-- `Module.specDependence` as text. -/
def specDependence (P : Problem Γ) (Sol : Solution Γ.K) (bounds : Bounds := {}) :
    Except String String :=
  (Module.specDependence P Sol).text Γ.stmts bounds

end

end

end Alloy
