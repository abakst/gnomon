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

`α` in `Option α` and `List α` must be `Bool`, `Nat` or `Char`.

## Limits

- Alloy looks at behaviors that are a finite sequence of states with a loop
  back. A statement such as "the counter increases at each instant" has no
  such behavior if integers do not overflow, and Alloy then finds nothing.
  A `check` then finds no counterexample, for an empty reason. So each module
  with a `check` has the command `run possible`: read its result first.
- An integer has a bit width, a list has a maximum length, and `Char` has
  only the atoms of the module. These are the bounds of each command.
- The names of the phenomena in the terms are the names of the constructors.
  `Signature.phenomenonName` must give the same names.
- A term with an operator that the export does not know gives an error.
- A ghost can have the types of the table, or be a structure of them. Its update
  can use definitions, `if`, `match` on a Boolean or an option, and the
  operations of `Bool`. For something else, such as an enumeration, the export
  gives an error.
- A behavior in which a ghost goes out of the bounds of an integer is not looked
  at. If a ghost counts with no maximum, Alloy can find nothing, because the
  behavior has no loop back.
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

/-! ### Ghosts -/

/-- The type of a field of a ghost. -/
def tyOf : IR → Except String Ty
  | .app "Bool" [] => pure .bool
  | .app "Nat" [] => pure .nat
  | .app "Char" [] => pure .char
  | .app "Option" [t] => .option <$> tyOf t
  | .app "List" [t] => .list <$> tyOf t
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
partial def signatures (statement path : String) :
    IR → StateT (Array Ghost) (Except String) (List (String × String))
  | .app "prod" [a, b] => do
    return (← signatures statement (path ++ ".fst") a) ++ (← signatures statement (path ++ ".snd") b)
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
        return { name := field, ty := ← tyOf ty
                 init := ← rename parts init, next := ← rename parts next }
      | f => throw s!"the export does not know the ghost {f.render}"
    modify (·.push { name, source := key, users := [statement], fields })
    return [(path, name)]
  | t => throw s!"the export does not know the ghost {t.render}"

/-- Replace the ghosts of a statement by the fields of their signatures. The state
has the ghosts of all the statements. -/
partial def separate (statement : String) : IR → StateT (Array Ghost) (Except String) IR
  | .app "ghosted" [.app "ghost" [_, _, source], body] => do
    rename (← signatures statement ghostName source) body
  | .app "as" [_, full] => separate statement full
  | .app "with" (t :: _) => separate statement t
  | .app op args => return .app op (← args.mapM (separate statement))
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
    let (sort, cond) ← binder x' ty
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

/-- The text of a module: the signatures for the phenomena, one predicate for
each statement of `ks`, the lines `extra`, and the commands. -/
def moduleText (stmts : Table K (Stmt Sig A)) (title : String) (ks : List K)
    (extra : List String) (commands : List Command) (bounds : Bounds) : Except String String := do
  let phenomena := Report.phenomena Sig
  let ctx : Ctx := { phenomena := phenomena.map Sig.phenomenonName }
  let (terms, ghosts) ← StateT.run (s := (#[] : Array Ghost)) <| ks.mapM fun k => do
    let term := Report.Render.ir (stmts k).statement
    let name := KeyName.name k
    let t ← fun gs => (separate name term gs).mapError fun e => s!"statement {name}: {e}"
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
     "abstract sig Char {}", s!"one sig {charSigs} extends Char \{}", "",
     "// The phenomena. A behavior gives a value to each one at each instant.",
     "one sig World {", ",\n".intercalate fields, "}"] ++
    (if natFacts.isEmpty then [] else "" :: "// Natural numbers are not negative." :: natFacts) ++
    infSig ++ ghostText ++ [""] ++
    preds.intersperse "" ++ [""] ++ extra ++ [""] ++
    commands.map fun c => s!"{c.kind} {c.name} \{ {c.body} } {bounds.text}"
  return "\n".intercalate lines ++ "\n"

/-- The conjunction of the statements of a list of keys. -/
def conj (ks : List K) : String :=
  if ks.isEmpty then "(no none)"
  else " and ".intercalate (ks.map fun k => s!"st_{sanitize (KeyName.name k)}")

/-- A list of statements as an Alloy module. The command looks for a behavior
that satisfies all of them. -/
def statements (stmts : Table K (Stmt Sig A)) (title : String) (ks : List K)
    (bounds : Bounds := {}) : Except String String :=
  let ks := ks
  moduleText stmts title ks [] [⟨"run", "all_true", conj ks⟩] bounds

/-- The difference of two lists of statements as an Alloy module, with two
commands. `only_first` looks for a behavior that the first list permits and
the second list does not. `only_second` is the reverse. `first` and `second`
are the names of the two predicates. -/
def difference (stmts : Table K (Stmt Sig A)) (title : String)
    (first second : String) (ks₁ ks₂ : List K) (bounds : Bounds := {}) :
    Except String String :=
  let l₁ := ks₁
  let l₂ := ks₂
  let p₁ := sanitize first
  let p₂ := sanitize second
  moduleText stmts title (l₁ ++ l₂).eraseDups
    [s!"pred {p₁} \{ {conj l₁} }", s!"pred {p₂} \{ {conj l₂} }"]
    [⟨"run", s!"only_{p₁}", s!"{p₁} and not {p₂}"⟩,
     ⟨"run", s!"only_{p₂}", s!"{p₂} and not {p₁}"⟩] bounds

/-- A problem with a solution as an Alloy module, with three commands: `possible`,
`nonvacuous` and `adequate`. -/
def problem {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Report.Render (F S)]
    {Γ : Context F} [Typed Γ.signature] (P : Problem Γ) (Sol : Solution Γ.K)
    (bounds : Bounds := {}) : Except String String :=
  let W := P.W
  let S := Sol.S
  let R := P.R
  moduleText Γ.stmts s!"The problem {P.name}" (W ++ S ++ R).eraseDups
    [s!"pred W \{ {conj W} }", s!"pred S \{ {conj S} }", s!"pred R \{ {conj R} }"]
    [⟨"run", "possible", "W and S"⟩,
     ⟨"run", "nonvacuous", "W and not R"⟩,
     ⟨"check", "adequate", "(W and S) implies R"⟩] bounds

/-- The statements of `W` that a solution needs, as an Alloy module. The
command `adequate` is the check with all of `W`. For each statement `w` of
`W`, the command `needs_w` is the check without `w`: a counterexample shows
that the solution needs `w`. No counterexample shows nothing outside the
bounds. The command `possible` is the guard: if no behavior satisfies `W` and
`S`, each check passes for an empty reason. -/
def dependence {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Report.Render (F S)]
    {Γ : Context F} [Typed Γ.signature] (P : Problem Γ) (Sol : Solution Γ.K)
    (bounds : Bounds := {}) : Except String String :=
  let W := P.W
  let S := Sol.S
  let R := P.R
  moduleText Γ.stmts s!"What the solution of {P.name} needs of W" (W ++ S ++ R).eraseDups
    [s!"pred S \{ {conj S} }", s!"pred R \{ {conj R} }"]
    (⟨"run", "possible", s!"{conj W} and S"⟩ ::
     ⟨"check", "adequate", s!"({conj W} and S) implies R"⟩ ::
      W.map fun w =>
        ⟨"check", s!"needs_{sanitize (KeyName.name w)}",
          s!"({conj (W.filter (· ≠ w))} and S) implies R"⟩) bounds

end

end Alloy
