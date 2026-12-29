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
  instance. For a person, the comment of the lasso has a table of the states
  and the statements that are false in the behavior, and each state of the
  lasso is one row (`st`). Each statement that is false has its own theorem
  `name_not_k`. Alloy says which statements are false (the signature
  `Verdict` of a module), and Lean checks each one.
- `alloy_check`: the tactic. It calculates the lists of statements of the
  query, and then uses `lasso_check`.
- `alloy_module% e`: the module `e` with its Lean text, for a generator.
- `Alloy.Example`: the generator of an example, with its `main`.

## Limits

"Limits" in `DarkCorners.Alloy` has each limit. Those of this file are 2 and
16 to 22 there. In short:

- Only a result "found" becomes a theorem.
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
  | .enum n cs, a =>
    match cs.find? fun c => enumAtom n c == a with
    | some c =>
      -- `call read_sensor` is the term `(.call .read_sensor)`
      let dotted := String.ofList ((c.toList.foldl (fun (acc : List Char × Bool) ch =>
        let start := (ch.isAlpha || ch == '_') && !acc.2
        ((if start then '.' :: acc.1 else acc.1) |> (ch :: ·), ch.isAlphanum || ch == '_'))
        ([], false)).1.reverse)
      pure (if c.contains ' ' then s!"({dotted})" else dotted)
    | none => throw s!"{a} is not a value of {n}"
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

/-- The pattern of a phenomenon of a signature from a context diagram: the
name `legs_sensor` gives `⟨.legs, .sensor⟩`. -/
def domainPattern {Sig : Signature} (p : Sig.Phenomenon) : String :=
  match (sanitize (Sig.phenomenonName p)).splitOn "_" with
  | d :: q :: rest => s!"⟨.{d}, .{"_".intercalate (q :: rest)}⟩"
  | _ => "_"

variable {Sig : Signature} [Typed Sig]

/-- The name of the column of a phenomenon. -/
def column (p : Sig.Phenomenon) : String := sanitize (Sig.phenomenonName p)

/-- The Lean term of the value of each phenomenon in a state. -/
def stateValues (s : InstanceState) : Except String (List String) :=
  (Report.phenomena Sig).mapM fun p => do
    let field := s!"World.{column p}"
    let some v := s.field field | throw s!"the instance has no field {field}"
    (valueTerm (Typed.hasTy p).ty v).mapError fun e => s!"{field}: {e}"

/-- The Lean text of the function `st` of a file of instances: a state from
the value of each phenomenon, in the order of the signature. With it, a state
of a lasso is one row. -/
def stText (names : Names Sig) : String :=
  let ps := Report.phenomena Sig
  let args := ps.map fun p =>
    s!"\n    ({column p} : Signature.denotation {names.sig} {names.pattern p})"
  let cases := ps.map fun p => s!"\n    | {names.pattern p} => {column p}"
  s!"/-- A state, from the value of each phenomenon:\n{", ".intercalate (ps.map column)}. -/\n" ++
    s!"@[reducible] def st{"".intercalate args} :\n    State {names.sig} :=\n" ++
    s!"  fun p => match p with{"".intercalate cases}\n"

private def pad (width : Nat) (s : String) : String :=
  s ++ String.ofList (List.replicate (width - s.length) ' ')

/-- The Lean term of the lasso of an instance: one row for each state, below
a line with the names of the phenomena. -/
def lassoTerm (i : Instance) : Except String String := do
  let cols := (Report.phenomena Sig).map column
  let rows ← i.states.mapM (stateValues (Sig := Sig))
  let widths := cols.zipIdx.map fun (c, n) =>
    (rows.map fun r => (r.getD n "").length).foldl max c.length
  let line (cells : List String) :=
    (" ".intercalate ((cells.zip widths).map fun (c, w) => pad w c)).trimAsciiEnd.toString
  let states := rows.map fun r => s!"st {line r}"
  let pre := states.take i.loop
  let first :: rest := states.drop i.loop | throw "the loop has no state"
  let list (l : List String) :=
    if l.isEmpty then "[]" else "[\n    " ++ ",\n    ".intercalate l ++ "]"
  return s!"  --   {line cols}\n  pre := {list pre}\n  first :=\n    {first}\n  rest := {list rest}"

/-- The table of the states of an instance, for a person: one row for each
state, one column for each phenomenon. -/
def tableText (i : Instance) : Except String String := do
  let cols := (Report.phenomena Sig).map column
  let rows ← i.states.mapM (stateValues (Sig := Sig))
  let row (cells : List String) := "| " ++ " | ".intercalate cells ++ " |"
  let body := rows.zipIdx.map fun (r, n) =>
    row ((if n == i.loop then s!"{n} (loop)" else toString n) :: r)
  return "\n".intercalate
    (row ("State" :: cols) :: row (("State" :: cols).map fun _ => "---") :: body)

variable {A : Type} [Scope Sig A] {K : Type} [DecidableEq K] [KeyName K] [Repr K]

/-- The statements of a query that are false in an instance: the statements
of the parts of `fails` for which the signature `Verdict` has `False`. -/
def falseKeys (q : Query K) (i : Instance) : List K :=
  (q.fails.flatMap (·.keys)).eraseDups.filter fun k =>
    (i.states.head?.bind (·.field s!"Verdict.{verdictField k}")) == some [["False"]]

/-- The text of a statement without its source. -/
private def shortText (t : String) : String :=
  ((t.splitOn " [Source:").headD t).trimAscii.toString

/-- The Lean text for one instance: the lasso `name`, the theorem
`name_found`, and one theorem `name_not_k` for each statement `k` that is
false in the instance. `module` is the Lean term of the module, and `place`
is the place of the query in it. The comment of the lasso has the table of
the states and the statements that are false. -/
def witnessText (names : Names Sig) (stmts : Table K (Stmt Sig A)) (name comment module : String)
    (q : Query K) (place : Nat) (i : Instance) : Except String String := do
  let false_ := falseKeys q i
  let model := s!"(⟨{names.interpretation}, {name}.trace⟩ : Structure {names.sig} (Trace {names.sig}))"
  let falseLines := false_.map fun k => s!"- `{KeyName.name k}`: {shortText (stmts k).text}"
  let doc := s!"{comment}\n\n{← tableText (Sig := Sig) i}\n\n" ++
    s!"After the last state, the behavior goes back to state {i.loop}." ++
    (if false_.isEmpty then "" else
      "\n\nFalse in this behavior:\n\n" ++ "\n".intercalate falseLines)
  let notTheorems := false_.map fun k =>
    s!"\n/-- `{KeyName.name k}` is false in `{name}`. -/\n" ++
    s!"theorem {name}_not_{sanitize (KeyName.name k)} :\n" ++
    s!"    ¬ Holds {model}\n      {names.stmts} [{reprStr k}] := by\n" ++
    "  lasso_check [Alloy.holds_cons, Alloy.holds_nil]\n"
  return s!"/-- {doc} -/\ndef {name} : Lasso {names.sig} where\n{← lassoTerm (Sig := Sig) i}\n\n" ++
    s!"theorem {name}_found :\n    (({module}).query {place}).FoundAt {names.stmts}\n" ++
    s!"      {model} := by\n" ++
    "  alloy_check\n" ++ "".intercalate notTheorems

/-! ## A generator for an example -/

/-- What a generator needs for one example. -/
structure Example (Sig : Signature) (K : Type) where
  /-- The title of the file of the instances. -/
  title : String
  /-- The command that writes the file, for its header. -/
  command : String
  /-- The modules that the file of the instances imports. -/
  imports : List String
  /-- The namespaces that it opens. -/
  opens : String
  /-- Its namespace. -/
  «namespace» : String
  names : Names Sig
  /-- The modules: the name of the Alloy file, the module, and its Lean text
  (`alloy_module%`). -/
  modules : List (String × Module K × String)
  /-- The bounds of each command. -/
  bounds : Bounds := {}

variable [Report.Render A]

/-- Write each module as Alloy text to the directory `dir`. -/
def Example.export (e : Example Sig K) (stmts : Table K (Stmt Sig A)) (dir : System.FilePath) :
    IO UInt32 := do
  IO.FS.createDirAll dir
  let mut failed := false
  for (name, m, _) in e.modules do
    match m.text stmts e.bounds with
    | .ok text =>
      let file := dir / s!"{name}.als"
      IO.FS.writeFile file text
      IO.println s!"wrote {file}"
    | .error err =>
      failed := true
      IO.eprintln s!"{name}: {err}"
  return if failed then 1 else 0

/-- Run Alloy on each module, and give the Lean text of the file of the
instances: a lasso and a theorem for each query with an instance. `dir` is a
directory for the files of the run. -/
def Example.witnesses (e : Example Sig K) (stmts : Table K (Stmt Sig A)) (jar dir : System.FilePath) :
    IO String := do
  let imports := "\n".intercalate (("DarkCorners.Alloy.Witness" :: e.imports).map (s!"public import {·}"))
  let mut text := s!"module

{imports}

/-!
# {e.title}: the instances of Alloy, checked by Lean

Generated by `{e.command}`. Do not edit.

For each query of the Alloy modules of the example for which Alloy found a
behavior, this file has the behavior as a lasso and a theorem: the behavior
is an instance of the query (`Alloy.Query.FoundAt`). The kernel checks the
proof. The theorem does not depend on Alloy or on the export.

A query with no instance has no theorem here: that result is true within the
bounds only.
-/

open DarkCorners {e.opens}

@[expose] public section

namespace {e.namespace}

/-- The interpretation of the informal statements in which each one is
true. -/
def allTrue : Interpretation {e.names.sig} (Trace {e.names.sig}) :=
  fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

{stText e.names}
"
  for (name, m, lean) in e.modules do
    let alloy ← IO.ofExcept ((m.text stmts e.bounds).mapError fun err => IO.userError s!"{name}: {err}")
    let results ← Alloy.run jar dir name alloy (m.queries.map (·.name))
    for (r, place) in results.zipIdx do
      let some i := r.instance? | continue
      let comment := s!"`{name}.als`, `{r.command}`."
      match witnessText e.names stmts s!"{name}_{r.command}" comment lean (m.query place) place i with
      | .ok t => text := text ++ t ++ "\n"
      | .error err => throw <| IO.userError s!"{name}, {r.command}: {err}"
  return text ++ s!"end {e.namespace}\n"

/-- The `main` of a generator. With no argument, or with a directory: write
the Alloy modules. With `witnesses` and the jar of Alloy: run Alloy and write
the file of the instances to `witnessFile`, or to the file that the next
argument gives. -/
def Example.main (e : Example Sig K) (stmts : Table K (Stmt Sig A)) (alloyDir : System.FilePath)
    (witnessFile : System.FilePath) (args : List String) : IO UInt32 := do
  if let "witnesses" :: jar :: rest := args then
    let file := (rest.head?.map System.FilePath.mk).getD witnessFile
    IO.FS.writeFile file (← e.witnesses stmts jar (alloyDir / "run"))
    IO.println s!"wrote {file}"
    return 0
  e.export stmts (System.FilePath.mk (args.headD alloyDir.toString))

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

/-- The values of an enumeration, as text: the name of a constructor with no
argument, or a constructor with its arguments (`call read_sensor`). Each
argument must have a type that is an enumeration. `seen` has the types that
are open, to refuse a recursive type. -/
private partial def enumValues (name : Name) (seen : List Name := []) : MetaM (List String) := do
  if seen.contains name then throwError "{name} is a recursive type: it is not an enumeration"
  let .inductInfo info ← getConstInfo name | throwError "{name} is not an inductive type"
  unless info.numParams == 0 && info.numIndices == 0 do
    throwError "{name} has parameters: it is not an enumeration"
  let values ← info.ctors.mapM fun c => do
    let cinfo ← getConstInfo c
    Meta.forallTelescope cinfo.type fun xs _ => do
      let args ← xs.toList.mapM fun x => do
        let ty ← Meta.whnfR (← Meta.inferType x)
        let .const t _ := ty
          | throwError "the argument {ty} of {c} does not have a type that is an enumeration"
        let vs ← enumValues t (name :: seen)
        return vs.map fun v => if v.contains ' ' then s!"({v})" else v
      -- each choice of the arguments
      let choices := args.foldl (fun acc vs => acc.flatMap fun a => vs.map fun v => a ++ [v]) [[]]
      return choices.map fun choice => " ".intercalate (c.getString! :: choice)
  return values.flatten

/-- `alloy_enum% E` is the type of the enumeration `E` for the export: its
name and its values. A constructor can have arguments, if the type of each
one is an enumeration: `call read_sensor` is then one value. For an
instance:

    instance : Alloy.HasTy E := ⟨alloy_enum% E⟩ -/
elab "alloy_enum% " e:ident : term => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo e
  let values ← enumValues name
  return mkApp2 (mkConst ``Alloy.Ty.enum) (toExpr name.getString!) (toExpr values)

/-- `alloy_check` proves that the behavior of a lasso is an instance of a
query: a goal `q.FoundAt stmts ⟨i, l.trace⟩`. -/
syntax (name := alloyCheck) "alloy_check" : tactic

@[tactic alloyCheck] def evalAlloyCheck : Tactic := fun _ => do
  evalTactic (← `(tactic| unfold Alloy.Query.FoundAt))
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  replaceMainGoal [← g.change (← evalKeyLists t)]
  evalTactic (← `(tactic| simp only [Alloy.NoneHold, and_true]))
  try
    evalTactic (← `(tactic| lasso_check [Alloy.holds_cons, Alloy.holds_nil]))
  catch err =>
    if err matches .internal .. then throw err
    throwError "alloy_check: Lean cannot show that the behavior is an instance of the query. \
      The behavior is not an instance (the export to Alloy, Alloy, or the code that reads the \
      instance is wrong, or a person changed the lasso), or Lean cannot calculate a \
      statement. The error of `lasso_check`:\n{err.toMessageData}"

end Alloy

end
