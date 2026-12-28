module

public import DarkCorners.Alloy

/-!
# Run Alloy and read its instances

`Alloy.run` writes a module to a file, runs each of its commands with Alloy 6,
and reads the instance of each command that has one.

An instance is a finite sequence of states with a loop back: a lasso. This
file reads it as text. It does not give the instance a meaning: a different
file makes a behavior of the library from it, and Lean checks that behavior.
So nothing here is trusted. If Alloy or this file is wrong, the check fails.

## The output of Alloy

    java -jar alloy.jar exec -f -t text -o DIR FILE

writes the file `DIR/<command>-solution-0.txt` for each command with an
instance. A state starts with a line `------State 1 (loop)-------`: the mark
`(loop)` is on the state that comes after the last state. A field is a line

    this/World<:legs_sensor={World$0->True$0}

The output with `-t json` is not used: Alloy 6.2.0 does not write the loop
state there.
-/

public section

namespace Alloy

/-- The value of a field in a state: its tuples, without the atom of the
signature. An atom is written without the number that Alloy adds: `True`, not
`True$0`. -/
abbrev Tuples := List (List String)

/-- A state of an instance: the value of each field. The name of a field has
the name of its signature: `World.legs_sensor`. -/
abbrev InstanceState := List (String × Tuples)

/-- An instance of a command: its states, and the index of the state that
comes after the last state. -/
structure Instance where
  states : List InstanceState
  loop : Nat

/-- The value of a field in a state. -/
def InstanceState.field (s : InstanceState) (name : String) : Option Tuples :=
  s.lookup name

private def atom (a : String) : String :=
  (a.splitOn "$").headD a

/-- A line of a field: `this/World<:legs_sensor={World$0->True$0}`. Lines
that are not about a field of a signature of the module give `none`. -/
private def fieldLine (line : String) : Option (String × Tuples) := do
  let [lhs, rhs] := line.splitOn "={" | none
  let [sig, field] := lhs.splitOn "<:" | none
  let sig ← (sig.splitOn "this/")[1]?
  let body := (rhs.splitOn "}").headD ""
  let tuples := if body.isEmpty then [] else
    (body.splitOn ", ").map fun t => ((t.splitOn "->").drop 1).map atom
  return (s!"{sig}.{field}", tuples)

/-- Read the text that Alloy writes for an instance. -/
def Instance.parse (text : String) : Except String Instance := do
  let mut states : Array InstanceState := #[]
  let mut loop : Option Nat := none
  for line in text.splitOn "\n" do
    if line.startsWith "------State " then
      if (line.splitOn "(loop)").length > 1 then loop := some states.size
      states := states.push []
    else if let some f := fieldLine line then
      if states.isEmpty then throw "a field before the first state"
      states := states.modify (states.size - 1) (· ++ [f])
  if states.isEmpty then throw "the text has no state"
  let some back := loop | throw "the text has no loop state"
  return ⟨states.toList, back⟩

/-- The result of a command: an instance, or none within the bounds. -/
structure Result where
  command : String
  instance? : Option Instance

/-- Run each command of the module `text` with the Alloy at `jar`. `dir` is a
directory for the files of this run: the module is `dir/name.als`. -/
def run (jar dir : System.FilePath) (name text : String) (commands : List String) :
    IO (List Result) := do
  IO.FS.createDirAll dir
  let file := dir / s!"{name}.als"
  let out := dir / name
  IO.FS.writeFile file text
  let r ← IO.Process.output
    { cmd := "java", args := #["-jar", jar.toString, "exec", "-f", "-t", "text",
                               "-o", out.toString, file.toString] }
  if r.exitCode != 0 then
    throw <| IO.userError s!"Alloy failed on {file}:\n{r.stdout}\n{r.stderr}"
  commands.mapM fun c => do
    let solution := out / s!"{c}-solution-0.txt"
    if ← solution.pathExists then
      match Instance.parse (← IO.FS.readFile solution) with
      | .ok i => return ⟨c, some i⟩
      | .error e => throw <| IO.userError s!"{solution}: {e}"
    else return ⟨c, none⟩

end Alloy
