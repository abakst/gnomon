import DarkCorners.Alloy
import Examples.HelloWorld

/-!
# hello_world: export to Alloy

Run this command in the root directory of the project. It writes one Alloy 6
module to the directory `alloy`, or to the directory that you give:

    lake env lean --run Examples/HelloWorld/Alloy.lean
    lake env lean --run Examples/HelloWorld/Alloy.lean some/directory

Then open a module in Alloy, or run its commands:

    java -jar alloy.jar exec -f -o alloy/out alloy/hello_world.als

`scripts/alloy-check.sh` runs each command of each module and compares the
results with `Examples/alloy-results.txt`.

The modules are a tool to look at behaviors. They are not evidence, and the
development does not use them.

Only the problem of the first level is exported. The problem of the program
(`program`) has no module: its domain knowledge says that the program counter
increases at each instant. Alloy looks at behaviors that are a finite
sequence of states with a loop back, and no such behavior satisfies that
statement. Each command of such a module finds nothing, and `check adequate`
passes for an empty reason.
-/

open HelloWorld

/-- The types of the phenomena, for the export. -/
instance : Alloy.Typed Sig :=
  ⟨fun p => by obtain ⟨d, q⟩ := p; cases d <;> cases q <;> infer_instance⟩

/-- The modules to export, each with the name of its file: the problem with
its specification. -/
def modules : List (String × Except String String) :=
  [("hello_world", Alloy.problem endToEnd calls)]

def main (args : List String) : IO UInt32 := do
  let dir := System.FilePath.mk (args.headD "alloy")
  IO.FS.createDirAll dir
  let mut failed := false
  for (name, m) in modules do
    match m with
    | .ok text =>
      let file := dir / s!"{name}.als"
      IO.FS.writeFile file text
      IO.println s!"wrote {file}"
    | .error e =>
      failed := true
      IO.eprintln s!"{name}: {e}"
  return if failed then 1 else 0
