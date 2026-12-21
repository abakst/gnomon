import DarkCorners.Alloy
import Examples.HelloWorld

/-!
# hello_world: export to Alloy

Run this command in the root directory of the project. It writes one Alloy 6
module for each problem of the example to the directory `alloy`, or to the
directory that you give:

    lake env lean --run Examples/HelloWorld/Alloy.lean
    lake env lean --run Examples/HelloWorld/Alloy.lean some/directory

Then open a module in Alloy, or run its commands:

    java -jar alloy.jar exec -f -o alloy/out alloy/system.als

The modules are a tool to look at behaviors. They are not evidence, and the
development does not use them.
-/

open HelloWorld

/-- The types of the phenomena, for the export. -/
instance : Alloy.Typed Sig :=
  ⟨fun p => by obtain ⟨d, q⟩ := p; cases d <;> cases q <;> infer_instance⟩

/-- The problems to export, each with the name of its file: the higher step
of the cut, the lower problem, and the problem with its specification. -/
def problems : List (String × AdequacyClaim stmts) :=
  [("system", ⟨system, system.solution⟩), ("program", ⟨program, program.solution⟩),
   ("hello_world", ⟨endToEnd, endToEnd.solution⟩)]

def main (args : List String) : IO UInt32 := do
  let dir := System.FilePath.mk (args.headD "alloy")
  IO.FS.createDirAll dir
  let mut failed := false
  for (name, P) in problems do
    match Alloy.problem (ctx := ctx) P.problem P.solution with
    | .ok text =>
      let file := dir / s!"{name}.als"
      IO.FS.writeFile file text
      IO.println s!"wrote {file}"
    | .error e =>
      failed := true
      IO.eprintln s!"{name}: {e}"
  return if failed then 1 else 0
