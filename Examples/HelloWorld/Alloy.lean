import Examples.HelloWorld.Alloy.Modules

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

This command runs Alloy and writes `Examples/HelloWorld/AlloyWitnesses.lean`:
each behavior that Alloy found, as a lasso, with a theorem that Lean checks:

    lake env lean --run Examples/HelloWorld/Alloy.lean witnesses alloy.jar

The modules are in `Examples/HelloWorld/Alloy/Modules.lean`.
-/

open HelloWorld HelloWorld.AlloyModules

def main (args : List String) : IO UInt32 :=
  «example».main ctx.stmts "alloy" "Examples/HelloWorld/AlloyWitnesses.lean" args
