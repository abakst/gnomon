module

public import DarkCorners.Alloy.Witness
public import Examples.HelloWorld.Model

/-!
# hello_world: the Alloy modules

The queries of the first level, as values. `Examples/HelloWorld/Alloy.lean`
writes them as Alloy text, and `Examples/HelloWorld/AlloyWitnesses.lean` has
a theorem for each query with an instance.

Only the problem of the first level has a module. The problem of the program
(`program`) has none: its domain knowledge says that the program counter
increases at each instant. Alloy looks at behaviors that are a finite
sequence of states with a loop back, and no such behavior satisfies that
statement. Each command of such a module finds nothing, and `check adequate`
passes for an empty reason. See "Limits" in `DarkCorners.Alloy`, 5 and 6.
-/

open DarkCorners HelloWorld

@[expose] public section

namespace HelloWorld.AlloyModules

/-- The types of the phenomena, for the export. -/
instance : Alloy.Typed Sig :=
  ⟨fun p => by obtain ⟨d, q⟩ := p; cases d <;> cases q <;> infer_instance⟩

/-- The modules to export, each with the name of its file and its Lean
text. -/
def modules : List (String × Alloy.Module ctx.K × String) :=
  [("hello_world", alloy_module% (Alloy.Module.problem endToEnd calls))]

/-- The generator of the example. -/
def «example» : Alloy.Example Sig ctx.K where
  title := "hello_world"
  command := "lake env lean --run Examples/HelloWorld/Alloy.lean witnesses alloy.jar"
  imports := ["Examples.HelloWorld.Alloy.Modules"]
  opens := "HelloWorld HelloWorld.AlloyModules"
  «namespace» := "HelloWorld.AlloyWitnesses"
  names :=
    { sig := "Sig", pattern := Alloy.domainPattern, stmts := "ctx.stmts"
      interpretation := "allTrue" }
  modules := modules

end HelloWorld.AlloyModules
