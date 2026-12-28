module

public import DarkCorners.Alloy.Witness
public import Examples.LanderSteps.System.Model
public import Examples.LanderSteps.Architecture.Model

/-!
# lander with steps: the Alloy modules

The queries of the system level, as values, and the two parts of the
software at the architecture level (`architectureModules`). The architecture
level has an enumeration (`SoftwareAction`), ghosts, and statements of the system level
with the phenomena of the architecture level in place.

The statements `latch_machine` and `filter_machine` are not in a module: the
update of their ghost runs a state machine on a list of events, and the
export has no form for it. The joined problem `software` is not here: Alloy
finds its behaviors only with 20 states or more, and that takes a minute or
more. `Examples/LanderSteps/Alloy.lean` has the numbers, and "Limits" in
`DarkCorners.Alloy` has each limit of the export.

The queries of the system level: `Examples/LanderSteps/Alloy.lean`
writes them as Alloy text, and
`Examples/LanderSteps/Findings/AlloyWitnesses.lean` has a theorem for each
query with an instance.
-/

open DarkCorners LanderSteps

@[expose] public section

namespace LanderSteps.AlloyModules

instance : Alloy.Typed Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩

/-- The latching design with the reviewed domain knowledge: a candidate that
is not adequate. -/
def latchReviewed : Problem ctx := { endToEnd with name := "latch_reviewed" }

/-- The filtering design with the naive domain knowledge: a candidate that
is adequate. -/
def filterNaive : Problem ctx := { Naive.endToEnd with name := "filter_naive" }

/-- The modules to export, each with the name of its file and its Lean
text. -/
def modules : List (String × Alloy.Module ctx.K × String) :=
  [("naive", alloy_module% (Alloy.Module.problem Naive.endToEnd Naive.design)),
   ("reviewed", alloy_module% (Alloy.Module.problem endToEnd design)),
   ("latch_reviewed", alloy_module% (Alloy.Module.problem latchReviewed Naive.design)),
   ("filter_naive", alloy_module% (Alloy.Module.problem filterNaive design)),
   ("test_naive", alloy_module% (Alloy.Module.statements "The naive W and the test of the legs"
      (Naive.endToEnd.W ∪ {↑Observation.deploy_test}))),
   ("test_reviewed", alloy_module% (Alloy.Module.statements "The reviewed W and the test of the legs"
      (endToEnd.W ∪ {↑Observation.deploy_test}))),
   ("naive_vs_reviewed", alloy_module% (Alloy.Module.difference "The naive W and the reviewed W"
      "naive" "reviewed" Naive.endToEnd.W endToEnd.W)),
   ("blame_naive", alloy_module% (Alloy.Module.blame "The statement of the naive W that the test refutes"
      {↑Observation.deploy_test} Naive.endToEnd.W)),
   ("derived_reviewed", alloy_module% (Alloy.Module.derived
      "The statements of the reviewed W that the others give" endToEnd.W)),
   ("spec_naive", alloy_module% (Alloy.Module.specDependence Naive.endToEnd Naive.design)),
   ("spec_reviewed", alloy_module% (Alloy.Module.specDependence endToEnd design)),
   ("needs_naive", alloy_module% (Alloy.Module.dependence Naive.endToEnd Naive.design)),
   ("needs_filter_naive", alloy_module% (Alloy.Module.dependence filterNaive design)),
   ("needs_reviewed", alloy_module% (Alloy.Module.dependence endToEnd design))]

/-- The generator of the example. -/
def «example» : Alloy.Example Sig ctx.K where
  title := "lander with steps"
  command := "lake env lean --run Examples/LanderSteps/Alloy.lean witnesses alloy.jar"
  imports := ["Examples.LanderSteps.Alloy.Modules"]
  opens := "LanderSteps LanderSteps.AlloyModules"
  «namespace» := "LanderSteps.AlloyWitnesses"
  names :=
    { sig := "Sig"
      pattern := Alloy.domainPattern
      stmts := "ctx.stmts"
      interpretation := "allTrue" }
  modules := modules

instance : Alloy.HasTy Architecture.SoftwareAction := ⟨alloy_enum% Architecture.SoftwareAction⟩

instance : Alloy.Typed Architecture.Sig :=
  ⟨fun p => by obtain ⟨d, q⟩ := p; cases d <;> cases q <;> infer_instance⟩

/-- The modules of the architecture level: the function part and the timing
part of the software. -/
def architectureModules : List (String × Alloy.Module Architecture.ctx.K × String) :=
  [("function", alloy_module% (Alloy.Module.problem LanderSteps.function
      LanderSteps.function.solution)),
   ("latch_function", alloy_module% (Alloy.Module.problem LanderSteps.Naive.function
      LanderSteps.Naive.function.solution)),
   ("timing", alloy_module% (Alloy.Module.problem LanderSteps.timing
      LanderSteps.timing.solution))]

/-- The generator of the architecture level. -/
def architectureExample : Alloy.Example Architecture.Sig Architecture.ctx.K where
  title := "lander with steps, the architecture level"
  command := "lake env lean --run Examples/LanderSteps/Alloy.lean witnesses alloy.jar"
  imports := ["Examples.LanderSteps.Alloy.Modules"]
  opens := "LanderSteps LanderSteps.AlloyModules"
  «namespace» := "LanderSteps.AlloyWitnessesArchitecture"
  names :=
    { sig := "Architecture.Sig", pattern := Alloy.domainPattern, stmts := "Architecture.ctx.stmts"
      interpretation := "allTrue" }
  modules := architectureModules

end LanderSteps.AlloyModules
