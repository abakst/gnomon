module

public import DarkCorners.Alloy.Witness
public import Examples.Lander.Model
public import Examples.Lander.Architecture

/-!
# lander: the Alloy modules

The queries of the two levels, as values. `Examples/Lander/Alloy.lean` writes
them as Alloy text. `Examples/Lander/Findings/AlloyWitnesses.lean` and
`Examples/Lander/Findings/AlloyWitnessesSoftware.lean` have a theorem for
each query with an instance.
-/

open DarkCorners Lander

@[expose] public section

namespace Lander.AlloyModules

instance : Alloy.Typed Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩
instance : Alloy.Typed Architecture.Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩

/-- The modules of the system level, each with the name of its file and its
Lean text. -/
def modules : List (String × Alloy.Module ctx.K × String) :=
  [("naive", alloy_module% (Alloy.Module.problem Naive.endToEnd Naive.design)),
   ("reviewed", alloy_module% (Alloy.Module.problem Reviewed.endToEnd Reviewed.design)),
   ("latch_reviewed", alloy_module% (Alloy.Module.problem Candidate.latchReviewed
      Candidate.latchReviewed.solution)),
   ("filter_naive", alloy_module% (Alloy.Module.problem Candidate.filterNaive
      Candidate.filterNaive.solution)),
   ("test_naive", alloy_module% (Alloy.Module.statements "The naive W and the test of the legs"
      (Naive.endToEnd.W ∪ {↑Observation.deploy_test}))),
   ("test_reviewed", alloy_module% (Alloy.Module.statements "The reviewed W and the test of the legs"
      (Reviewed.endToEnd.W ∪ {↑Observation.deploy_test}))),
   ("naive_vs_reviewed", alloy_module% (Alloy.Module.difference "The naive W and the reviewed W"
      "naive" "reviewed" Naive.endToEnd.W Reviewed.endToEnd.W)),
   ("blame_naive", alloy_module% (Alloy.Module.blame "The statement of the naive W that the test refutes"
      {↑Observation.deploy_test} Naive.endToEnd.W)),
   ("derived_reviewed", alloy_module% (Alloy.Module.derived
      "The statements of the reviewed W that the others give" Reviewed.endToEnd.W)),
   ("spec_naive", alloy_module% (Alloy.Module.specDependence Naive.endToEnd Naive.design)),
   ("spec_reviewed", alloy_module% (Alloy.Module.specDependence Reviewed.endToEnd Reviewed.design)),
   ("needs_naive", alloy_module% (Alloy.Module.dependence Naive.endToEnd Naive.design)),
   ("needs_filter_naive", alloy_module% (Alloy.Module.dependence Candidate.filterNaive
      Candidate.filterNaive.solution)),
   ("needs_reviewed", alloy_module% (Alloy.Module.dependence Reviewed.endToEnd Reviewed.design))]

/-- The modules of the architecture level. -/
def softwareModules : List (String × Alloy.Module Architecture.ctx.K × String) :=
  [("naive_software", alloy_module% (Alloy.Module.problem Naive.software Naive.software.solution)),
   ("reviewed_software", alloy_module% (Alloy.Module.problem Reviewed.software
      Reviewed.software.solution))]

/-- The generator of the system level. -/
def «example» : Alloy.Example Sig ctx.K where
  title := "lander"
  command := "lake env lean --run Examples/Lander/Alloy.lean witnesses alloy.jar"
  imports := ["Examples.Lander.Alloy.Modules"]
  opens := "Lander Lander.AlloyModules"
  «namespace» := "Lander.AlloyWitnesses"
  names :=
    { sig := "Sig", pattern := Alloy.domainPattern, stmts := "ctx.stmts"
      interpretation := "allTrue" }
  modules := modules

/-- The generator of the architecture level. -/
def softwareExample : Alloy.Example Architecture.Sig Architecture.ctx.K where
  title := "lander, the architecture level"
  command := "lake env lean --run Examples/Lander/Alloy.lean witnesses alloy.jar"
  imports := ["Examples.Lander.Alloy.Modules"]
  opens := "Lander Lander.AlloyModules"
  «namespace» := "Lander.AlloyWitnessesSoftware"
  names :=
    { sig := "Architecture.Sig", pattern := Alloy.domainPattern, stmts := "Architecture.ctx.stmts"
      interpretation := "allTrue" }
  modules := softwareModules

end Lander.AlloyModules
