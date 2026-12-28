import DarkCorners.Alloy.Witness
import Examples.LanderSteps.System.Model

/-!
# lander with steps: the Alloy modules

The queries of the system level, as values. `Examples/LanderSteps/Alloy.lean`
writes them as Alloy text, and
`Examples/LanderSteps/Findings/AlloyWitnesses.lean` has a theorem for each
query with an instance.
-/

open DarkCorners LanderSteps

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

/-- How the generator writes Lean text for the signature. -/
def names : Alloy.Names Sig where
  sig := "Sig"
  pattern := fun p =>
    match (Alloy.sanitize (Sig.phenomenonName p)).splitOn "_" with
    | [d, q] => s!"⟨.{d}, .{q}⟩"
    | _ => "_"
  stmts := "ctx.stmts"
  interpretation := "allTrue"

end LanderSteps.AlloyModules
