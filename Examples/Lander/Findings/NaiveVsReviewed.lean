module

public import Examples.Lander

/-!
# lander: the naive development and the reviewed one

Findings about the model: what the review changed. The two developments have
the same requirements. They differ in what a person must accept. No
development uses a theorem of this file.

- `review_removed`, `review_added`: the change of the domain knowledge.
- `platform_removed`, `platform_added`: the change of the platform.
- `tool_results_differ`: each one trusts a different result of VeriFast.
- `filter_naive_adequate`: the filtering design is adequate also with the
  naive domain knowledge.
-/

@[expose] public section

open DarkCorners

namespace Lander

open Architecture

/-- The review took the false statement about the sensor out of the domain
knowledge. -/
theorem review_removed : Naive.endToEnd.W \ Reviewed.endToEnd.W =
    {↑Landing.reads_only_on_contact} := by
  decide

/-- The review added the two statements about the legs that the tests
permit. -/
theorem review_added : Reviewed.endToEnd.W \ Naive.endToEnd.W =
    {↑Landing.spurious_at_deploy, ↑Landing.deploys_high} := by
  decide

/-- The platform lost one assumption: the initial value of the latch,
because the new code has no latch. -/
theorem platform_removed : Naive.platform \ Reviewed.platform = {↑Tool.latch_init} := by
  decide

/-- The platform got no new assumption. -/
theorem platform_added : Reviewed.platform \ Naive.platform = ∅ := by
  decide

/-- The two implementations trust a different result of VeriFast each. -/
theorem tool_results_differ :
    Naive.implementation.result ≠ Reviewed.implementation.result := by
  decide

/-- The filtering design is adequate also with the naive domain knowledge. -/
theorem filter_naive_adequate : Candidate.filterNaive.solution.Adequate (B := Trace Sig) Candidate.filterNaive :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr (filtering_naive ((naiveW_iff m).mp h.1) ((filter_iff m).mp h.2))

end Lander
