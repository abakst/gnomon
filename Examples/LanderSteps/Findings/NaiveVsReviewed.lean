module

public import Examples.LanderSteps

/-!
# lander with steps: the naive development and the reviewed one

Findings about the model: what the review changed. No development uses a
theorem of this file.

- `same_requirements`: the two developments have the same requirements.
- `review_removed`, `review_added`: the change of the domain knowledge.
- `same_inside`: the two have the same statements about the inside of the
  descent control, the same platform, and the same timing part.
- `tool_results_differ`: each one trusts a different result of VeriFast.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps

/-- The two developments have the same requirements. -/
theorem same_requirements : Naive.endToEnd.R = endToEnd.R := rfl

/-- The review removed one statement from the domain knowledge: what the
designers believed about the sensor. -/
theorem review_removed : Naive.endToEnd.W \ endToEnd.W = {↑Landing.reads_only_on_contact} := by
  decide

/-- The review added three statements: the two about the legs that the
tests permit, and the requirement on the deployment. -/
theorem review_added : endToEnd.W \ Naive.endToEnd.W =
    {↑Landing.spurious_at_deploy, ↑Landing.deploys_high, ↑World.slow_descent} := by
  decide

/-- The two developments have the same statements about the drivers, the
engines and the clock, the same platform, and the same timing part. -/
theorem same_inside : Naive.completed.introduced = Reviewed.completed.introduced ∧
    Naive.completed.platform = Reviewed.completed.platform ∧
    Naive.completed.unimplemented = Reviewed.completed.unimplemented :=
  ⟨Naive.completed_introduced.trans Reviewed.completed_introduced.symm,
    Naive.completed_platform.trans Reviewed.completed_platform.symm,
    Naive.completed_unimplemented.trans Reviewed.completed_unimplemented.symm⟩

/-- The two implementations trust a different result of VeriFast each. -/
theorem tool_results_differ : Naive.implementation.result ≠ Reviewed.implementation.result := by
  decide

end LanderSteps
