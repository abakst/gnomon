import DarkCorners.Alloy.Bridge
import Examples.LanderSteps.Findings.AlloyWitnesses

/-!
# lander with steps: what the instances of Alloy show

Findings about the model. No development uses a theorem of this file.

`Findings/AlloyWitnesses.lean` has each behavior that Alloy found, with a
theorem that Lean checks. This file says some of those theorems again with
the words of the library (`DarkCorners.Alloy.Bridge`). No person wrote a
behavior or a proof about a behavior for these results.

- `endToEnd_nonVacuous`, `naive_nonVacuous`: the end-to-end problems are not
  vacuous. `System/NonVacuity.lean` has the same results with a behavior that
  a person wrote.
- `latch_not_adequate`: the latching design is not adequate with the
  reviewed domain knowledge. The behavior is the loss.
- `test_fits_reviewed`: the test of the legs and the reviewed domain
  knowledge are true together.
- `test_blames`: the test of the legs and the naive domain knowledge without
  `reads_only_on_contact` are true together.
- `review_permits`: a behavior that the reviewed domain knowledge permits
  and the naive one does not.
- `filter_needs_spurious_at_deploy`: without `spurious_at_deploy`, the
  reviewed domain knowledge and the filtering design do not give the
  requirements.
- `requirements_need_cuts_later`: without `cuts_later`, the reviewed domain
  knowledge and the filtering design do not give the requirements.

These results do not depend on Alloy, on the export, or on the bounds of
Alloy. Results of the form "Alloy found no behavior" are not here.
-/

open DarkCorners LanderSteps LanderSteps.AlloyModules LanderSteps.AlloyWitnesses

namespace LanderSteps.Imported

/-- A model from a lasso. -/
abbrev model (l : Lasso Sig) : Structure Sig (Trace Sig) := ⟨allTrue, l.trace⟩

theorem endToEnd_nonVacuous : endToEnd.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous reviewed_nonvacuous_found

theorem naive_nonVacuous : Naive.endToEnd.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous naive_nonvacuous_found

/-- **The loss.** -/
theorem latch_not_adequate : ¬ Naive.design.Adequate (B := Trace Sig) latchReviewed :=
  Alloy.Module.problem_not_adequate latch_reviewed_adequate_found

theorem test_fits_reviewed :
    Holds (model test_reviewed_all_true) ctx.stmts (endToEnd.W ∪ {↑Observation.deploy_test}) :=
  (Alloy.Module.statements_all_true _ _ _ _).mp test_reviewed_all_true_found

theorem test_blames :
    Holds (model blame_naive_without_reads_only_on_contact) ctx.stmts {↑Observation.deploy_test} ∧
    Holds (model blame_naive_without_reads_only_on_contact) ctx.stmts
      (Naive.endToEnd.W.filter (· ≠ ↑Landing.reads_only_on_contact)) :=
  (Alloy.Module.blame_without _ _ _ _ _ (j := 4) rfl).mp
    blame_naive_without_reads_only_on_contact_found

theorem review_permits :
    Holds (model naive_vs_reviewed_only_reviewed) ctx.stmts endToEnd.W ∧
    ¬ Holds (model naive_vs_reviewed_only_reviewed) ctx.stmts Naive.endToEnd.W :=
  (Alloy.Module.difference_second _ _ _ _ _ _ _).mp naive_vs_reviewed_only_reviewed_found

theorem filter_needs_spurious_at_deploy :
    Holds (model needs_reviewed_needs_spurious_at_deploy) ctx.stmts
      (endToEnd.W.filter (· ≠ ↑Landing.spurious_at_deploy)) ∧
    Holds (model needs_reviewed_needs_spurious_at_deploy) ctx.stmts design.S ∧
    ¬ Holds (model needs_reviewed_needs_spurious_at_deploy) ctx.stmts endToEnd.R :=
  (Alloy.Module.dependence_needs _ _ _ (j := 4) rfl).mp needs_reviewed_needs_spurious_at_deploy_found

theorem requirements_need_cuts_later :
    Holds (model spec_reviewed_needs_cuts_later) ctx.stmts endToEnd.W ∧
    Holds (model spec_reviewed_needs_cuts_later) ctx.stmts (design.S.filter (· ≠ ↑Design.cuts_later)) ∧
    ¬ Holds (model spec_reviewed_needs_cuts_later) ctx.stmts endToEnd.R :=
  (Alloy.Module.specDependence_needs _ _ _ (j := 1) rfl).mp spec_reviewed_needs_cuts_later_found

end LanderSteps.Imported
