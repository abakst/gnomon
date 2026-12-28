module

public import Examples.Lander
import DarkCorners.Alloy.Bridge
import Examples.Lander.Findings.AlloyWitnesses

/-!
# lander: counterexamples

Findings about the model. No development uses a theorem of this file.

- `latch_reviewed_not_adequate`: the design that flew is not adequate with
  the reviewed domain knowledge. The behavior is an instance of Alloy:
  `AlloyWitnesses.latch_reviewed_adequate`.
- `deploy_test_refutes_naive`: no behavior satisfies the test of the legs and
  the naive domain knowledge.
- `deploy_test_fits_reviewed`: the descent satisfies the test and the
  reviewed domain knowledge.
- `requirement_is_not_a_spec`, `each_machine_has_its_specification`,
  `latch_state_is_not_a_spec`, `latch_state_is_not_about_the_world`: a
  statement that the scope check refuses as a specification, or as domain
  knowledge.
-/

@[expose] public section

open DarkCorners

namespace Lander

open Architecture

/-! # The designs and the test of the legs -/

/-- **The design that flew is not adequate with the reviewed `W`.** Alloy
found the behavior, and Lean checks it:
`AlloyWitnesses.latch_reviewed_adequate`. It satisfies `W` and `S`, and
`no_early_cutoff` is false in it: the engines stop above the surface. -/
theorem latch_reviewed_not_adequate : ¬ Candidate.latchReviewed.solution.Adequate (B := Trace Sig) Candidate.latchReviewed :=
  Alloy.Module.problem_not_adequate AlloyWitnesses.latch_reviewed_adequate_found

/-- The test of the legs falsifies the naive `W`. -/
theorem deploy_test_refutes_naive (m : M) (obs : Holds m ctx.stmts {↑Observation.deploy_test}) :
    ¬ Holds m ctx.stmts Naive.endToEnd.W := by
  intro h
  obtain ⟨n, -, hs, hl⟩ := (test_iff m).mp obs
  have := ((naiveW_iff m).mp h).onlyContact n hs
  rw [hl] at this
  exact Bool.noConfusion this

/-- The reviewed `W` permits the test of the legs. -/
theorem deploy_test_fits_reviewed :
    Holds (⟨noInformal, descent⟩ : M) ctx.stmts (Reviewed.endToEnd.W ∪ {↑Observation.deploy_test}) :=
  (holds_union _ _ _ _).mpr ⟨(reviewedW_iff _).mpr reviewed_descent,
    (test_iff _).mpr ⟨0, by simp [descent]⟩⟩

/-! # The requirement is not a specification

The first idea for a specification is the requirement itself: "shut the
engines down only on the surface". It is not a specification: it reads
`landed`, and the machine does not see `landed`. The scope check of
`Problem` refuses it. To write `S`, a person must say how the machine knows
that the lander is on the surface. That is domain knowledge, and it goes into
`W`, where a reviewer reads it. -/

theorem requirement_is_not_a_spec :
    ¬ ∀ p ∈ (Scope.scope (ctx.stmts ↑Mission.no_early_cutoff) : PhenSet Sig),
      diagram.classOf controlMachine p ∈ envReads ∩ machineReads := by
  decide

/-- The design for the engines is a specification of the descent control, and
not of the software: it reads `cutoff`, and the software does not see the
engines. The contract of `step` is a specification of the software, and not
of the descent control: it reads the command, and the command is inside the
descent control. So each machine has its specification, and the rule
`refineNarrow` connects the two. -/
theorem each_machine_has_its_specification :
    Naive.design.ScopeOK Naive.endToEnd ∧
      ¬ (Naive.design.lift refinement).ScopeOK Naive.software ∧
        Naive.software.solution.ScopeOK Naive.software ∧
          ¬ Naive.software.solution.ScopeOK (Naive.endToEnd.lift refinement) := by
  decide

/-- A statement about the latch of `latch.c` is not a specification either:
it reads `indicated`, and the environment does not see the state of the
machine. The contract says what the software commands, not how it keeps the
report of the sensor. -/
theorem latch_state_is_not_a_spec :
    ¬ ∀ p ∈ (Scope.scope latchState : PhenSet Architecture.Sig),
      Architecture.diagram.classOf softwareMachine p ∈ envReads ∩ machineReads := by
  decide

/-- It is also not domain knowledge and not a requirement: `W` and `R` are
about what the environment can read. -/
theorem latch_state_is_not_about_the_world :
    ¬ ∀ p ∈ (Scope.scope latchState : PhenSet Architecture.Sig),
      Architecture.diagram.classOf softwareMachine p ∈ envReads := by
  decide

end Lander
