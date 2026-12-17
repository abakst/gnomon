import DarkCorners.Evidence
import Examples.Lander.Model
import Examples.Lander.Proofs

/-!
# lander

The touchdown monitor of a Mars lander. Read in this order:

1. `Model.lean`: the phenomena, the statements, the problems, and the
   certificates.
2. This file: the two developments with their implementations, what a person
   must accept for each one, and what the review changed.

`Proofs.lean` has the proofs only. The C files and the annotations for
VeriFast are in `Examples/Lander/vf`.

Each of `Naive` and `Reviewed` has two parts:

- `development`: `W, S ⊢ R`, with two levels: `system` and `software`. The
  specification of `software` is the contract of the function `step`. Each
  claim has a proof in Lean. The development trusts nothing.
- `implementation`: `M, P ⊢ S`. The C file on the platform implements the
  contract. The evidence is the certificate of VeriFast.

`completed` is the one object that has the two, and `final` is the
end-to-end claim. All that a person must accept is reachable from
`completed`:

| What | Where | About |
|---|---|---|
| domain knowledge | `endToEnd.W` | the lander, its legs, its radar, the valve |
| platform | `completed.platform` | what the program runs on |
| result of the tool | `completed.toolResults` | VeriFast |
| specification with no implementation | `completed.unimplemented` | nothing |
-/

open DarkCorners

namespace Lander

/-! # The requirement is not a specification

The first idea for a specification is the requirement itself: "shut the
engines down only on the surface". It is not a specification: it reads
`landed`, and the machine does not see `landed`. The scope check of
`Problem` refuses it. To write `S`, a person must say how the machine knows
that the lander is on the surface. That is domain knowledge, and it goes into
`W`, where a reviewer reads it. -/

theorem requirement_is_not_a_spec :
    ¬ ∀ p ∈ (Scope.scope (stmts ↑Mission.no_early_cutoff) : PhenSet Sig),
      systemClass p ∈ envReads ∩ machineReads := by
  decide

/-! # The naive development -/

namespace Naive

/-- From `system` to `software`: the engines move to the environment (the
valve controls them), and the command and the latch move from inside the
machine to the boundary. -/
theorem inward : system.Subproblem software := by
  intro p
  cases p <;> decide

/-- The two levels together: the lander and the valve (W), the contract of
`step` (S), the requirements of the mission (R). -/
abbrev endToEnd : Problem stmts := Problem.cut "naive" system software inward

/-- The specification of the end-to-end problem: the contract of `step`. -/
abbrev endToEnd.solution : Solution endToEnd := software.solution.cut "naive" inward

/-- `W, S ⊢ R`, from `system` to `endToEnd`. Each claim has a proof in
Lean. -/
def development : Development (Trace Sig) J JR system endToEnd endToEnd.solution :=
  .expand _ system software rfl inward
    (.claim system system.solution naive_system_nonVacuous naive_system_consistent
      ⟨naive_system_realizable⟩
      (ByProof.ofAdequate naive_system_adequate))
    (.claim software software.solution naive_software_nonVacuous naive_software_consistent
      ⟨naive_software_realizable⟩
      (ByProof.ofAdequate naive_software_adequate))

theorem refines : endToEnd.Refines system :=
  development.refines

/-- What a person must accept about the environment: the lander and the
valve. `W` has no statement about the tool. -/
theorem endToEnd_W : endToEnd.W = W ∪ {↑Engine.valve} := by
  decide

/-- The development trusts nothing for adequacy. -/
theorem trusted : development.trusted Trust = ∅ := by
  simp [development, Development.trusted, Justifies.trusted]

/-- The development trusts nothing for realizability. -/
theorem trustedRealizable : development.trustedRealizable = ∅ := by
  simp [development, Development.trustedRealizable, Justifies.trusted]

/-- So `endToEnd` is adequate, with no condition: the domain knowledge and
the contract give the requirements of the mission. -/
theorem adequate : endToEnd.solution.Adequate (B := Trace Sig) :=
  development.no_trust_is_adequacy Trust trusted

/-- And each level is realizable at each interpretation of the informal
statements. -/
theorem realizable (i : Interpretation Sig (Trace Sig)) :
    system.solution.RealizableAt i ∧ software.solution.RealizableAt i := by
  have h := development.no_trust_is_realizability trustedRealizable i
  exact ⟨h ⟨system, system.solution⟩ (by simp [development, Development.leafClaims]),
    h ⟨software, software.solution⟩ (by simp [development, Development.leafClaims])⟩

/-- The platform `M`: what VeriFast assumed about what the program runs
on. -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `latch.c` on the platform implements the contract. Lean
decides that the tool assumed only statements of the platform, and that it
proved each statement of the contract. -/
def implementation : Implementation stmts Cert where
  program := "Examples/Lander/vf/latch.c"
  specification := endToEnd.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The calm satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ t ∈ development.trusted Trust, Models.satisfies m t) ∧
      (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
        Holds m stmts (endToEnd.W ∪ (Implementation.platforms [implementation] ∪
          (endToEnd.solution.S \ Implementation.specifications [implementation]))) := by
  refine ⟨⟨noInformal, calm⟩, ?_, ?_, ?_⟩
  · rw [trusted]
    simp
  · intro I hI
    rw [List.mem_singleton.mp hI]
    intro _ _
    have proved : Certificate.proved vf = 
        {↑Contract.latch_first, ↑Contract.latch_step, ↑Contract.latch_cmd} := by
      decide
    change Holds _ stmts (Certificate.proved vf)
    rw [proved]
    exact (latchContract_iff _).mpr latchContract_calm
  · have hM : Holds (⟨noInformal, calm⟩ : M) stmts platform := by
      unfold_ltl [platform, holds_insert, holds_singleton, KeyIn.lift_left, KeyIn.lift_right,
        KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, Tool.stmt]
      simp [noInformal]
    have part : endToEnd.W ∪ (Implementation.platforms [implementation] ∪
        (endToEnd.solution.S \ Implementation.specifications [implementation])) ⊆
          W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(naiveW_iff _).mpr naive_calm,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_calm, hM⟩⟩)

/-- **The naive development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment (Trace Sig) Trust J JR Cert system endToEnd
    endToEnd.solution where
  development := development
  implementations := [implementation]
  consistent := consistent

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = platform := by
  decide

/-- Each statement of the contract has an implementation: no statement of
`S` stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = ∅ := by
  decide

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander and the valve gives the requirements of the mission. No statement
about the code is a hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (W ∪ {↑Engine.valve})) :
    Holds m stmts system.R :=
  completed.sound m
    (by change ∀ t ∈ development.trusted Trust, _; rw [trusted]; simp)
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    (completed_platform ▸ hM)
    (by rw [completed_unimplemented, Finset.union_empty, endToEnd_W]; exact hW)

/-- info: 'Lander.Naive.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Naive

/-! # The review

A reviewer who knows the legs reads `W` of `Naive.endToEnd`, in the report,
in English:

> The touchdown sensor reports contact only when the lander is on the
> surface.

The tests of the legs falsify it (`deploy_test_refutes_naive`). The
reviewer replaces it by two statements that the tests permit
(`deploy_test_fits_reviewed`). With the new `W`, the design that flew is not
adequate (`latch_reviewed_not_adequate`): `loss` is a behavior that satisfies
`W` and `S`, and in it the engines stop above the surface. -/

/-! # The reviewed development -/

namespace Reviewed

theorem inward : system.Subproblem software := by
  intro p
  cases p <;> decide

/-- The two levels together: the lander and the valve (W), the contract of
`step` (S), the requirements of the mission (R). -/
abbrev endToEnd : Problem stmts := Problem.cut "reviewed" system software inward

/-- The specification of the end-to-end problem: the contract of `step`. -/
abbrev endToEnd.solution : Solution endToEnd := software.solution.cut "reviewed" inward

/-- `W, S ⊢ R`, from `system` to `endToEnd`. Each claim has a proof in
Lean. -/
def development : Development (Trace Sig) J JR system endToEnd endToEnd.solution :=
  .expand _ system software rfl inward
    (.claim system system.solution reviewed_system_nonVacuous reviewed_system_consistent
      ⟨reviewed_system_realizable⟩
      (ByProof.ofAdequate reviewed_system_adequate))
    (.claim software software.solution reviewed_software_nonVacuous reviewed_software_consistent
      ⟨reviewed_software_realizable⟩
      (ByProof.ofAdequate reviewed_software_adequate))

theorem refines : endToEnd.Refines system :=
  development.refines

/-- What a person must accept about the environment: the lander and the
valve. `W` has no statement about the tool. -/
theorem endToEnd_W : endToEnd.W = W ∪ {↑Engine.valve} := by
  decide

/-- The development trusts nothing for adequacy. -/
theorem trusted : development.trusted Trust = ∅ := by
  simp [development, Development.trusted, Justifies.trusted]

/-- The development trusts nothing for realizability. -/
theorem trustedRealizable : development.trustedRealizable = ∅ := by
  simp [development, Development.trustedRealizable, Justifies.trusted]

/-- So `endToEnd` is adequate, with no condition: the domain knowledge and
the contract give the requirements of the mission. -/
theorem adequate : endToEnd.solution.Adequate (B := Trace Sig) :=
  development.no_trust_is_adequacy Trust trusted

/-- And each level is realizable at each interpretation of the informal
statements. -/
theorem realizable (i : Interpretation Sig (Trace Sig)) :
    system.solution.RealizableAt i ∧ software.solution.RealizableAt i := by
  have h := development.no_trust_is_realizability trustedRealizable i
  exact ⟨h ⟨system, system.solution⟩ (by simp [development, Development.leafClaims]),
    h ⟨software, software.solution⟩ (by simp [development, Development.leafClaims])⟩

/-- The platform `M`: what VeriFast assumed about what the program runs
on. `filter.c` has no latch, so the
platform has no statement about its initial value. -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `filter.c` on the platform implements the contract. Lean
decides that the tool assumed only statements of the platform, and that it
proved each statement of the contract. -/
def implementation : Implementation stmts Cert where
  program := "Examples/Lander/vf/filter.c"
  specification := endToEnd.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The descent satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ t ∈ development.trusted Trust, Models.satisfies m t) ∧
      (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
        Holds m stmts (endToEnd.W ∪ (Implementation.platforms [implementation] ∪
          (endToEnd.solution.S \ Implementation.specifications [implementation]))) := by
  refine ⟨⟨noInformal, descent⟩, ?_, ?_, ?_⟩
  · rw [trusted]
    simp
  · intro I hI
    rw [List.mem_singleton.mp hI]
    intro _ _
    have proved : Certificate.proved vf = {↑Contract.filter_cmd} := by
      decide
    change Holds _ stmts (Certificate.proved vf)
    rw [proved]
    exact (filterContract_iff _).mpr filterContract_descent
  · have hM : Holds (⟨noInformal, descent⟩ : M) stmts platform := by
      unfold_ltl [platform, holds_insert, holds_singleton, KeyIn.lift_left, KeyIn.lift_right,
        KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, Tool.stmt]
      simp [noInformal]
    have part : endToEnd.W ∪ (Implementation.platforms [implementation] ∪
        (endToEnd.solution.S \ Implementation.specifications [implementation])) ⊆
          W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(reviewedW_iff _).mpr reviewed_descent,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_descent, hM⟩⟩)

/-- **The reviewed development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment (Trace Sig) Trust J JR Cert system endToEnd
    endToEnd.solution where
  development := development
  implementations := [implementation]
  consistent := consistent

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = platform := by
  decide

/-- Each statement of the contract has an implementation: no statement of
`S` stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = ∅ := by
  decide

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander and the valve gives the requirements of the mission. No statement
about the code is a hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (W ∪ {↑Engine.valve})) :
    Holds m stmts system.R :=
  completed.sound m
    (by change ∀ t ∈ development.trusted Trust, _; rw [trusted]; simp)
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    (completed_platform ▸ hM)
    (by rw [completed_unimplemented, Finset.union_empty, endToEnd_W]; exact hW)

/-- info: 'Lander.Reviewed.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Reviewed

/-! # What the review changed

The two developments have the same requirements. They differ in what a
person must accept. -/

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

end Lander
