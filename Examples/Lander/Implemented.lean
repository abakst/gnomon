import DarkCorners.Evidence
import Examples.Lander

/-!
# lander: the machine proof outside the development (prototype)

`Examples/Lander.lean` has three levels: `system`, `software` and `code`.
The level `code` is a problem only in form. Its specification is one informal
statement ("the software runs `latch.c`") that no proof uses, its
realizability is a text, and its `W` has the assumptions of the tool.

This file has the same two developments in a different form:

- A `Development` from `system` to `design`, with two levels. Each claim
  has a proof in Lean. It trusts nothing, for adequacy and for
  realizability.
- An `Implementation` of the specification of `design`: the C file, the
  platform that VeriFast assumed, and the certificate.

An `ImplementedDevelopment` connects the two.

What a person must accept is in three separate places:

| What | Where | About |
|---|---|---|
| domain knowledge | `design.W` | the lander, its legs, its radar, the valve |
| platform | `implementation.platform` | what the program runs on |
| result of the tool | `implementation.result` | VeriFast |

The problems `Naive.code` and `Reviewed.code`, and the statements
`Code.latch_c` and `Code.filter_c`, are not used here.
-/

open DarkCorners

namespace Lander

namespace Implemented

namespace Naive

open Lander.Naive

/-- The two upper levels as one problem: from `system` to `software`. -/
abbrev design : Problem stmts := Problem.cut "naive_design" system software inward

/-- `W, S ⊢ R`: from `system` to `design`. The two levels have proofs in
Lean. The specification of `design` is that of `software`: formal statements
about the commands. -/
def designDevelopment : Development (Trace Sig) J JR system design :=
  .expand _ system software rfl inward
    (.claim system naive_system_nonVacuous naive_system_consistent
      (.inl ⟨naive_system_realizable⟩)
      (.inl (ByProof.ofAdequate naive_system_adequate)))
    (.claim software naive_software_nonVacuous naive_software_consistent
      (.inl ⟨naive_software_realizable⟩)
      (.inl (ByProof.ofAdequate naive_software_adequate)))

/-- The development trusts nothing for adequacy. -/
theorem design_trusted : designDevelopment.trusted Trust = ∅ := by
  simp [designDevelopment, Development.trusted, Justifies.trusted]

/-- The development trusts nothing for realizability. -/
theorem design_trustedRealizable : designDevelopment.trustedRealizable = ∅ := by
  simp [designDevelopment, Development.trustedRealizable, Justifies.trusted]

/-- So `design` is adequate, with no condition. -/
theorem design_adequate : design.Adequate (B := Trace Sig) :=
  designDevelopment.no_trust_is_adequacy Trust design design_trusted

/-- And each level is realizable at each interpretation of the informal
statements. -/
theorem design_realizable (i : Interpretation Sig (Trace Sig)) :
    system.RealizableAt i ∧ software.RealizableAt i := by
  have h := designDevelopment.no_trust_is_realizability design_trustedRealizable i
  exact ⟨h system (by simp [designDevelopment, Development.leaves]),
    h software (by simp [designDevelopment, Development.leaves])⟩

/-- `W` of `design` is about the lander and the valve only. It has no
statement about the tool. -/
theorem design_W : design.W = W ∪ {↑Engine.valve} := by
  decide

/-- The platform `M`: what VeriFast assumed about what the program runs
on.  -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `latch.c` on the platform implements the specification of
`design`. -/
def implementation : Implementation stmts Cert design.S where
  program := "Examples/Lander/vf/latch.c"
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The calm satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ t ∈ designDevelopment.trusted Trust, Models.satisfies m t) ∧
      Models.satisfies m implementation.result ∧
        Holds m stmts (design.W ∪ implementation.platform) := by
  refine ⟨⟨noInformal, calm⟩, ?_, ?_, ?_⟩
  · rw [design_trusted]
    simp
  · intro _ _
    have proved : Certificate.proved vf = {↑LatchCmd.cmd_after_reading, ↑LatchCmd.cmd_only_low,
        ↑LatchCmd.cmd_waits_for_reading} := by
      decide
    change Holds _ stmts (Certificate.proved vf)
    rw [proved]
    exact (latchCmd_iff _).mpr (latching_calm _ (.inr rfl))
  · have hM : Holds (⟨noInformal, calm⟩ : M) stmts platform := by
      unfold_ltl [platform, holds_insert, holds_singleton, KeyIn.lift_left, KeyIn.lift_right,
        KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, Tool.stmt]
      simp [noInformal]
    have part : design.W ∪ implementation.platform ⊆ W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(naiveW_iff _).mpr naive_calm,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_calm, hM⟩⟩)

/-- **The naive development, with its implementation.** -/
def implemented : ImplementedDevelopment (Trace Sig) Trust J JR Cert system design where
  development := designDevelopment
  implementation := implementation
  consistent := consistent

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander and the valve gives the requirements of the mission. No statement
about the code is a hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (W ∪ {↑Engine.valve})) :
    Holds m stmts system.R :=
  implemented.sound m
    (by change ∀ t ∈ designDevelopment.trusted Trust, _; rw [design_trusted]; simp)
    tool hM (design_W ▸ hW)

/-- info: 'Lander.Implemented.Naive.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Naive

namespace Reviewed

open Lander.Reviewed

/-- The two upper levels as one problem: from `system` to `software`. -/
abbrev design : Problem stmts := Problem.cut "reviewed_design" system software inward

/-- `W, S ⊢ R`: from `system` to `design`. The two levels have proofs in
Lean. The specification of `design` is that of `software`: formal statements
about the commands. -/
def designDevelopment : Development (Trace Sig) J JR system design :=
  .expand _ system software rfl inward
    (.claim system reviewed_system_nonVacuous reviewed_system_consistent
      (.inl ⟨reviewed_system_realizable⟩)
      (.inl (ByProof.ofAdequate reviewed_system_adequate)))
    (.claim software reviewed_software_nonVacuous reviewed_software_consistent
      (.inl ⟨reviewed_software_realizable⟩)
      (.inl (ByProof.ofAdequate reviewed_software_adequate)))

/-- The development trusts nothing for adequacy. -/
theorem design_trusted : designDevelopment.trusted Trust = ∅ := by
  simp [designDevelopment, Development.trusted, Justifies.trusted]

/-- The development trusts nothing for realizability. -/
theorem design_trustedRealizable : designDevelopment.trustedRealizable = ∅ := by
  simp [designDevelopment, Development.trustedRealizable, Justifies.trusted]

/-- So `design` is adequate, with no condition. -/
theorem design_adequate : design.Adequate (B := Trace Sig) :=
  designDevelopment.no_trust_is_adequacy Trust design design_trusted

/-- And each level is realizable at each interpretation of the informal
statements. -/
theorem design_realizable (i : Interpretation Sig (Trace Sig)) :
    system.RealizableAt i ∧ software.RealizableAt i := by
  have h := designDevelopment.no_trust_is_realizability design_trustedRealizable i
  exact ⟨h system (by simp [designDevelopment, Development.leaves]),
    h software (by simp [designDevelopment, Development.leaves])⟩

/-- `W` of `design` is about the lander and the valve only. It has no
statement about the tool. -/
theorem design_W : design.W = W ∪ {↑Engine.valve} := by
  decide

/-- The platform `M`: what VeriFast assumed about what the program runs
on.  -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `filter.c` on the platform implements the specification of
`design`. -/
def implementation : Implementation stmts Cert design.S where
  program := "Examples/Lander/vf/filter.c"
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The descent satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ t ∈ designDevelopment.trusted Trust, Models.satisfies m t) ∧
      Models.satisfies m implementation.result ∧
        Holds m stmts (design.W ∪ implementation.platform) := by
  refine ⟨⟨noInformal, descent⟩, ?_, ?_, ?_⟩
  · rw [design_trusted]
    simp
  · intro _ _
    have proved : Certificate.proved vf = {↑FilterCmd.cmd_on_reading, ↑FilterCmd.cmd_only_on_reading} := by
      decide
    change Holds _ stmts (Certificate.proved vf)
    rw [proved]
    exact (filterCmd_iff _).mpr (filtering_descent _ (.inr rfl))
  · have hM : Holds (⟨noInformal, descent⟩ : M) stmts platform := by
      unfold_ltl [platform, holds_insert, holds_singleton, KeyIn.lift_left, KeyIn.lift_right,
        KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, Tool.stmt]
      simp [noInformal]
    have part : design.W ∪ implementation.platform ⊆ W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(reviewedW_iff _).mpr reviewed_descent,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_descent, hM⟩⟩)

/-- **The reviewed development, with its implementation.** -/
def implemented : ImplementedDevelopment (Trace Sig) Trust J JR Cert system design where
  development := designDevelopment
  implementation := implementation
  consistent := consistent

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander and the valve gives the requirements of the mission. No statement
about the code is a hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (W ∪ {↑Engine.valve})) :
    Holds m stmts system.R :=
  implemented.sound m
    (by change ∀ t ∈ designDevelopment.trusted Trust, _; rw [design_trusted]; simp)
    tool hM (design_W ▸ hW)

/-- info: 'Lander.Implemented.Reviewed.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Reviewed

end Implemented

end Lander
