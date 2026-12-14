import DarkCorners.Evidence
import Examples.Lander

/-!
# lander: the machine proof outside the development (prototype)

`Examples/Lander.lean` has three levels: `system`, `software` and `code`.
The level `code` is a problem only in form. Its specification is one informal
statement ("the software runs `latch.c`") that no proof uses, its
realizability is a text, and its `W` has the assumptions of the tool.

This file has the same two developments in a different form:

- A `Development` from `system` to `contracted`, with three levels:
  `system`, `software` and `contract`. The specification of the last level
  is the contract of `step`: the postcondition in the C file, as formulas.
  Each claim has a proof in Lean. The development trusts nothing, for
  adequacy and for realizability.
- An `Implementation` of the contract: the C file, the platform that
  VeriFast assumed, and the certificate. The certificate names the contract
  as what the tool proved, so a person can compare its reading with the
  annotation of `step`, line by line.

An `ImplementedDevelopment` connects the two.

What a person must accept is in three separate places:

| What | Where | About |
|---|---|---|
| domain knowledge | `contracted.W` | the lander, its legs, its radar, the valve |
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

/-- The two upper levels: from `system` to `design`. -/
def designDevelopment : Development (Trace Sig) J JR system design :=
  .expand _ system software rfl inward
    (.claim system naive_system_nonVacuous naive_system_consistent
      (.inl ⟨naive_system_realizable⟩)
      (.inl (ByProof.ofAdequate naive_system_adequate)))
    (.claim software naive_software_nonVacuous naive_software_consistent
      (.inl ⟨naive_software_realizable⟩)
      (.inl (ByProof.ofAdequate naive_software_adequate)))

/-- From `design` to `contract`: the latch becomes visible, because the
platform can read a global variable. -/
theorem toContract : design.Subproblem contract := by
  intro p
  cases p <;> decide

/-- The three levels together: the lander and the valve (W), the contract of
`step` (S), the requirements of the mission (R). -/
abbrev contracted : Problem stmts :=
  Problem.cut "naive_contracted" design contract toContract

/-- `W, S ⊢ R`: from `system` to `contracted`. The last level says that the
contract of `step` gives the specification of `software`. -/
def development : Development (Trace Sig) J JR system contracted :=
  .expand _ design contract rfl toContract designDevelopment
    (.claim contract naive_contract_nonVacuous naive_contract_consistent
      (.inl ⟨naive_contract_realizable⟩)
      (.inl (ByProof.ofAdequate naive_contract_adequate)))

/-- The development trusts nothing for adequacy. -/
theorem trusted : development.trusted Trust = ∅ := by
  simp [development, designDevelopment, Development.trusted, Justifies.trusted]

/-- The development trusts nothing for realizability. -/
theorem trustedRealizable : development.trustedRealizable = ∅ := by
  simp [development, designDevelopment, Development.trustedRealizable, Justifies.trusted]

/-- So `contracted` is adequate, with no condition: the domain knowledge and
the contract give the requirements of the mission. -/
theorem adequate : contracted.Adequate (B := Trace Sig) :=
  development.no_trust_is_adequacy Trust contracted trusted

/-- And each level is realizable at each interpretation of the informal
statements. -/
theorem realizable (i : Interpretation Sig (Trace Sig)) :
    system.RealizableAt i ∧ software.RealizableAt i ∧ contract.RealizableAt i := by
  have h := development.no_trust_is_realizability trustedRealizable i
  exact ⟨h system (by simp [development, designDevelopment, Development.leaves]),
    h software (by simp [development, designDevelopment, Development.leaves]),
    h contract (by simp [development, designDevelopment, Development.leaves])⟩

/-- `W` of `contracted` is about the lander and the valve only. It has no
statement about the tool, and the contract level adds nothing. -/
theorem contracted_W : contracted.W = W ∪ {↑Engine.valve} := by
  decide

/-- The platform `M`: what VeriFast assumed about what the program runs
on.  -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `latch.c` on the platform implements the contract. -/
def implementation : Implementation stmts Cert contracted.S where
  program := "Examples/Lander/vf/latch.c"
  platform := platform
  certificate := vfContract
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The calm satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ t ∈ development.trusted Trust, Models.satisfies m t) ∧
      Models.satisfies m implementation.result ∧
        Holds m stmts (contracted.W ∪ implementation.platform) := by
  refine ⟨⟨noInformal, calm⟩, ?_, ?_, ?_⟩
  · rw [trusted]
    simp
  · intro _ _
    have proved : Certificate.proved vfContract =
        {↑Contract.latch_first, ↑Contract.latch_step, ↑Contract.latch_cmd} := by
      decide
    change Holds _ stmts (Certificate.proved vfContract)
    rw [proved]
    exact (latchContract_iff _).mpr latchContract_calm
  · have hM : Holds (⟨noInformal, calm⟩ : M) stmts platform := by
      unfold_ltl [platform, holds_insert, holds_singleton, KeyIn.lift_left, KeyIn.lift_right,
        KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, Tool.stmt]
      simp [noInformal]
    have part : contracted.W ∪ implementation.platform ⊆ W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(naiveW_iff _).mpr naive_calm,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_calm, hM⟩⟩)

/-- **The naive development, with its implementation.** -/
def implemented : ImplementedDevelopment (Trace Sig) Trust J JR Cert system contracted where
  development := development
  implementation := implementation
  consistent := consistent

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander and the valve gives the requirements of the mission. No statement
about the code is a hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vfContract⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (W ∪ {↑Engine.valve})) :
    Holds m stmts system.R :=
  implemented.sound m
    (by change ∀ t ∈ development.trusted Trust, _; rw [trusted]; simp)
    tool hM (contracted_W ▸ hW)

/-- info: 'Lander.Implemented.Naive.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Naive

namespace Reviewed

open Lander.Reviewed

/-- The two upper levels as one problem: from `system` to `software`. -/
abbrev design : Problem stmts := Problem.cut "reviewed_design" system software inward

/-- The two upper levels: from `system` to `design`. -/
def designDevelopment : Development (Trace Sig) J JR system design :=
  .expand _ system software rfl inward
    (.claim system reviewed_system_nonVacuous reviewed_system_consistent
      (.inl ⟨reviewed_system_realizable⟩)
      (.inl (ByProof.ofAdequate reviewed_system_adequate)))
    (.claim software reviewed_software_nonVacuous reviewed_software_consistent
      (.inl ⟨reviewed_software_realizable⟩)
      (.inl (ByProof.ofAdequate reviewed_software_adequate)))

/-- From `design` to `contract`: the latch becomes visible, because the
platform can read a global variable. -/
theorem toContract : design.Subproblem contract := by
  intro p
  cases p <;> decide

/-- The three levels together: the lander and the valve (W), the contract of
`step` (S), the requirements of the mission (R). -/
abbrev contracted : Problem stmts :=
  Problem.cut "reviewed_contracted" design contract toContract

/-- `W, S ⊢ R`: from `system` to `contracted`. The last level says that the
contract of `step` gives the specification of `software`. -/
def development : Development (Trace Sig) J JR system contracted :=
  .expand _ design contract rfl toContract designDevelopment
    (.claim contract reviewed_contract_nonVacuous reviewed_contract_consistent
      (.inl ⟨reviewed_contract_realizable⟩)
      (.inl (ByProof.ofAdequate reviewed_contract_adequate)))

/-- The development trusts nothing for adequacy. -/
theorem trusted : development.trusted Trust = ∅ := by
  simp [development, designDevelopment, Development.trusted, Justifies.trusted]

/-- The development trusts nothing for realizability. -/
theorem trustedRealizable : development.trustedRealizable = ∅ := by
  simp [development, designDevelopment, Development.trustedRealizable, Justifies.trusted]

/-- So `contracted` is adequate, with no condition: the domain knowledge and
the contract give the requirements of the mission. -/
theorem adequate : contracted.Adequate (B := Trace Sig) :=
  development.no_trust_is_adequacy Trust contracted trusted

/-- And each level is realizable at each interpretation of the informal
statements. -/
theorem realizable (i : Interpretation Sig (Trace Sig)) :
    system.RealizableAt i ∧ software.RealizableAt i ∧ contract.RealizableAt i := by
  have h := development.no_trust_is_realizability trustedRealizable i
  exact ⟨h system (by simp [development, designDevelopment, Development.leaves]),
    h software (by simp [development, designDevelopment, Development.leaves]),
    h contract (by simp [development, designDevelopment, Development.leaves])⟩

/-- `W` of `contracted` is about the lander and the valve only. It has no
statement about the tool, and the contract level adds nothing. -/
theorem contracted_W : contracted.W = W ∪ {↑Engine.valve} := by
  decide

/-- The platform `M`: what VeriFast assumed about what the program runs
on.  -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `filter.c` on the platform implements the contract. -/
def implementation : Implementation stmts Cert contracted.S where
  program := "Examples/Lander/vf/filter.c"
  platform := platform
  certificate := vfContract
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The descent satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ t ∈ development.trusted Trust, Models.satisfies m t) ∧
      Models.satisfies m implementation.result ∧
        Holds m stmts (contracted.W ∪ implementation.platform) := by
  refine ⟨⟨noInformal, descent⟩, ?_, ?_, ?_⟩
  · rw [trusted]
    simp
  · intro _ _
    have proved : Certificate.proved vfContract = {↑Contract.filter_cmd} := by
      decide
    change Holds _ stmts (Certificate.proved vfContract)
    rw [proved]
    exact (filterContract_iff _).mpr filterContract_descent
  · have hM : Holds (⟨noInformal, descent⟩ : M) stmts platform := by
      unfold_ltl [platform, holds_insert, holds_singleton, KeyIn.lift_left, KeyIn.lift_right,
        KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, Tool.stmt]
      simp [noInformal]
    have part : contracted.W ∪ implementation.platform ⊆ W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(reviewedW_iff _).mpr reviewed_descent,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_descent, hM⟩⟩)

/-- **The reviewed development, with its implementation.** -/
def implemented : ImplementedDevelopment (Trace Sig) Trust J JR Cert system contracted where
  development := development
  implementation := implementation
  consistent := consistent

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander and the valve gives the requirements of the mission. No statement
about the code is a hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vfContract⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (W ∪ {↑Engine.valve})) :
    Holds m stmts system.R :=
  implemented.sound m
    (by change ∀ t ∈ development.trusted Trust, _; rw [trusted]; simp)
    tool hM (contracted_W ▸ hW)

/-- info: 'Lander.Implemented.Reviewed.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Reviewed

end Implemented

end Lander
