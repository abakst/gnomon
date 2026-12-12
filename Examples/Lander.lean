import DarkCorners.Problems.Soundness
import Examples.Lander.Model
import Examples.Lander.Proofs

/-!
# lander

The touchdown monitor of a Mars lander. Read in this order:

1. `Model.lean`: the phenomena, the statements, the problems, and the
   certificates.
2. This file: the two developments, what each one trusts, and what the
   review changed.

`Proofs.lean` has the proofs only. The C files and the annotations for
VeriFast are in `Examples/Lander/vf`.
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
valve controls them), and the command moves from inside the machine to the
boundary. -/
theorem inward : system.Subproblem software := by
  intro p
  cases p <;> decide

theorem toCode : software.Subproblem code := by
  intro p
  cases p <;> decide

/-- The two lower levels together: the code gives the specification of
`system`. -/
abbrev implementation : Problem stmts :=
  Problem.cut "naive_implementation" software code toCode

/-- From `system` to `implementation`: the two steps, one after the other. -/
theorem toImplementation : system.Subproblem implementation :=
  inward.trans toCode

abbrev endToEnd : Problem stmts :=
  Problem.cut "naive" system implementation toImplementation

/-- The levels from the highest to the lowest: each cut has one level, and
then the development of the levels below it. -/
def development : Development (Trace Sig) J JR system endToEnd :=
  .expand _ system implementation rfl toImplementation
    (.claim system naive_system_nonVacuous naive_system_consistent
      (.inl ⟨naive_system_realizable⟩)
      (.inl (ByProof.ofAdequate naive_system_adequate)))
    (.expand _ software code rfl toCode
      (.claim software naive_software_nonVacuous naive_software_consistent
        (.inl ⟨naive_software_realizable⟩)
        (.inl (ByProof.ofAdequate naive_software_adequate)))
      (.claim code naive_code_nonVacuous naive_code_consistent
        (.inr "The specification of this level is the code itself. Code that exists is realizable.")
        (.inr ⟨vf, rfl, naive_code_assumed, naive_code_proved⟩)))

theorem refines : endToEnd.Refines system :=
  development.refines

/-- What a person must accept for the naive development. -/
theorem endToEnd_W : endToEnd.W =
    {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
      ↑Landing.low_stays, ↑Landing.reads_only_on_contact, ↑Engine.valve,
      ↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics} := by
  decide

theorem trusted : development.trusted Trust = {⟨vf⟩} := by
  simp [development, Development.trusted, Justifies.trusted, ByCertificate.trusted]

/-- **Everything checks.** If the result of VeriFast is true, each behavior
that satisfies `W` and the code satisfies the requirements of the mission. -/
theorem final (m : M) (result : Models.satisfies m (⟨vf⟩ : Trust)) :
    Models.satisfies m endToEnd :=
  development.sound Trust m (by
    intro t ht
    rw [trusted] at ht
    rw [Finset.mem_singleton.mp ht]
    exact result)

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

theorem toCode : software.Subproblem code := by
  intro p
  cases p <;> decide

/-- The two lower levels together: the code gives the specification of
`system`. -/
abbrev implementation : Problem stmts :=
  Problem.cut "reviewed_implementation" software code toCode

/-- From `system` to `implementation`: the two steps, one after the other. -/
theorem toImplementation : system.Subproblem implementation :=
  inward.trans toCode

abbrev endToEnd : Problem stmts :=
  Problem.cut "reviewed" system implementation toImplementation

/-- The levels from the highest to the lowest: each cut has one level, and
then the development of the levels below it. -/
def development : Development (Trace Sig) J JR system endToEnd :=
  .expand "reviewed" system implementation rfl toImplementation
    (.claim system reviewed_system_nonVacuous reviewed_system_consistent
      (.inl ⟨reviewed_system_realizable⟩)
      (.inl (ByProof.ofAdequate reviewed_system_adequate)))
    (.expand _ software code rfl toCode
      (.claim software reviewed_software_nonVacuous reviewed_software_consistent
        (.inl ⟨reviewed_software_realizable⟩)
        (.inl (ByProof.ofAdequate reviewed_software_adequate)))
      (.claim code reviewed_code_nonVacuous reviewed_code_consistent
        (.inr "The specification of this level is the code itself. Code that exists is realizable.")
        (.inr ⟨vf, rfl, reviewed_code_assumed, reviewed_code_proved⟩)))

theorem refines : endToEnd.Refines system :=
  development.refines

/-- What a person must accept for the reviewed development. -/
theorem endToEnd_W : endToEnd.W =
    {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
      ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high, ↑Engine.valve,
      ↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics} := by
  decide

theorem trusted : development.trusted Trust = {⟨vf⟩} := by
  simp [development, Development.trusted, Justifies.trusted, ByCertificate.trusted]

theorem final (m : M) (result : Models.satisfies m (⟨vf⟩ : Trust)) :
    Models.satisfies m endToEnd :=
  development.sound Trust m (by
    intro t ht
    rw [trusted] at ht
    rw [Finset.mem_singleton.mp ht]
    exact result)

/-- info: 'Lander.Reviewed.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

theorem trustedRealizable : development.trustedRealizable = {⟨code⟩} := by
  simp [development, Development.trustedRealizable, Justifies.trusted]

end Reviewed

/-! # What the review changed

The two developments have the same requirements. They differ in what a
person must accept. -/

/-- The review took out two assumptions: the false statement about the
sensor, and the initial value of the latch, because the new code has no
latch. -/
theorem review_removed : Naive.endToEnd.W \ Reviewed.endToEnd.W =
    {↑Landing.reads_only_on_contact, ↑Tool.latch_init} := by
  decide

/-- The review added the two statements about the legs that the tests
permit. -/
theorem review_added : Reviewed.endToEnd.W \ Naive.endToEnd.W =
    {↑Landing.spurious_at_deploy, ↑Landing.deploys_high} := by
  decide

/-- The two developments trust a different result of VeriFast each. -/
theorem trusted_differ : Naive.development.trusted Trust ≠ Reviewed.development.trusted Trust := by
  rw [Naive.trusted, Reviewed.trusted]
  decide

end Lander
