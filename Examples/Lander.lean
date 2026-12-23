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

- `development`: `W, S ⊢ R`, for the problem `endToEnd`. Its machine is the
  descent control: the flight software with the engines. Its specification
  is the design for the engines. The rule `narrow` moves the engines to the
  environment: the lower problem is `software`, with the valve as domain
  knowledge and the design as its requirement. The specification of
  `software` is the contract of the function `step`. Each claim has a proof
  in Lean. The development trusts nothing.
- `implementation`: `M, P ⊢ S`. The C file on the platform implements the
  contract. The evidence is the certificate of VeriFast.

`completed` is the one object that has the two. The theorems after it are
consequences of the development, and `final` is the end-to-end claim. All
that a person must accept is reachable from `completed`:

| What | Where | About |
|---|---|---|
| domain knowledge | `endToEnd.W` | the lander, its legs, its radar |
| inside the machine | `completed.introduced` | the valve of the engines |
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
      softwareClass p ∈ envReads ∩ machineReads := by
  decide

/-- The design for the engines is a specification of the descent control, and
not of the software: it reads `cutoff`, and the software does not see the
engines. The contract of `step` is a specification of the software, and not
of the descent control: it reads the command, and the command is inside the
descent control. So each machine has its specification, and the rule `narrow`
connects the two. -/
theorem each_machine_has_its_specification :
    Naive.design.ScopeOK Naive.endToEnd ∧ ¬ Naive.design.ScopeOK Naive.software ∧
      Naive.software.solution.ScopeOK Naive.software ∧
        ¬ Naive.software.solution.ScopeOK Naive.endToEnd := by
  decide

/-- A statement about the latch of `latch.c` is not a specification either:
it reads `indicated`, and the environment does not see the state of the
machine. The contract says what the software commands, not how it keeps the
report of the sensor. -/
theorem latch_state_is_not_a_spec :
    ¬ ∀ p ∈ (Scope.scope latchState : PhenSet Sig),
      softwareClass p ∈ envReads ∩ machineReads := by
  decide

/-- It is also not domain knowledge and not a requirement: `W` and `R` are
about what the environment can read. -/
theorem latch_state_is_not_about_the_world :
    ¬ ∀ p ∈ (Scope.scope latchState : PhenSet Sig), softwareClass p ∈ envReads := by
  decide

/-- The reverse holds for the platform. A platform statement can read the
latch, because it is about the machine side: `Tool.latch_init` does. It
cannot read what the environment hides: a statement about the surface is
domain knowledge, not a platform statement. `CompletedDevelopment` has this
check (`platformScope`). -/
theorem platform_reads_the_machine_side :
    (∀ p ∈ (Scope.scope (stmts ↑Tool.latch_init) : PhenSet Sig),
        softwareClass p ∈ machineReads) ∧
      ¬ ∀ p ∈ (Scope.scope (stmts ↑Landing.contact_reads) : PhenSet Sig),
        softwareClass p ∈ machineReads := by
  decide

/-! # The naive development -/

namespace Naive

/-- The development of `endToEnd`: the rule `narrow` with the design, and one
open problem, `software`. The development has no solution and no evidence. -/
def development : Development Trace endToEnd :=
  .narrow endToEnd design (.leaf software naive_software_nonVacuous)

/-- The solution of the open problem: the contract of `step`. -/
def solutions : development.Solutions := fun _ => software.solution

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.narrow
    (ByProof.ofAdequate naive_design_adequate)
    ⟨fun i b _ => valve_specFeasible endToEnd _ (by decide) i b⟩
    ⟨naive_design_envFeasible⟩
    (Development.Evidence.leaf
      (ByProof.ofAdequate naive_software_adequate)
      ⟨naive_software_realizable⟩)

/-- The platform `M`: what VeriFast assumed about what the program runs
on. -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `latch.c` on the platform implements the contract. Lean
decides that the tool assumed only statements of the platform, and that it
proved each statement of the contract. -/
def implementation : Implementation ctx Cert where
  program := "Examples/Lander/vf/latch.c"
  specification := software.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The calm satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
      Holds m stmts ((endToEnd.W ∪ development.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((development.specification solutions).head \
            Implementation.specifications [implementation]))) := by
  refine ⟨⟨noInformal, calm⟩, ?_, ?_⟩
  · intro I hI
    rw [List.mem_singleton.mp hI]
    intro _ _
    have proved : Certificate.proved vf =
        {↑Contract.latch_after_reading, ↑Contract.latch_only_low,
          ↑Contract.latch_waits_for_reading} := by
      decide
    change Holds _ stmts (Certificate.proved vf)
    rw [proved]
    exact (latchContract_iff _).mpr latchContract_calm
  · have hM : Holds (⟨noInformal, calm⟩ : M) stmts platform := by
      unfold_ltl [platform, holds_insert, holds_singleton, KeyIn.lift_left, KeyIn.lift_right,
        KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, Tool.stmt]
      simp [noInformal]
    have part : (endToEnd.W ∪ development.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((development.specification solutions).head \
            Implementation.specifications [implementation])) ⊆
          endToEnd.W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(naiveW_iff _).mpr naive_calm,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_calm, hM⟩⟩)

/-- **The naive development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment Trace Claim J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .one [implementation]
  consistent := CompletedDevelopment.consistent_one rfl consistent

/-! ## What follows from the development

`completed` is the result. The theorems below are consequences that a reader
can want to see in Lean. The report shows the same sets. -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- What the programs implement: the contract of `step`. -/
theorem completed_specification : completed.specification = .one software.solution.S :=
  rfl

/-- What a person must accept about the inside of the machine: the valve of
the engines. The rule `narrow` introduced it. -/
theorem completed_introduced : completed.introduced = .one {↑Engine.valve} :=
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .one ∅ :=
  rfl

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = .one platform :=
  rfl

/-- Each statement of the contract has an implementation: no statement of a
specification stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = .one ∅ :=
  rfl

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander, with the valve of the engines, gives the requirements of the mission.
No statement about the code and no statement of the design is a
hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (endToEnd.W ∪ {↑Engine.valve})) :
    Holds m stmts endToEnd.R :=
  completed.sound_one rfl m
    (by rw [show completed.trusted.head = ∅ from congrArg Groups.head trusted]; simp)
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    hM
    (by
      rw [show completed.unimplemented.head = ∅ from congrArg Groups.head completed_unimplemented,
        Finset.union_empty]
      exact hW)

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

/-- The development of `endToEnd`: the rule `narrow` with the design, and one
open problem, `software`. The development has no solution and no evidence. -/
def development : Development Trace endToEnd :=
  .narrow endToEnd design (.leaf software reviewed_software_nonVacuous)

/-- The solution of the open problem: the contract of `step`. -/
def solutions : development.Solutions := fun _ => software.solution

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.narrow
    (ByProof.ofAdequate reviewed_design_adequate)
    ⟨fun i b _ => valve_specFeasible endToEnd _ (by decide) i b⟩
    ⟨reviewed_design_envFeasible⟩
    (Development.Evidence.leaf
      (ByProof.ofAdequate reviewed_software_adequate)
      ⟨reviewed_software_realizable⟩)

/-- The platform `M`: what VeriFast assumed about what the program runs
on. `filter.c` has no latch, so the
platform has no statement about its initial value. -/
abbrev platform : Finset K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `filter.c` on the platform implements the contract. Lean
decides that the tool assumed only statements of the platform, and that it
proved each statement of the contract. -/
def implementation : Implementation ctx Cert where
  program := "Examples/Lander/vf/filter.c"
  specification := software.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The descent satisfies the result of VeriFast, `W`, and the platform. -/
theorem consistent : ∃ m : M,
    (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
      Holds m stmts ((endToEnd.W ∪ development.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((development.specification solutions).head \
            Implementation.specifications [implementation]))) := by
  refine ⟨⟨noInformal, descent⟩, ?_, ?_⟩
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
    have part : (endToEnd.W ∪ development.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((development.specification solutions).head \
            Implementation.specifications [implementation])) ⊆
          endToEnd.W ∪ ({↑Engine.valve} ∪ platform) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨(reviewedW_iff _).mpr reviewed_descent,
        (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_descent, hM⟩⟩)

/-- **The reviewed development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment Trace Claim J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .one [implementation]
  consistent := CompletedDevelopment.consistent_one rfl consistent

/-! ## What follows from the development

`completed` is the result. The theorems below are consequences that a reader
can want to see in Lean. The report shows the same sets. -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- What the programs implement: the contract of `step`. -/
theorem completed_specification : completed.specification = .one software.solution.S :=
  rfl

/-- What a person must accept about the inside of the machine: the valve of
the engines. The rule `narrow` introduced it. -/
theorem completed_introduced : completed.introduced = .one {↑Engine.valve} :=
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .one ∅ :=
  rfl

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = .one platform :=
  rfl

/-- Each statement of the contract has an implementation: no statement of a
specification stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = .one ∅ :=
  rfl

/-- **The end-to-end claim.** In each behavior in which the result of
VeriFast and the platform statements are true: the domain knowledge about the
lander, with the valve of the engines, gives the requirements of the mission.
No statement about the code and no statement of the design is a
hypothesis. -/
theorem final (m : M) (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (endToEnd.W ∪ {↑Engine.valve})) :
    Holds m stmts endToEnd.R :=
  completed.sound_one rfl m
    (by rw [show completed.trusted.head = ∅ from congrArg Groups.head trusted]; simp)
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    hM
    (by
      rw [show completed.unimplemented.head = ∅ from congrArg Groups.head completed_unimplemented,
        Finset.union_empty]
      exact hW)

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

/-! # From the informal statements to the formulas

The two developments above start from formulas. Each formula has a sentence
beside it, and nothing says that the two agree.

The developments below are larger. Each one starts from the informal problem
(`informal`): each statement of `W` and of `R` is a sentence with no formula. The rule `formalize` replaces each sentence by its formula. Its
obligations are the readings: a sentence and its formula are true in the same
behaviors. No proof gives a reading, so each reading has a text as evidence,
and it is a trusted item. The development above is the part below the rule,
with no change. -/

/-- Each sentence with its reading. -/
abbrev allReadings : List (K × K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.reads_only_on_contact, ↑Landing.reads_only_on_contact),
   (↑Informal.spurious_at_deploy, ↑Landing.spurious_at_deploy),
   (↑Informal.deploys_high, ↑Landing.deploys_high),
   (↑Informal.no_early_cutoff, ↑Mission.no_early_cutoff),
   (↑Informal.cutoff_after_landing, ↑Mission.cutoff_after_landing)]

/-- The interpretation in which each sentence means its formula. -/
def asRead : Interpretation Sig (Trace Sig) :=
  Ltl.interpretation
    [("informal_contact_reads", contactReads),
     ("informal_landed_is_low", landedIsLow),
     ("informal_stays_landed", staysLanded),
     ("informal_low_stays", lowStays),
     ("informal_reads_only_on_contact", readsOnlyOnContact),
     ("informal_spurious_at_deploy", spuriousAtDeploy),
     ("informal_deploys_high", deploysHigh),
     ("informal_no_early_cutoff", noEarlyCutoff),
     ("informal_cutoff_after_landing", cutoffAfterLanding)]

/-- The readings can be true together: in `asRead`, each one is true. Lean
calculates the meaning of each sentence in `asRead`: it is the meaning of the
formula. -/
theorem asRead_reads : ∀ p ∈ allReadings, ∀ b : Trace Sig,
    Models.satisfies (⟨asRead, b⟩ : M) (stmts p.1) ↔
      Models.satisfies (⟨asRead, b⟩ : M) (stmts p.2) := by
  intro p hp
  simp only [allReadings, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ => Iff.rfl

/-- The text of each reading. -/
def accepted (c : Claim ctx) : ByText c :=
  "accepted in the review of the model: the formula says what the sentence says"

namespace Naive

/-- The naive development from the informal statements: `formalize`, and below it the
development of `endToEnd` with no change. -/
def informalDevelopment : Development Trace informal :=
  .formalize informal endToEnd readings missionReadings development

def informalSolutions : informalDevelopment.Solutions := fun _ => solutions

/-- The evidence: a text for each reading, and below the rule the proofs in
Lean of `evidence`. -/
def informalEvidence : informalDevelopment.Evidence JInformal informalSolutions :=
  Development.Evidence.formalize (Evidence.all (fun c => .inr (accepted c)) _)
    (Development.Evidence.map (fun _ _ j => .inl j) development solutions evidence)

/-- The calm, with each sentence as its formula, satisfies the result of
VeriFast, the sentences of `W`, the valve, and the platform. -/
theorem informalWitness :
    (∀ I ∈ [implementation], Models.satisfies (⟨asRead, calm⟩ : M) I.result) ∧
      Holds (⟨asRead, calm⟩ : M) stmts (informal.W ∪ ({↑Engine.valve} ∪ platform)) := by
  refine ⟨?_, (holds_union _ _ _ _).mpr
    ⟨?_, (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_calm, ?_⟩⟩⟩
  · intro I hI
    rw [List.mem_singleton.mp hI]
    intro _ _
    have proved : Certificate.proved vf =
        {↑Contract.latch_after_reading, ↑Contract.latch_only_low,
          ↑Contract.latch_waits_for_reading} := by
      decide
    change Holds _ stmts (Certificate.proved vf)
    rw [proved]
    exact (latchContract_iff _).mpr latchContract_calm
  · -- Each sentence of `W` is true, because its formula is true.
    have informalW : informal.W = (readings.map Prod.fst).toFinset := by decide
    have read : endToEnd.W = (readings.map Prod.snd).toFinset := by decide
    have known : ∀ p ∈ readings, p ∈ allReadings := by decide
    have formal : Holds (⟨asRead, calm⟩ : M) stmts endToEnd.W :=
      (naiveW_iff _).mpr naive_calm
    rw [read, holds_map_toFinset] at formal
    rw [informalW, holds_map_toFinset]
    exact fun p hp => (asRead_reads p (known p hp) calm).mpr (formal p hp)
  · -- The platform statements have no reading: they are true in `asRead`.
    intro k hk
    simp only [platform, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact True.intro

theorem informalConsistent : ∃ m : M,
    (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
      Holds m stmts ((informal.W ∪ informalDevelopment.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((informalDevelopment.specification informalSolutions).head \
            Implementation.specifications [implementation]))) :=
  ⟨⟨asRead, calm⟩, informalWitness.1, Holds.mono (by decide) informalWitness.2⟩

/-- **The naive development from the informal statements, with its implementation.** -/
def informalCompleted : CompletedDevelopment Trace Claim JInformal Cert informal where
  development := informalDevelopment
  solutions := informalSolutions
  evidence := informalEvidence
  implementations := .one [implementation]
  consistent := CompletedDevelopment.consistent_one rfl informalConsistent

/-! ## What follows from the larger development -/

/-- The evidence trusts the readings, and no other claim: one reading for
each sentence of `W` and of `R`. -/
theorem informal_trusted : informalCompleted.trusted =
    .one (Rule.readings informal (readings ++ missionReadings) (by decide)).toFinset :=
  rfl

/-- A person must accept seven readings. -/
theorem informal_trusted_card : informalCompleted.trusted.head.card = 7 := by
  decide

/-- The readings can be true together. -/
theorem informal_readings_hold : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies asRead t := by
  rw [show informalCompleted.trusted.head =
      (Rule.readings informal (readings ++ missionReadings) (by decide)).toFinset from
    congrArg Groups.head informal_trusted]
  intro t ht
  simp only [List.mem_toFinset, Rule.readings, List.mem_pmap, List.mem_filter] at ht
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := ht
  have known : ∀ p ∈ readings ++ missionReadings, p ∈ allReadings := by decide
  exact asRead_reads p (known p hp)

/-- **The end-to-end claim, from the informal statements.** At an interpretation at
which each reading is true, in each behavior in which the result of VeriFast
and the platform statements are true: the sentences about the lander, with
the valve of the engines, give the sentences of the mission. -/
theorem informal_final (m : M)
    (reads : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies m.interpretation t)
    (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (informal.W ∪ {↑Engine.valve})) :
    Holds m stmts informal.R := by
  have introduced : informalCompleted.introduced.head = {↑Engine.valve} := by decide
  have unimplemented : informalCompleted.unimplemented.head = ∅ := by decide
  exact informalCompleted.sound_one rfl m reads
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    hM
    (by rw [unimplemented, Finset.union_empty, introduced]; exact hW)

/-- The hypotheses of `informal_final` can be true together. -/
theorem informal_final_not_empty : ∃ m : M,
    (∀ t ∈ informalCompleted.trusted.head, Models.satisfies m.interpretation t) ∧
      Models.satisfies m (⟨vf⟩ : Trust) ∧ Holds m stmts platform ∧
        Holds m stmts (informal.W ∪ {↑Engine.valve}) :=
  ⟨⟨asRead, calm⟩, informal_readings_hold, informalWitness.1 implementation (by simp),
    informalWitness.2.mono (by decide), informalWitness.2.mono (by decide)⟩

/-- info: 'Lander.Naive.informal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms informal_final

end Naive

namespace Reviewed

/-- The reviewed development from the informal statements: `formalize`, and below it the
development of `endToEnd` with no change. -/
def informalDevelopment : Development Trace informal :=
  .formalize informal endToEnd readings missionReadings development

def informalSolutions : informalDevelopment.Solutions := fun _ => solutions

/-- The evidence: a text for each reading, and below the rule the proofs in
Lean of `evidence`. -/
def informalEvidence : informalDevelopment.Evidence JInformal informalSolutions :=
  Development.Evidence.formalize (Evidence.all (fun c => .inr (accepted c)) _)
    (Development.Evidence.map (fun _ _ j => .inl j) development solutions evidence)

/-- The descent, with each sentence as its formula, satisfies the result of
VeriFast, the sentences of `W`, the valve, and the platform. -/
theorem informalWitness :
    (∀ I ∈ [implementation], Models.satisfies (⟨asRead, descent⟩ : M) I.result) ∧
      Holds (⟨asRead, descent⟩ : M) stmts (informal.W ∪ ({↑Engine.valve} ∪ platform)) := by
  refine ⟨?_, (holds_union _ _ _ _).mpr
    ⟨?_, (holds_union _ _ _ _).mpr ⟨(valve_iff _).mpr valve_descent, ?_⟩⟩⟩
  · intro I hI
    rw [List.mem_singleton.mp hI]
    intro _ _
    have proved : Certificate.proved vf = {↑Contract.filter_cmd} := by
      decide
    change Holds _ stmts (Certificate.proved vf)
    rw [proved]
    exact (filterContract_iff _).mpr filterContract_descent
  · -- Each sentence of `W` is true, because its formula is true.
    have informalW : informal.W = (readings.map Prod.fst).toFinset := by decide
    have read : endToEnd.W = (readings.map Prod.snd).toFinset := by decide
    have known : ∀ p ∈ readings, p ∈ allReadings := by decide
    have formal : Holds (⟨asRead, descent⟩ : M) stmts endToEnd.W :=
      (reviewedW_iff _).mpr reviewed_descent
    rw [read, holds_map_toFinset] at formal
    rw [informalW, holds_map_toFinset]
    exact fun p hp => (asRead_reads p (known p hp) descent).mpr (formal p hp)
  · -- The platform statements have no reading: they are true in `asRead`.
    intro k hk
    simp only [platform, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact True.intro

theorem informalConsistent : ∃ m : M,
    (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
      Holds m stmts ((informal.W ∪ informalDevelopment.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((informalDevelopment.specification informalSolutions).head \
            Implementation.specifications [implementation]))) :=
  ⟨⟨asRead, descent⟩, informalWitness.1, Holds.mono (by decide) informalWitness.2⟩

/-- **The reviewed development from the informal statements, with its implementation.** -/
def informalCompleted : CompletedDevelopment Trace Claim JInformal Cert informal where
  development := informalDevelopment
  solutions := informalSolutions
  evidence := informalEvidence
  implementations := .one [implementation]
  consistent := CompletedDevelopment.consistent_one rfl informalConsistent

/-! ## What follows from the larger development -/

/-- The evidence trusts the readings, and no other claim: one reading for
each sentence of `W` and of `R`. -/
theorem informal_trusted : informalCompleted.trusted =
    .one (Rule.readings informal (readings ++ missionReadings) (by decide)).toFinset :=
  rfl

/-- A person must accept eight readings. -/
theorem informal_trusted_card : informalCompleted.trusted.head.card = 8 := by
  decide

/-- The readings can be true together. -/
theorem informal_readings_hold : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies asRead t := by
  rw [show informalCompleted.trusted.head =
      (Rule.readings informal (readings ++ missionReadings) (by decide)).toFinset from
    congrArg Groups.head informal_trusted]
  intro t ht
  simp only [List.mem_toFinset, Rule.readings, List.mem_pmap, List.mem_filter] at ht
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := ht
  have known : ∀ p ∈ readings ++ missionReadings, p ∈ allReadings := by decide
  exact asRead_reads p (known p hp)

/-- **The end-to-end claim, from the informal statements.** At an interpretation at
which each reading is true, in each behavior in which the result of VeriFast
and the platform statements are true: the sentences about the lander, with
the valve of the engines, give the sentences of the mission. -/
theorem informal_final (m : M)
    (reads : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies m.interpretation t)
    (tool : Models.satisfies m (⟨vf⟩ : Trust))
    (hM : Holds m stmts platform) (hW : Holds m stmts (informal.W ∪ {↑Engine.valve})) :
    Holds m stmts informal.R := by
  have introduced : informalCompleted.introduced.head = {↑Engine.valve} := by decide
  have unimplemented : informalCompleted.unimplemented.head = ∅ := by decide
  exact informalCompleted.sound_one rfl m reads
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    hM
    (by rw [unimplemented, Finset.union_empty, introduced]; exact hW)

/-- The hypotheses of `informal_final` can be true together. -/
theorem informal_final_not_empty : ∃ m : M,
    (∀ t ∈ informalCompleted.trusted.head, Models.satisfies m.interpretation t) ∧
      Models.satisfies m (⟨vf⟩ : Trust) ∧ Holds m stmts platform ∧
        Holds m stmts (informal.W ∪ {↑Engine.valve}) :=
  ⟨⟨asRead, descent⟩, informal_readings_hold, informalWitness.1 implementation (by simp),
    informalWitness.2.mono (by decide), informalWitness.2.mono (by decide)⟩

/-- info: 'Lander.Reviewed.informal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms informal_final

end Reviewed

end Lander
