import DarkCorners.Evidence
import Examples.Lander.Model
import Examples.Lander.Proofs
import Examples.Lander.Architecture
import Examples.Lander.ArchitectureProofs

/-!
# lander

The touchdown monitor of a Mars lander. It has two levels, each with its own
context:

- the **system level** (`Lander.ctx`): the lander, its legs, its radar, and
  the descent control;
- the **architecture level** (`Architecture.ctx`): the descent control is the
  flight software and the engines.

The files of the system level do not import the architecture level. Read in
this order:

1. `Model.lean`: the system level. The phenomena, the statements, the
   problems and the designs.
2. `Architecture.lean`: the architecture level. The refinement, the problems
   of the software, and the certificates.
3. This file: the two developments with their implementations, what a person
   must accept for each one, and what the review changed.

`Proofs.lean` and `ArchitectureProofs.lean` have the proofs only. The C files
and the annotations for VeriFast are in `Examples/Lander/vf`.

Each of `Naive` and `Reviewed` has two parts:

- `development`: `W, S ⊢ R`, for the problem `endToEnd` of the system level.
  Its machine is the descent control. Its specification is the design for
  the engines. The rule `refineNarrow` goes to the architecture level and
  moves the engines to the environment: the lower problem is `software`, with
  the valve as domain knowledge and the design as its requirement. The
  specification of `software` is the contract of the function `step`. Each
  claim has a proof in Lean. The development trusts nothing.
- `implementation`: `M, P ⊢ S`. The C file on the platform implements the
  contract. The evidence is the certificate of VeriFast.

`completed` is the one object that has the two. The theorems after it are
consequences of the development, and `final` is the end-to-end claim. All
that a person must accept is reachable from `completed`. The lists are in
groups: the first group is the system level, and the second one is the
architecture level.

| What | Where | About | Level |
|---|---|---|---|
| domain knowledge | `endToEnd.W` | the lander, its legs, its radar | system |
| inside the machine | `completed.introduced` | the valve of the engines | architecture |
| platform | `completed.platform` | what the program runs on | architecture |
| result of the tool | `completed.toolResults` | VeriFast | architecture |
| specification with no implementation | `completed.unimplemented` | nothing | |
-/

open DarkCorners

namespace Lander

open Architecture

/-! # The requirement is not a specification

The first idea for a specification is the requirement itself: "shut the
engines down only on the surface". It is not a specification: it reads
`landed`, and the machine does not see `landed`. The scope check of
`Problem` refuses it. To write `S`, a person must say how the machine knows
that the lander is on the surface. That is domain knowledge, and it goes into
`W`, where a reviewer reads it. -/

theorem requirement_is_not_a_spec :
    ¬ ∀ p ∈ (Scope.scope (ctx.stmts ↑Mission.no_early_cutoff) : PhenSet Sig),
      controlClass p ∈ envReads ∩ machineReads := by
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
      softwareClass p ∈ envReads ∩ machineReads := by
  decide

/-- It is also not domain knowledge and not a requirement: `W` and `R` are
about what the environment can read. -/
theorem latch_state_is_not_about_the_world :
    ¬ ∀ p ∈ (Scope.scope latchState : PhenSet Architecture.Sig), softwareClass p ∈ envReads := by
  decide

/-- The reverse holds for the platform. A platform statement can read the
latch, because it is about the machine side: `Tool.latch_init` does. It
cannot read what the environment hides: a statement about the surface is
domain knowledge, not a platform statement. `CompletedDevelopment` has this
check (`platformScope`). -/
theorem platform_reads_the_machine_side :
    (∀ p ∈ (Scope.scope (Architecture.ctx.stmts ↑Tool.latch_init) : PhenSet Architecture.Sig),
        softwareClass p ∈ machineReads) ∧
      ¬ ∀ p ∈ (Scope.scope (Architecture.ctx.stmts ↑Landing.contact_reads) : PhenSet Architecture.Sig),
        softwareClass p ∈ machineReads := by
  decide

/-- The interpretation `i` says nothing about the platform statements. They
are statements of the architecture level, so an interpretation of the system
level has no meaning for them. -/
abbrev SilentAboutPlatform (i : Interpretation Sig (Trace Sig)) : Prop :=
  ∀ inf : _root_.Informal Sig, inf.name ∈ ["harness", "drivers", "latch_init", "c_semantics"] →
    ∀ b, (i inf).val b

/-! # The naive development -/

namespace Naive

/-- The development of `endToEnd`: the rule `refineNarrow` with the design, and one
open problem, `software`, in the finer context. The development has no solution and no evidence. -/
def development : Development (.relative Trace) endToEnd :=
  .refineNarrow refinement endToEnd design (.leaf software naive_software_nonVacuous)

/-- The solution of the open problem: the contract of `step`. -/
def solutions : development.Solutions := fun _ => software.solution

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.refineNarrow
    (ByProof.ofAdequate naive_design_adequate)
    ⟨naive_design_envFeasible⟩
    ⟨fun i b _ => valve_specFeasible (endToEnd.lift refinement) _ (by decide) i b⟩
    (Development.Evidence.leaf
      (ByProof.ofAdequate naive_software_adequate)
      ⟨naive_software_relativelyConsistent⟩)

/-- The platform `M`: what VeriFast assumed about what the program runs
on. -/
abbrev platform : List Architecture.ctx.K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `latch.c` on the platform implements the contract. Lean
decides that the tool assumed only statements of the platform, and that it
proved each statement of the contract. -/
def implementation : Implementation Architecture.ctx Cert where
  program := "Examples/Lander/vf/latch.c"
  specification := software.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The calm, with the software inside the descent control, satisfies the
result of VeriFast, the valve, and the platform. -/
theorem below_calm (i : Interpretation Sig (Trace Sig)) (silent : SilentAboutPlatform i) :
    Models.satisfies (models ⟨i, calm⟩ Architecture.ctx) implementation.result ∧
      Holds (models ⟨i, calm⟩ Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve} ∧
        Holds (models ⟨i, calm⟩ Architecture.ctx) Architecture.ctx.stmts platform := by
  refine ⟨?_, ?_, (platform_models ⟨i, calm⟩ silent).mono (by decide)⟩
  · intro _ _
    have proved : Certificate.proved vf = software.solution.S := by decide
    change Holds _ Architecture.ctx.stmts (Certificate.proved vf)
    rw [proved, models_architecture]
    exact (latchContract_iff _).mpr latchContract_calm
  · rw [models_architecture]
    exact (valve_iff _).mpr (valve_inside _)

/-- The calm satisfies the domain knowledge. -/
theorem known_calm (i : Interpretation Sig (Trace Sig)) :
    Holds (models ⟨i, calm⟩ ctx) ctx.stmts endToEnd.W := by
  rw [models_system]
  exact (naiveW_iff _).mpr naive_calm

/-- **The naive development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment (.relative Trace) (Claim (.relative Trace)) J Cert endToEnd where
  nonvacuous := endToEnd_nonVacuous
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.one [implementation])
  consistent := by
    obtain ⟨tool, valve, platform⟩ := below_calm noInformal (fun _ _ _ => trivial)
    exact ⟨_, fun _ => ⟨models_agree _, trivial⟩,
      ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩,
      known_calm _,
      .second valve, .second (platform.mono (by decide)),
      .second (((holds_empty _ _).mpr trivial).mono (by decide))⟩

/-! ## What follows from the development

`completed` is the result. The theorems below are consequences that a reader
can want to see in Lean. The report shows the same lists. -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- What the programs implement: the contract of `step`. -/
theorem completed_specification : completed.specification = .cons ∅ (.one software.solution.S) :=
  rfl

/-- What a person must accept about the inside of the machine: the valve of
the engines. The rule `refineNarrow` introduced it, at the architecture
level. -/
theorem completed_introduced : completed.introduced = .cons ∅ (.one {↑Engine.valve}) :=
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .cons ∅ (.one ∅) :=
  rfl

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = .cons ∅ (.one platform) :=
  rfl

/-- Each statement of the contract has an implementation: no statement of a
specification stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = .cons ∅ (.one ∅) :=
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each level, and the two levels agree: an informal statement means the same
(`words`), and the system level sees the behavior of the architecture level
(`finer`). If the result of VeriFast, the platform statements and the valve of
the engines are true at the architecture level, then at the system level the
domain knowledge about the lander gives the requirements of the mission. No
statement about the code and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Ltl, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior)
    (tool : Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust))
    (hM : Holds (M Architecture.ctx) Architecture.ctx.stmts platform)
    (valve : Holds (M Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve})
    (hW : Holds (M ctx) ctx.stmts endToEnd.W) :
    Holds (M ctx) ctx.stmts endToEnd.R :=
  completed.sound M (fun _ => ⟨⟨words, finer⟩, trivial⟩)
    (by rw [trusted]; exact ⟨nofun, nofun, trivial⟩)
    ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩
    (by rw [completed_platform]; exact .second hM)
    hW
    (by rw [completed_introduced]; exact .second valve)
    (by rw [completed_unimplemented]; exact .second ((holds_empty _ _).mpr trivial))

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

/-- The development of `endToEnd`: the rule `refineNarrow` with the design, and one
open problem, `software`, in the finer context. The development has no solution and no evidence. -/
def development : Development (.relative Trace) endToEnd :=
  .refineNarrow refinement endToEnd design (.leaf software reviewed_software_nonVacuous)

/-- The solution of the open problem: the contract of `step`. -/
def solutions : development.Solutions := fun _ => software.solution

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.refineNarrow
    (ByProof.ofAdequate reviewed_design_adequate)
    ⟨reviewed_design_envFeasible⟩
    ⟨fun i b _ => valve_specFeasible (endToEnd.lift refinement) _ (by decide) i b⟩
    (Development.Evidence.leaf
      (ByProof.ofAdequate reviewed_software_adequate)
      ⟨reviewed_software_relativelyConsistent⟩)

/-- The platform `M`: what VeriFast assumed about what the program runs
on. `filter.c` has no latch, so the
platform has no statement about its initial value. -/
abbrev platform : List Architecture.ctx.K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- `M, P ⊢ S`: `filter.c` on the platform implements the contract. Lean
decides that the tool assumed only statements of the platform, and that it
proved each statement of the contract. -/
def implementation : Implementation Architecture.ctx Cert where
  program := "Examples/Lander/vf/filter.c"
  specification := software.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The descent, with the software inside the descent control, satisfies the
result of VeriFast, the valve, and the platform. -/
theorem below_descent (i : Interpretation Sig (Trace Sig)) (silent : SilentAboutPlatform i) :
    Models.satisfies (models ⟨i, descent⟩ Architecture.ctx) implementation.result ∧
      Holds (models ⟨i, descent⟩ Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve} ∧
        Holds (models ⟨i, descent⟩ Architecture.ctx) Architecture.ctx.stmts platform := by
  refine ⟨?_, ?_, (platform_models ⟨i, descent⟩ silent).mono (by decide)⟩
  · intro _ _
    have proved : Certificate.proved vf = software.solution.S := by decide
    change Holds _ Architecture.ctx.stmts (Certificate.proved vf)
    rw [proved, models_architecture]
    exact (filterContract_iff _).mpr filterContract_descent
  · rw [models_architecture]
    exact (valve_iff _).mpr (valve_inside _)

/-- The descent satisfies the domain knowledge. -/
theorem known_descent (i : Interpretation Sig (Trace Sig)) :
    Holds (models ⟨i, descent⟩ ctx) ctx.stmts endToEnd.W := by
  rw [models_system]
  exact (reviewedW_iff _).mpr reviewed_descent

/-- **The reviewed development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment (.relative Trace) (Claim (.relative Trace)) J Cert endToEnd where
  nonvacuous := endToEnd_nonVacuous
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.one [implementation])
  consistent := by
    obtain ⟨tool, valve, platform⟩ := below_descent noInformal (fun _ _ _ => trivial)
    exact ⟨_, fun _ => ⟨models_agree _, trivial⟩,
      ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩,
      known_descent _,
      .second valve, .second (platform.mono (by decide)),
      .second (((holds_empty _ _).mpr trivial).mono (by decide))⟩

/-! ## What follows from the development

`completed` is the result. The theorems below are consequences that a reader
can want to see in Lean. The report shows the same lists. -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- What the programs implement: the contract of `step`. -/
theorem completed_specification : completed.specification = .cons ∅ (.one software.solution.S) :=
  rfl

/-- What a person must accept about the inside of the machine: the valve of
the engines. The rule `refineNarrow` introduced it, at the architecture
level. -/
theorem completed_introduced : completed.introduced = .cons ∅ (.one {↑Engine.valve}) :=
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .cons ∅ (.one ∅) :=
  rfl

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = .cons ∅ (.one platform) :=
  rfl

/-- Each statement of the contract has an implementation: no statement of a
specification stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = .cons ∅ (.one ∅) :=
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each level, and the two levels agree: an informal statement means the same
(`words`), and the system level sees the behavior of the architecture level
(`finer`). If the result of VeriFast, the platform statements and the valve of
the engines are true at the architecture level, then at the system level the
domain knowledge about the lander gives the requirements of the mission. No
statement about the code and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Ltl, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior)
    (tool : Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust))
    (hM : Holds (M Architecture.ctx) Architecture.ctx.stmts platform)
    (valve : Holds (M Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve})
    (hW : Holds (M ctx) ctx.stmts endToEnd.W) :
    Holds (M ctx) ctx.stmts endToEnd.R :=
  completed.sound M (fun _ => ⟨⟨words, finer⟩, trivial⟩)
    (by rw [trusted]; exact ⟨nofun, nofun, trivial⟩)
    ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩
    (by rw [completed_platform]; exact .second hM)
    hW
    (by rw [completed_introduced]; exact .second valve)
    (by rw [completed_unimplemented]; exact .second ((holds_empty _ _).mpr trivial))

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
with no change. The sentences and their readings are at the system level. -/

/-- Each sentence with its reading. -/
abbrev allReadings : List (ctx.K × ctx.K) :=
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
    Models.satisfies (⟨asRead, b⟩ : M) (ctx.stmts p.1) ↔
      Models.satisfies (⟨asRead, b⟩ : M) (ctx.stmts p.2) := by
  intro p hp
  simp only [allReadings, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ => Iff.rfl

/-- The sentences are about the system level: `asRead` says nothing about the
platform statements. -/
theorem asRead_silent : SilentAboutPlatform asRead := by
  intro inf name b
  refine Ltl.interpretation_none ?_ b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at name
  rcases name with h | h | h | h <;> rw [h] <;> decide

/-- The text of each reading. -/
def accepted (c : Claim (.relative Trace) ctx) : ByText c :=
  "accepted in the review of the model: the formula says what the sentence says"

namespace Naive

/-- The naive development from the informal statements: `formalize`, and below it the
development of `endToEnd` with no change. -/
def informalDevelopment : Development (.relative Trace) informal :=
  .formalize informal endToEnd readings missionReadings development

def informalSolutions : informalDevelopment.Solutions := fun _ => solutions

/-- The evidence: a text for each reading, and below the rule the proofs in
Lean of `evidence`. -/
def informalEvidence : informalDevelopment.Evidence JInformal informalSolutions :=
  Development.Evidence.formalize (Evidence.all (fun c => .inr (accepted c)) _)
    (Development.Evidence.map (fun _ _ j => .inl j) development solutions evidence)

/-- The calm, with each sentence as its formula, satisfies the sentences of
`W`: each sentence is true, because its formula is true. -/
theorem told_calm : Holds (models ⟨asRead, calm⟩ ctx) ctx.stmts informal.W := by
  have informalW : Keys.Same informal.W (readings.map Prod.fst) := by decide
  have read : Keys.Same endToEnd.W (readings.map Prod.snd) := by decide
  have known : ∀ p ∈ readings, p ∈ allReadings := by decide
  have formal := known_calm asRead
  rw [models_system, holds_same _ _ read, holds_map] at formal
  rw [models_system, holds_same _ _ informalW, holds_map]
  exact fun p hp => (asRead_reads p (known p hp) calm).mpr (formal p hp)

/-- The sentences of `W` alone do not give the sentences of `R`: in the same
behavior as for the formulas, with each sentence as its formula. -/
theorem informal_nonVacuous : informal.NonVacuous (B := Trace Sig) :=
  ⟨⟨asRead, hover⟩,
    (holds_readings _ _ readings
      (fun p hp => asRead_reads p ((by decide : ∀ p ∈ readings, p ∈ allReadings) p hp) hover)
      (by decide) (by decide)).mpr ((naiveW_iff _).mpr naive_hover),
    fun h => hover_not_requirements ((mission_iff _).mp
      ((holds_readings _ _ missionReadings
        (fun p hp => asRead_reads p ((by decide : ∀ p ∈ missionReadings, p ∈ allReadings) p hp) hover)
        (by decide) (by decide)).mp h))⟩

/-- **The naive development from the informal statements, with its implementation.** -/
def informalCompleted : CompletedDevelopment (.relative Trace) (Claim (.relative Trace)) JInformal Cert informal where
  nonvacuous := informal_nonVacuous
  development := informalDevelopment
  solutions := informalSolutions
  evidence := informalEvidence
  implementations := .cons [] (.one [implementation])
  consistent := by
    obtain ⟨tool, valve, platform⟩ := below_calm asRead asRead_silent
    exact ⟨_, fun _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨models_agree _, trivial⟩⟩,
      ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩,
      told_calm,
      .second valve, .second (platform.mono (by decide)),
      .second (((holds_empty _ _).mpr trivial).mono (by decide))⟩

/-! ## What follows from the larger development -/

/-- The evidence trusts the readings, and no other claim: one reading for
each sentence of `W` and of `R`. They are all at the system level. -/
theorem informal_trusted : informalCompleted.trusted =
    .cons (Rule.readings informal (readings ++ missionReadings) (by decide)) (.one ∅) :=
  rfl

/-- A person must accept seven readings. -/
theorem informal_trusted_card : informalCompleted.trusted.head.length = 7 := by
  decide

/-- The readings can be true together. -/
theorem informal_readings_hold : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies asRead t := by
  rw [show informalCompleted.trusted.head =
      (Rule.readings informal (readings ++ missionReadings) (by decide)) from
    congrArg Groups.head informal_trusted]
  intro t ht
  simp only [Rule.readings, List.mem_pmap, List.mem_filter] at ht
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := ht
  have known : ∀ p ∈ readings ++ missionReadings, p ∈ allReadings := by decide
  exact asRead_reads p (known p hp)

/-- **The end-to-end claim, from the informal statements.** As `final`, but
about the sentences: at an interpretation of the system level at which each
reading is true, the sentences about the lander give the sentences of the
mission. -/
theorem informal_final (M : ∀ Γ : Context Ltl, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior)
    (reads : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies (M ctx).interpretation t)
    (tool : Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust))
    (hM : Holds (M Architecture.ctx) Architecture.ctx.stmts platform)
    (valve : Holds (M Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve})
    (hW : Holds (M ctx) ctx.stmts informal.W) :
    Holds (M ctx) ctx.stmts informal.R :=
  have introduced : informalCompleted.introduced = .cons ∅ (.one {↑Engine.valve}) := rfl
  have platforms : informalCompleted.platform = .cons ∅ (.one platform) := rfl
  have unimplemented : informalCompleted.unimplemented = .cons ∅ (.one ∅) := rfl
  informalCompleted.sound M (fun _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨words, finer⟩, trivial⟩⟩)
    (by rw [informal_trusted] at reads ⊢; exact ⟨reads, nofun, trivial⟩)
    ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩
    (by rw [platforms]; exact .second hM)
    hW
    (by rw [introduced]; exact .second valve)
    (by rw [unimplemented]; exact .second ((holds_empty _ _).mpr trivial))

/-- The hypotheses of `informal_final` can be true together. -/
theorem informal_final_not_empty : ∃ M : ∀ Γ : Context Ltl, Γ.Model Trace,
    Interpretation.Along refinement.hom (M ctx).interpretation
        (M Architecture.ctx).interpretation ∧
      Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior ∧
        (∀ t ∈ informalCompleted.trusted.head, Models.satisfies (M ctx).interpretation t) ∧
          Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust) ∧
            Holds (M Architecture.ctx) Architecture.ctx.stmts platform ∧
              Holds (M Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve} ∧
                Holds (M ctx) ctx.stmts informal.W :=
  have ⟨tool, valve, platform⟩ := below_calm asRead asRead_silent
  ⟨models ⟨asRead, calm⟩, (models_agree _).1, (models_agree _).2,
    by rw [models_system]; exact informal_readings_hold, tool, platform, valve, told_calm⟩

/-- info: 'Lander.Naive.informal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms informal_final

end Naive

namespace Reviewed

/-- The reviewed development from the informal statements: `formalize`, and below it the
development of `endToEnd` with no change. -/
def informalDevelopment : Development (.relative Trace) informal :=
  .formalize informal endToEnd readings missionReadings development

def informalSolutions : informalDevelopment.Solutions := fun _ => solutions

/-- The evidence: a text for each reading, and below the rule the proofs in
Lean of `evidence`. -/
def informalEvidence : informalDevelopment.Evidence JInformal informalSolutions :=
  Development.Evidence.formalize (Evidence.all (fun c => .inr (accepted c)) _)
    (Development.Evidence.map (fun _ _ j => .inl j) development solutions evidence)

/-- The descent, with each sentence as its formula, satisfies the sentences of
`W`: each sentence is true, because its formula is true. -/
theorem told_descent : Holds (models ⟨asRead, descent⟩ ctx) ctx.stmts informal.W := by
  have informalW : Keys.Same informal.W (readings.map Prod.fst) := by decide
  have read : Keys.Same endToEnd.W (readings.map Prod.snd) := by decide
  have known : ∀ p ∈ readings, p ∈ allReadings := by decide
  have formal := known_descent asRead
  rw [models_system, holds_same _ _ read, holds_map] at formal
  rw [models_system, holds_same _ _ informalW, holds_map]
  exact fun p hp => (asRead_reads p (known p hp) descent).mpr (formal p hp)

/-- The sentences of `W` alone do not give the sentences of `R`: in the same
behavior as for the formulas, with each sentence as its formula. -/
theorem informal_nonVacuous : informal.NonVacuous (B := Trace Sig) :=
  ⟨⟨asRead, hover⟩,
    (holds_readings _ _ readings
      (fun p hp => asRead_reads p ((by decide : ∀ p ∈ readings, p ∈ allReadings) p hp) hover)
      (by decide) (by decide)).mpr ((reviewedW_iff _).mpr reviewed_hover),
    fun h => hover_not_requirements ((mission_iff _).mp
      ((holds_readings _ _ missionReadings
        (fun p hp => asRead_reads p ((by decide : ∀ p ∈ missionReadings, p ∈ allReadings) p hp) hover)
        (by decide) (by decide)).mp h))⟩

/-- **The reviewed development from the informal statements, with its implementation.** -/
def informalCompleted : CompletedDevelopment (.relative Trace) (Claim (.relative Trace)) JInformal Cert informal where
  nonvacuous := informal_nonVacuous
  development := informalDevelopment
  solutions := informalSolutions
  evidence := informalEvidence
  implementations := .cons [] (.one [implementation])
  consistent := by
    obtain ⟨tool, valve, platform⟩ := below_descent asRead asRead_silent
    exact ⟨_, fun _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨models_agree _, trivial⟩⟩,
      ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩,
      told_descent,
      .second valve, .second (platform.mono (by decide)),
      .second (((holds_empty _ _).mpr trivial).mono (by decide))⟩

/-! ## What follows from the larger development -/

/-- The evidence trusts the readings, and no other claim: one reading for
each sentence of `W` and of `R`. They are all at the system level. -/
theorem informal_trusted : informalCompleted.trusted =
    .cons (Rule.readings informal (readings ++ missionReadings) (by decide)) (.one ∅) :=
  rfl

/-- A person must accept eight readings. -/
theorem informal_trusted_card : informalCompleted.trusted.head.length = 8 := by
  decide

/-- The readings can be true together. -/
theorem informal_readings_hold : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies asRead t := by
  rw [show informalCompleted.trusted.head =
      (Rule.readings informal (readings ++ missionReadings) (by decide)) from
    congrArg Groups.head informal_trusted]
  intro t ht
  simp only [Rule.readings, List.mem_pmap, List.mem_filter] at ht
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := ht
  have known : ∀ p ∈ readings ++ missionReadings, p ∈ allReadings := by decide
  exact asRead_reads p (known p hp)

/-- **The end-to-end claim, from the informal statements.** As `final`, but
about the sentences: at an interpretation of the system level at which each
reading is true, the sentences about the lander give the sentences of the
mission. -/
theorem informal_final (M : ∀ Γ : Context Ltl, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior)
    (reads : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies (M ctx).interpretation t)
    (tool : Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust))
    (hM : Holds (M Architecture.ctx) Architecture.ctx.stmts platform)
    (valve : Holds (M Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve})
    (hW : Holds (M ctx) ctx.stmts informal.W) :
    Holds (M ctx) ctx.stmts informal.R :=
  have introduced : informalCompleted.introduced = .cons ∅ (.one {↑Engine.valve}) := rfl
  have platforms : informalCompleted.platform = .cons ∅ (.one platform) := rfl
  have unimplemented : informalCompleted.unimplemented = .cons ∅ (.one ∅) := rfl
  informalCompleted.sound M (fun _ => ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨words, finer⟩, trivial⟩⟩)
    (by rw [informal_trusted] at reads ⊢; exact ⟨reads, nofun, trivial⟩)
    ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩
    (by rw [platforms]; exact .second hM)
    hW
    (by rw [introduced]; exact .second valve)
    (by rw [unimplemented]; exact .second ((holds_empty _ _).mpr trivial))

/-- The hypotheses of `informal_final` can be true together. -/
theorem informal_final_not_empty : ∃ M : ∀ Γ : Context Ltl, Γ.Model Trace,
    Interpretation.Along refinement.hom (M ctx).interpretation
        (M Architecture.ctx).interpretation ∧
      Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior ∧
        (∀ t ∈ informalCompleted.trusted.head, Models.satisfies (M ctx).interpretation t) ∧
          Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust) ∧
            Holds (M Architecture.ctx) Architecture.ctx.stmts platform ∧
              Holds (M Architecture.ctx) Architecture.ctx.stmts {↑Engine.valve} ∧
                Holds (M ctx) ctx.stmts informal.W :=
  have ⟨tool, valve, platform⟩ := below_descent asRead asRead_silent
  ⟨models ⟨asRead, descent⟩, (models_agree _).1, (models_agree _).2,
    by rw [models_system]; exact informal_readings_hold, tool, platform, valve, told_descent⟩

/-- info: 'Lander.Reviewed.informal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms informal_final

end Reviewed

end Lander
