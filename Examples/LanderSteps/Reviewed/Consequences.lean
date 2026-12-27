module

public import Examples.LanderSteps.Reviewed

/-!
# lander with steps: what follows from the reviewed development

Each theorem of this file is a consequence of `Reviewed.completed` or of
`Reviewed.informalCompleted`: what a person must accept, and the end-to-end
claim (`final`, `informal_final`, `final_of_items`).
-/

@[expose] public section

open DarkCorners

namespace LanderSteps

open Architecture

namespace Reviewed

/-! ## What follows from the development -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- The specifications of the open problems: the function part and the
timing part, each in its context. -/
theorem completed_specification : completed.specification =
    .cons ∅ (.cons ∅ (.cons FunctionPart.reviewedMachine.solution.S
      (.one TimingPart.timing.solution.S))) := by
  rfl

/-- What a person must accept about the inside of the descent control: the
statements about the drivers, the engines and the clock. The rule
`refineNarrow` introduced them, at the architecture level. -/
theorem completed_introduced : completed.introduced =
    .cons ∅ (.cons insideControl (.cons ∅ (.one ∅))) := by
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .cons ∅ (.cons ∅ (.cons ∅ (.one ∅))) :=
  rfl

/-- The platform of the completed development: `platform` in the context of
the function part, and `Timing.legal_caller` in the context of the timing
part. -/
theorem completed_platform : completed.platform =
    .cons ∅ (.cons ∅ (.cons platform (.one timingPlatform))) :=
  rfl

/-- **One result of a tool is trusted**: that of VeriFast for the function
part. The implementation of `Timing.legal_caller` has no tool. -/
theorem completed_toolResults : completed.toolResults =
    .cons [] (.cons [] (.cons [⟨vf⟩] (.one []))) := by
  rfl

/-- **`Timing.passes_recur` has no program.** VeriFast does not prove it: it
stays a hypothesis of the end-to-end claim. -/
theorem completed_unimplemented : completed.unimplemented =
    .cons ∅ (.cons ∅ (.cons ∅ (.one timingOpen))) := by
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each context, and they agree (`agree`).

- In the context of the function part: the result of VeriFast (`tool`) and
  the platform statements (`hM`).
- At the architecture level: the statements about the drivers, the engines
  and the clock (`inside`).
- In the context of the timing part: the platform statement
  `Timing.legal_caller` (`sequential`), and `Timing.passes_recur`
  (`timing`).

Then at the system level the domain knowledge gives the requirements of the
mission.

`timing` is a hypothesis because no tool proved it. No statement of the
function part and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Temporal, Γ.Model Trace) (agree : Agree M)
    (inside : Holds (M Architecture.ctx) Architecture.ctx.stmts insideControl)
    (tool : Models.satisfies (M FunctionPart.ctx) (⟨vf⟩ : FunctionTrust))
    (hM : Holds (M FunctionPart.ctx) FunctionPart.ctx.stmts platform)
    (sequential : Holds (M TimingPart.ctx) TimingPart.ctx.stmts timingPlatform)
    (timing : Holds (M TimingPart.ctx) TimingPart.ctx.stmts timingOpen)
    (hW : Holds (M ctx) ctx.stmts endToEnd.W) :
    Holds (M ctx) ctx.stmts endToEnd.R := by
  have none : ∀ {Γ : Context Temporal}, Holds (M Γ) Γ.stmts ∅ :=
    (holds_empty _ _).mpr trivial
  exact completed.sound M (agrees agree)
    (by rw [trusted]; exact ⟨nofun, nofun, nofun, nofun, trivial⟩)
    ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool,
        fun I hI => by
          rw [List.mem_singleton.mp hI]; exact (timingImplementation_noTool _).result _,
        trivial⟩
    (by rw [completed_platform]; exact ⟨none, none, hM, sequential, trivial⟩)
    hW
    (by rw [completed_introduced]; exact ⟨none, inside, none, none, trivial⟩)
    (by rw [completed_unimplemented]; exact ⟨none, none, none, timing, trivial⟩)

/-- info: 'LanderSteps.Reviewed.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

/-! ## What follows from the larger development -/

/-- The evidence trusts the readings, and no other claim: one reading for
each sentence of `W` and of `R`. They are all at the system level. -/
theorem informal_trusted : informalCompleted.trusted =
    .cons (Rule.readings informal (readings ++ missionReadings))
      (.cons ∅ (.cons ∅ (.one ∅))) :=
  rfl

/-- A person must accept ten readings. -/
theorem informal_trusted_card : informalCompleted.trusted.head.length = 10 := by
  decide

/-- The readings can be true together. -/
theorem informal_readings_hold :
    ∀ t ∈ informalCompleted.trusted.head, Models.satisfies asRead t := by
  rw [show informalCompleted.trusted.head =
      (Rule.readings informal (readings ++ missionReadings)) from
    congrArg Groups.head informal_trusted]
  intro t ht
  simp only [Rule.readings, List.mem_map, List.mem_filter] at ht
  obtain ⟨p, ⟨hp, _⟩, rfl⟩ := ht
  have known : ∀ p ∈ readings ++ missionReadings, p ∈ allReadings := by decide
  exact (Claim.satisfies_reading asRead informal p.1 p.2).mpr (asRead_reads p (known p hp))

/-- **The end-to-end claim, from the informal statements.** As `final`, but
about the sentences: at an interpretation of the system level at which each
reading is true (`reads`), the sentences about the lander give the sentences
of the mission. -/
theorem informal_final (M : ∀ Γ : Context Temporal, Γ.Model Trace) (agree : Agree M)
    (reads : ∀ t ∈ informalCompleted.trusted.head, Models.satisfies (M ctx).interpretation t)
    (inside : Holds (M Architecture.ctx) Architecture.ctx.stmts insideControl)
    (tool : Models.satisfies (M FunctionPart.ctx) (⟨vf⟩ : FunctionTrust))
    (hM : Holds (M FunctionPart.ctx) FunctionPart.ctx.stmts platform)
    (sequential : Holds (M TimingPart.ctx) TimingPart.ctx.stmts timingPlatform)
    (timing : Holds (M TimingPart.ctx) TimingPart.ctx.stmts timingOpen)
    (hW : Holds (M ctx) ctx.stmts informal.W) :
    Holds (M ctx) ctx.stmts informal.R := by
  have none : ∀ {Γ : Context Temporal}, Holds (M Γ) Γ.stmts ∅ :=
    (holds_empty _ _).mpr trivial
  have introduced : informalCompleted.introduced =
      .cons ∅ (.cons insideControl (.cons ∅ (.one ∅))) := rfl
  have platforms : informalCompleted.platform = .cons ∅ (.cons ∅ (.cons platform (.one timingPlatform))) :=
    rfl
  have unimplemented : informalCompleted.unimplemented =
      .cons ∅ (.cons ∅ (.cons ∅ (.one timingOpen))) := rfl
  exact informalCompleted.sound M (fun _ => ⟨⟨rfl, rfl⟩, agrees agree⟩)
    (by rw [informal_trusted] at reads ⊢; exact ⟨reads, nofun, nofun, nofun, trivial⟩)
    ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool,
        fun I hI => by
          rw [List.mem_singleton.mp hI]; exact (timingImplementation_noTool _).result _,
        trivial⟩
    (by rw [platforms]; exact ⟨none, none, hM, sequential, trivial⟩)
    hW
    (by rw [introduced]; exact ⟨none, inside, none, none, trivial⟩)
    (by rw [unimplemented]; exact ⟨none, none, none, timing, trivial⟩)

/-- The hypotheses of `informal_final` can be true together. -/
theorem informal_final_not_empty : ∃ M : ∀ Γ : Context Temporal, Γ.Model Trace,
    Agree M ∧
      (∀ t ∈ informalCompleted.trusted.head, Models.satisfies (M ctx).interpretation t) ∧
      Holds (M Architecture.ctx) Architecture.ctx.stmts insideControl ∧
      Models.satisfies (M FunctionPart.ctx) (⟨vf⟩ : FunctionTrust) ∧
      Holds (M FunctionPart.ctx) FunctionPart.ctx.stmts platform ∧
      Holds (M TimingPart.ctx) TimingPart.ctx.stmts timingPlatform ∧
      Holds (M TimingPart.ctx) TimingPart.ctx.stmts timingOpen ∧
      Holds (M ctx) ctx.stmts informal.W :=
  have ⟨known, tool, timing⟩ := good_below asReadBelow
  ⟨models asReadBelow descent.trace, models_agree _ _,
    by rw [asReadBelow_system]; exact informal_readings_hold,
    known.mono (by decide), tool, platform_models asReadBelow_silent _,
    timing.mono (by decide), timing.mono (by decide), told_descent⟩

/-- info: 'LanderSteps.Reviewed.informal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms informal_final

/-! ## The list of the assumptions

`CompletedDevelopment.assumptionItems` is the list of the assumptions of the
end-to-end claim. Lean proves that it has each assumption
(`CompletedDevelopment.mem_assumptionItems`). The report shows this list. -/

/-- **The requirements, from the list of the assumptions.** In models that
agree, if each item of the list that the report shows is true, the
requirements are true. -/
theorem final_of_items (M : ∀ Γ : Context Temporal, Γ.Model Trace)
    (agree : completed.development.Agrees M)
    (h : ∀ p ∈ completed.assumptionItems, p.2.Holds M) :
    Holds (M ctx) ctx.stmts endToEnd.R :=
  completed.sound_of_items M agree h

/-- info: 'LanderSteps.Reviewed.final_of_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms final_of_items

end Reviewed

end LanderSteps
