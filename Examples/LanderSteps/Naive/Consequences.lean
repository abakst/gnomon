module

public import Examples.LanderSteps.Naive

/-!
# lander with steps: what follows from the naive development

Each theorem of this file is a consequence of `Naive.completed` or of
`Naive.informalCompleted`: what a person must accept, and the end-to-end
claim (`final`, `informal_final`).
-/

@[expose] public section

open DarkCorners

namespace LanderSteps

open Architecture

namespace Naive

/-- The specification of `endToEnd` is the latching design. -/
theorem completed_solution : completed.solution = design := rfl

theorem completed_specification : completed.specification =
    .cons ∅ (.cons ∅ (.cons FunctionPart.latchMachine.solution.S
      (.one TimingPart.timing.solution.S))) := by
  rfl

theorem completed_introduced : completed.introduced =
    .cons ∅ (.cons insideControl (.cons ∅ (.one ∅))) := by
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .cons ∅ (.cons ∅ (.cons ∅ (.one ∅))) :=
  rfl

theorem completed_platform : completed.platform =
    .cons ∅ (.cons ∅ (.cons platform (.one timingPlatform))) :=
  rfl

theorem completed_unimplemented : completed.unimplemented =
    .cons ∅ (.cons ∅ (.cons ∅ (.one timingOpen))) := by
  rfl

/-- **The end-to-end claim of the naive development.** The hypotheses are
those of `Reviewed.final`, with the result of VeriFast for `latch.c`.
Then at the system level the naive domain knowledge gives the requirements
of the mission.

The claim is true, and it says nothing about the real lander: the real
lander does not satisfy `hW`, because `Landing.reads_only_on_contact` is
false for it. -/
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

/-- info: 'LanderSteps.Naive.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

/-- The evidence trusts the readings, and no other claim. -/
theorem informal_trusted : informalCompleted.trusted =
    .cons (Rule.readings informal (readings ++ missionReadings))
      (.cons ∅ (.cons ∅ (.one ∅))) :=
  rfl

/-- A person must accept eight readings. One of them is the reading of "the
touchdown sensor reports contact only when the lander is on the surface".
The formula says what the sentence says; the sentence is false. -/
theorem informal_trusted_card : informalCompleted.trusted.head.length = 8 := by
  decide

/-- **The end-to-end claim of the naive development, from the informal
statements.** -/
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

/-- info: 'LanderSteps.Naive.informal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms informal_final

end Naive

end LanderSteps
