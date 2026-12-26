import Examples.LanderSteps.Shared

/-!
# lander with steps: the reviewed development

The development of `endToEnd` with the filtering design, and its
implementation `vf/filter.c`. `completed` is the one object that has the
two. `informalCompleted` is the same development from the informal
statements: one more rule above it, `formalize`.

`Reviewed/Consequences.lean` has what follows from the two objects.
-/

open DarkCorners

namespace LanderSteps

open Architecture

namespace Reviewed

/-! # The development -/

/-- The development of the function part: the rule `narrow` with no domain
removed, and the machine problem as an open problem. The specification of
the machine problem is the machine statement. -/
abbrev functionDevelopment : Development (.game) FunctionPart.reviewed :=
  .narrow FunctionPart.reviewed FunctionPart.reviewed.solution
    (.leaf FunctionPart.reviewedMachine functionMachine_part_nonVacuous)

abbrev functionSolutions : functionDevelopment.Solutions :=
  fun _ => FunctionPart.reviewedMachine.solution

/-- The evidence for the function part. The adequacy claim of the machine
problem is the proof that the machine implements the specification. -/
def functionEvidence : functionDevelopment.Evidence J functionSolutions :=
  Development.Evidence.narrow (J := J) (G := FunctionPart.reviewed)
    (D := FunctionPart.reviewed.solution)
    (sub := .leaf FunctionPart.reviewedMachine functionMachine_part_nonVacuous)
    (s := show (Development.leaf (N := .game) FunctionPart.reviewedMachine
      functionMachine_part_nonVacuous).Solutions from FunctionPart.reviewedMachine.solution)
    (ByProof.ofAdequate function_part_adequate)
    ⟨functionMachine_part_side⟩
    ⟨functionMachine_goal_side⟩
    (Development.Evidence.leaf (P := FunctionPart.reviewedMachine)
      (S := FunctionPart.reviewedMachine.solution)
      (ByProof.ofAdequate functionMachine_part_adequate)
      ⟨functionMachine_part_consistent⟩)

/-- The two parts, each as an open problem in its own context. The rule
`project` goes from the part at the architecture level to it. -/
def open_ : ∀ j, Development (.game) (parts j) :=
  Fin.both
    (.project FunctionPart.refinement functionDevelopment)
    (.project TimingPart.refinement (.leaf TimingPart.timing timing_part_nonVacuous))

/-- The development of `software`: the join of the two parts. -/
def joined : Development (.game) software :=
  .join software parts "software" open_

def joined.solutions : joined.Solutions :=
  Fin.both (α := fun j => (open_ j).Solutions)
    (fun _ => functionSolutions) (fun _ => TimingPart.timing.solution)

def development : Development (.game) endToEnd :=
  .refineNarrow refinement endToEnd design joined

def solutions : development.Solutions := fun _ => joined.solutions

/-- The evidence: a proof in Lean for each obligation. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.refineNarrow
    (ByProof.ofAdequate design_adequate)
    ⟨knowledge_side⟩
    ⟨inside_realizable⟩
    (Development.Evidence.join (s := joined.solutions)
      (ByProof.ofAdequate join_adequate)
      ⟨join_consistent⟩
      (Fin.both (α := fun j => (open_ j).Evidence J (joined.solutions j))
        (Development.Evidence.project
          functionEvidence)
        (Development.Evidence.project
          (Development.Evidence.leaf (P := TimingPart.timing) (S := TimingPart.timing.solution)
            (ByProof.ofAdequate timing_part_adequate)
            ⟨timing_part_consistent⟩))))

/-- Models that agree, agree along each link of the development. The join
does not change the context. -/
theorem agrees {M : ∀ Γ : Context Temporal, Γ.Model Trace} (a : Agree M) :
    development.Agrees M :=
  fun _ => ⟨⟨a.words, a.finer⟩, Fin.both
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.functionWords, a.functionView⟩, fun _ => ⟨⟨rfl, rfl⟩, trivial⟩⟩⟩
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.timingWords, a.timingView⟩, trivial⟩⟩⟩

/-- The certificate of VeriFast for `filter.c`: `Presentation.certificate` for
the presentation of the machine of the filtering design, with the result
line of VeriFast (`Examples/LanderSteps/Generated.lean`, from
`vf/verify.sh`). No person wrote a reading. -/
abbrev vf : Cert FunctionPart.ctx.K := Generated.filter

/-- `M, P ⊢ S` for the function part: `filter.c` on the platform implements
it. `timingImplementation` is for `Timing.legal_caller`. -/
def implementation : Implementation FunctionPart.ctx Cert where
  program := "Examples/LanderSteps/vf/filter.c"
  specification := FunctionPart.reviewedMachine.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- `models i descent.trace` is a model for each context: the descent of
`Descent.lean`, with a false report of the sensor, a landing and a shutdown.
It satisfies the domain knowledge of the software, the result of VeriFast,
and the specification of the timing part. -/
theorem good_below (i : Interpretation Architecture.Sig (Trace Architecture.Sig)) :
    Holds (models i descent.trace Architecture.ctx) Architecture.ctx.stmts software.W ∧
      Models.satisfies (models i descent.trace FunctionPart.ctx) implementation.result ∧
      Holds (models i descent.trace TimingPart.ctx) TimingPart.ctx.stmts TimingPart.timing.solution.S := by
  obtain ⟨w, d, e, c, r, f, ps, tm⟩ := descent_spec
  refine ⟨?_, fun _ _ => ?_, ?_⟩
  · rw [models_architecture]
    exact (software_iff _).mpr ⟨w, d, e, c, r⟩
  · have proved : Certificate.proved vf = FunctionPart.reviewedMachine.solution.S := by decide
    change Holds _ FunctionPart.ctx.stmts (Certificate.proved vf)
    rw [proved, models_function]
    exact (function_lifted ⟨i, descent.trace⟩ _).mp
      ((filterMachine_iff _).mpr ((machineB_iff false _).mpr ⟨f, ps⟩))
  · rw [models_timing]
    exact (timing_lifted ⟨i, descent.trace⟩ _).mp ((timingP_iff _).mpr tm)

/-- The same model satisfies the domain knowledge of the system level. -/
theorem good_known (i : Interpretation Architecture.Sig (Trace Architecture.Sig)) :
    Holds (models i descent.trace ctx) ctx.stmts endToEnd.W := by
  have h := (good_below i).1
  rw [models_architecture] at h
  rw [models_system]
  exact (Architecture.lifted_iff _ _).mp (h.mono (by decide))

/-- **The development, with its implementation.** All that a person must review is reachable from this
object. The groups are in the order of the contexts: the system level, the
architecture level, the function part, the timing part. -/
def completed : CompletedDevelopment (.game) (Claim (.game)) J Cert endToEnd where
  nonvacuous := endToEnd_nonVacuous
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.cons [] (.cons [implementation]
    (.one [timingImplementation implementation.program])))
  consistent := by
    obtain ⟨known, tool, timing⟩ := good_below noInformal
    have none : ∀ {Γ : Context Temporal}, Holds (models noInformal descent.trace Γ) Γ.stmts ∅ :=
      (holds_empty _ _).mpr trivial
    exact ⟨_, agrees (models_agree _ _),
      ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool,
        fun I hI => by
          rw [List.mem_singleton.mp hI]; exact (timingImplementation_noTool _).result _,
        trivial⟩,
      good_known _,
      ⟨none.mono (by decide), known.mono (by decide), none.mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), (platform_models noInformal_silent _).mono (by decide),
        timing.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), none.mono (by decide),
        timing.mono (by decide), trivial⟩⟩

/-! # From the informal statements -/

/-- The development from the informal statements: `formalize`, and below it
the development of `endToEnd` with no change. -/
def informalDevelopment : Development (.game) informal :=
  .formalize informal endToEnd readings missionReadings development

def informalSolutions : informalDevelopment.Solutions := fun _ => solutions

/-- The evidence: a text for each reading, and below the rule the proofs in
Lean of `evidence`. -/
def informalEvidence : informalDevelopment.Evidence JInformal informalSolutions :=
  Development.Evidence.formalize (Evidence.all (fun c => .inr (accepted c)) _)
    (Development.Evidence.map (fun _ _ j => .inl j) development solutions evidence)

/-- The descent, with each sentence as its formula, satisfies the sentences
of `W`: each sentence is true, because its formula is true. -/
theorem told_descent : Holds (models asReadBelow descent.trace ctx) ctx.stmts informal.W := by
  have informalW : Keys.Same informal.W (readings.map Prod.fst) := by decide
  have read : Keys.Same endToEnd.W (readings.map Prod.snd) := by decide
  have known : ∀ p ∈ readings, p ∈ allReadings := by decide
  have formal := good_known asReadBelow
  rw [asReadBelow_system, holds_same _ _ read, holds_map] at formal
  rw [asReadBelow_system, holds_same _ _ informalW, holds_map]
  exact fun p hp => (asRead_reads p (known p hp) _).mpr (formal p hp)

/-- The sentences of `W` alone do not give the sentences of `R`: in the same
behavior as for the formulas, with each sentence as its formula. -/
theorem informal_nonVacuous : informal.NonVacuous (B := Trace Sig) :=
  ⟨⟨asRead, onSurface⟩,
    (holds_readings _ _ readings
      (fun p hp => asRead_reads p ((by decide : ∀ p ∈ readings, p ∈ allReadings) p hp) onSurface)
      (by decide) (by decide)).mpr ((world_iff _).mpr ⟨⟨onSurface_surface, fun _ h => Bool.noConfusion h.2,
      fun _ h => Bool.noConfusion h⟩, fun _ h => Bool.noConfusion h, rfl⟩),
    fun h => onSurface_not_requirements ((mission_iff _).mp
      ((holds_readings _ _ missionReadings
        (fun p hp => asRead_reads p ((by decide : ∀ p ∈ missionReadings, p ∈ allReadings) p hp) onSurface)
        (by decide) (by decide)).mp h))⟩

/-- **The development from the informal statements, with its
implementation.** -/
def informalCompleted : CompletedDevelopment (.game) (Claim (.game)) JInformal Cert informal where
  nonvacuous := informal_nonVacuous
  development := informalDevelopment
  solutions := informalSolutions
  evidence := informalEvidence
  implementations := .cons [] (.cons [] (.cons [implementation]
    (.one [timingImplementation implementation.program])))
  consistent := by
    obtain ⟨known, tool, timing⟩ := good_below asReadBelow
    have none : ∀ {Γ : Context Temporal}, Holds (models asReadBelow descent.trace Γ) Γ.stmts ∅ :=
      (holds_empty _ _).mpr trivial
    exact ⟨_, fun _ => ⟨⟨rfl, rfl⟩, agrees (models_agree _ _)⟩,
      ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool,
        fun I hI => by
          rw [List.mem_singleton.mp hI]; exact (timingImplementation_noTool _).result _,
        trivial⟩,
      told_descent,
      ⟨none.mono (by decide), known.mono (by decide), none.mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide),
        (platform_models asReadBelow_silent _).mono (by decide), timing.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), none.mono (by decide),
        timing.mono (by decide), trivial⟩⟩

end Reviewed

end LanderSteps
