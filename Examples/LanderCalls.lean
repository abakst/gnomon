import DarkCorners.Evidence
import Examples.LanderCalls.Model
import Examples.LanderCalls.Proofs
import Examples.LanderCalls.Architecture
import Examples.LanderCalls.ArchitectureProofs

/-!
# The Lander with calls: the developments

The same problem as `Examples/Lander`, with the software as a sequence of
calls. `Examples/LanderCalls/Architecture.lean` has the model.

Each development has three rules:

1. `refineNarrow`: the design, and the flight software as the machine. It
   introduces the statements about the engines and the clock
   (`insideControl`). The reviewed development introduces one more:
   `World.slow_descent`.
2. `join`: the software problem has two parts for the same machine.
   - The function part: the order of the calls. Its statements do not read
     `tick`. `latch.c` or `filter.c` implements it, and VeriFast proves it.
   - The timing part: `wait_period` at each tick. It has no implementation.
3. Two open problems, one for each part.

The obligations of `join`: the designed behaviors of the parts give the
design (obligation 1), and one software can satisfy the two specifications
(obligation 2). The proof of obligation 2 uses `Clock.room`.

`final` is the end-to-end claim. The specification of the timing part is a
hypothesis of it (`completed_unimplemented`): no tool proved it.

Theorems about the model, in `Examples/LanderCalls/ArchitectureProofs.lean`:

| theorem | says |
|---|---|
| `latch_reviewed_not_adequate` | with the reviewed `W`, the latching design shuts the engines down above the surface. The timing part does not help. |
| `filter_needs_timing` | the function part of the filtering design alone is not adequate: a late pass has the two reads in different periods. |
| `run_seen_stays`, `run_seen_forgets` | the latch keeps a report of any age. The filter forgets it at `wait_period`. |
| `world_waits_not_consistent` | "the world waits for the software" passes the scope check, and relative consistency refuses it. |
-/

open DarkCorners

namespace LanderCalls

open Architecture
open Lander (noInformal)

/-- The two contexts are different: this level has more domains. -/
theorem differ : LanderCalls.ctx ≠ Architecture.ctx := fun h =>
  absurd (congrArg (fun Γ : Context Temporal => Fintype.card Γ.diagram.Dom) h) (by decide)

namespace Naive

/-- The open problems: the two parts of `software`. -/
def open_ : ∀ j, Development Trace (parts j) :=
  Fin.both (.leaf function naive_function_nonVacuous) (.leaf timing timing_nonVacuous)

/-- The development of `software`: the join of the two parts. -/
def joined : Development Trace software :=
  .join software parts "naive_software" open_

def joined.solutions : joined.Solutions :=
  Fin.both (α := fun j => (open_ j).Solutions) function.solution timing.solution

def development : Development Trace endToEnd :=
  .refineNarrow refinement endToEnd design joined

def solutions : development.Solutions := fun _ => joined.solutions

def evidence : development.Evidence J solutions :=
  Development.Evidence.refineNarrow
    (ByProof.ofAdequate naive_design_adequate)
    ⟨naive_design_envFeasible⟩
    ⟨naive_canSatisfy⟩
    (Development.Evidence.join (s := joined.solutions)
      (ByProof.ofAdequate naive_join_adequate)
      ⟨naive_join_consistent⟩
      (Fin.both (α := fun j => (open_ j).Evidence J (joined.solutions j))
        (Development.Evidence.leaf (P := function) (S := function.solution)
          (ByProof.ofAdequate (self_adequate (by decide)))
          ⟨naive_function_relativelyConsistent⟩)
        (Development.Evidence.leaf (P := timing) (S := timing.solution)
          (ByProof.ofAdequate timing_adequate)
          ⟨timing_relativelyConsistent⟩)))

/-- Models that agree along the refinement agree along each link of the
development: the join does not change the context. -/
theorem agrees (M : ∀ Γ : Context Temporal, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior) :
    development.Agrees M :=
  fun _ => ⟨⟨words, finer⟩, Fin.both ⟨⟨rfl, rfl⟩, trivial⟩ ⟨⟨rfl, rfl⟩, trivial⟩⟩

/-- The platform `M`: what VeriFast assumed about what the program runs
on. -/
abbrev platform : Finset Architecture.K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- The certificate of VeriFast for `latch.c`. The function part is in the
contracts of the calls: the tool proved the precondition of `engine_cutoff`
and of `wait_period` at each call. A person wrote this value. -/
def vf : Cert Architecture.K where
  entry_proved := [⟨"main", [], []⟩]
  extern_assumed := [
    ⟨"wait_period", [Function.latch_pass_complete], []⟩,
    ⟨"read_sensor", [], [Tool.drivers]⟩,
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [Function.latch_cut_needs_reading], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on latch.c, with the contracts of the four calls"

/-- `M, P ⊢ S` for the function part: `latch.c` on the platform implements
it. The timing part has no implementation. -/
def implementation : Implementation Architecture.ctx Cert where
  program := "Examples/LanderCalls/vf/latch.c"
  specification := function.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- A model for each level: the calm descent, with a software of the latching design. -/
noncomputable def good : ∀ Γ : Context Temporal, Γ.Model Trace :=
  refinement.models ⟨noInformal, calm⟩

theorem good_architecture : good Architecture.ctx = ⟨noInformal, calm⟩ :=
  refinement.models_lower differ _

/-- This model satisfies the domain knowledge of the software, the result of
VeriFast, the platform and the specification of the timing part. -/
theorem good_below :
    Holds (good Architecture.ctx) Architecture.stmts software.W ∧
      Models.satisfies (good Architecture.ctx) implementation.result ∧
        Holds (good Architecture.ctx) Architecture.stmts platform ∧
          Holds (good Architecture.ctx) Architecture.stmts timing.solution.S := by
  obtain ⟨hf, hw⟩ := machine_spec true calmWorld (clock_world _ _ _ _ _)
  rw [good_architecture]
  refine ⟨?_, fun _ _ => ?_, ?_, (waits_iff _).mpr hw⟩
  · exact (compose_holds (by decide) (calmWorld_holds noInformal) _).mono (by decide)
  · have proved : Certificate.proved vf = function.solution.S := by decide
    change Holds _ Architecture.stmts (Certificate.proved vf)
    rw [proved]
    exact (latch_iff _).mpr hf
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> trivial

/-- This model satisfies the domain knowledge of the system level. -/
theorem good_known : Holds (good ctx) stmts endToEnd.W := by
  have h := good_below.1
  rw [good_architecture] at h
  unfold good
  rw [refinement.models_upper]
  exact (lifted_iff _ _).mp (h.mono (by decide))

/-- **The naive development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment Trace Claim J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.one [implementation])
  consistent := by
    obtain ⟨known, tool, platform, waits⟩ := good_below
    exact ⟨_, agrees _ (refinement.models_agree differ _).1 (refinement.models_agree differ _).2,
      ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩,
      good_known,
      .second (known.mono (by decide)), .second (platform.mono (by decide)),
      .second (waits.mono (by decide))⟩

/-! ## What follows from the development -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- The specifications of the open problems: the function part and the
timing part. -/
theorem completed_specification : completed.specification =
    .cons ∅ (.one (function.solution.S ∪ timing.solution.S)) := by
  rfl

/-- What a person must accept about the inside of the descent control: the
statements about the engines and the clock.
The rule `refineNarrow` introduced them. -/
theorem completed_introduced : completed.introduced = .cons ∅ (.one (insideControl)) := by
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .cons ∅ (.one ∅) :=
  rfl

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = .cons ∅ (.one platform) :=
  rfl

/-- **The timing part has no implementation.** VeriFast does not prove it:
its statement stays a hypothesis of the end-to-end claim. -/
theorem completed_unimplemented :
    completed.unimplemented = .cons ∅ (.one {↑Timing.waits_at_tick}) := by
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each level, and the two levels agree (`words`, `finer`). At the architecture
level: the result of VeriFast, the platform statements, the statements about
the engines and the clock, and the
specification of the timing part (`timing`). Then at the system level the
domain knowledge about the lander gives the requirements of the mission.

`timing` is a hypothesis because no tool proved it. No statement of the
function part and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Temporal, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior)
    (tool : Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust))
    (hM : Holds (M Architecture.ctx) Architecture.stmts platform)
    (inside : Holds (M Architecture.ctx) Architecture.stmts insideControl)
    (timing : Holds (M Architecture.ctx) Architecture.stmts {↑Timing.waits_at_tick})
    (hW : Holds (M ctx) stmts endToEnd.W) :
    Holds (M ctx) stmts endToEnd.R :=
  completed.sound M (agrees M words finer)
    (by rw [trusted]; exact ⟨nofun, nofun, trivial⟩)
    ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩
    (by rw [completed_platform]; exact .second hM)
    hW
    (by rw [completed_introduced]; exact .second (inside))
    (by rw [completed_unimplemented]; exact .second timing)

/-- info: 'LanderCalls.Naive.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Naive

namespace Reviewed

/-- The open problems: the two parts of `software`. -/
def open_ : ∀ j, Development Trace (parts j) :=
  Fin.both (.leaf function reviewed_function_nonVacuous) (.leaf timing timing_nonVacuous)

/-- The development of `software`: the join of the two parts. -/
def joined : Development Trace software :=
  .join software parts "reviewed_software" open_

def joined.solutions : joined.Solutions :=
  Fin.both (α := fun j => (open_ j).Solutions) function.solution timing.solution

def development : Development Trace endToEnd :=
  .refineNarrow refinement endToEnd design joined

def solutions : development.Solutions := fun _ => joined.solutions

def evidence : development.Evidence J solutions :=
  Development.Evidence.refineNarrow
    (ByProof.ofAdequate reviewed_design_adequate)
    ⟨reviewed_design_envFeasible⟩
    ⟨reviewed_canSatisfy⟩
    (Development.Evidence.join (s := joined.solutions)
      (ByProof.ofAdequate reviewed_join_adequate)
      ⟨reviewed_join_consistent⟩
      (Fin.both (α := fun j => (open_ j).Evidence J (joined.solutions j))
        (Development.Evidence.leaf (P := function) (S := function.solution)
          (ByProof.ofAdequate (self_adequate (by decide)))
          ⟨reviewed_function_relativelyConsistent⟩)
        (Development.Evidence.leaf (P := timing) (S := timing.solution)
          (ByProof.ofAdequate timing_adequate)
          ⟨timing_relativelyConsistent⟩)))

/-- Models that agree along the refinement agree along each link of the
development: the join does not change the context. -/
theorem agrees (M : ∀ Γ : Context Temporal, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior) :
    development.Agrees M :=
  fun _ => ⟨⟨words, finer⟩, Fin.both ⟨⟨rfl, rfl⟩, trivial⟩ ⟨⟨rfl, rfl⟩, trivial⟩⟩

/-- The platform `M`: what VeriFast assumed about what the program runs
on. -/
abbrev platform : Finset Architecture.K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- The certificate of VeriFast for `filter.c`. The function part is in the
contracts of the calls: the tool proved the precondition of `engine_cutoff`
and of `wait_period` at each call. A person wrote this value. -/
def vf : Cert Architecture.K where
  entry_proved := [⟨"main", [], []⟩]
  extern_assumed := [
    ⟨"wait_period", [Function.filter_pass_complete], []⟩,
    ⟨"read_sensor", [], [Tool.drivers]⟩,
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [Function.filter_cut_needs_reading], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on filter.c, with the contracts of the four calls"

/-- `M, P ⊢ S` for the function part: `filter.c` on the platform implements
it. The timing part has no implementation. -/
def implementation : Implementation Architecture.ctx Cert where
  program := "Examples/LanderCalls/vf/filter.c"
  specification := function.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- A model for each level: the descent with the false report, with a software of the filtering design. -/
noncomputable def good : ∀ Γ : Context Temporal, Γ.Model Trace :=
  refinement.models ⟨noInformal, descent⟩

theorem good_architecture : good Architecture.ctx = ⟨noInformal, descent⟩ :=
  refinement.models_lower differ _

/-- This model satisfies the domain knowledge of the software, the result of
VeriFast, the platform and the specification of the timing part. -/
theorem good_below :
    Holds (good Architecture.ctx) Architecture.stmts software.W ∧
      Models.satisfies (good Architecture.ctx) implementation.result ∧
        Holds (good Architecture.ctx) Architecture.stmts platform ∧
          Holds (good Architecture.ctx) Architecture.stmts timing.solution.S := by
  obtain ⟨hf, hw⟩ := machine_spec false lossWorld (clock_world _ _ _ _ _)
  rw [good_architecture]
  refine ⟨?_, fun _ _ => ?_, ?_, (waits_iff _).mpr hw⟩
  · exact (compose_holds (by decide) (lossWorld_holds noInformal) _).mono (by decide)
  · have proved : Certificate.proved vf = function.solution.S := by decide
    change Holds _ Architecture.stmts (Certificate.proved vf)
    rw [proved]
    exact (filter_iff _).mpr hf
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> trivial

/-- This model satisfies the domain knowledge of the system level. -/
theorem good_known : Holds (good ctx) stmts endToEnd.W := by
  have h := good_below.1
  rw [good_architecture] at h
  unfold good
  rw [refinement.models_upper]
  exact (lifted_iff _ _).mp (h.mono (by decide))

/-- **The reviewed development, with its implementation.** All that a person
must review is reachable from this object. -/
def completed : CompletedDevelopment Trace Claim J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.one [implementation])
  consistent := by
    obtain ⟨known, tool, platform, waits⟩ := good_below
    exact ⟨_, agrees _ (refinement.models_agree differ _).1 (refinement.models_agree differ _).2,
      ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩,
      good_known,
      .second (known.mono (by decide)), .second (platform.mono (by decide)),
      .second (waits.mono (by decide))⟩

/-! ## What follows from the development -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- The specifications of the open problems: the function part and the
timing part. -/
theorem completed_specification : completed.specification =
    .cons ∅ (.one (function.solution.S ∪ timing.solution.S)) := by
  rfl

/-- What a person must accept about the inside of the descent control: the
statements about the engines and the clock, the statement about the rate of descent.
The rule `refineNarrow` introduced them. -/
theorem completed_introduced : completed.introduced = .cons ∅ (.one (insideControl ∪ {↑World.slow_descent})) := by
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .cons ∅ (.one ∅) :=
  rfl

/-- The platform of the completed development is `platform`. -/
theorem completed_platform : completed.platform = .cons ∅ (.one platform) :=
  rfl

/-- **The timing part has no implementation.** VeriFast does not prove it:
its statement stays a hypothesis of the end-to-end claim. -/
theorem completed_unimplemented :
    completed.unimplemented = .cons ∅ (.one {↑Timing.waits_at_tick}) := by
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each level, and the two levels agree (`words`, `finer`). At the architecture
level: the result of VeriFast, the platform statements, the statements about
the engines and the clock, the statement about the rate of descent, and the
specification of the timing part (`timing`). Then at the system level the
domain knowledge about the lander gives the requirements of the mission.

`timing` is a hypothesis because no tool proved it. No statement of the
function part and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Temporal, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior)
    (tool : Models.satisfies (M Architecture.ctx) (⟨vf⟩ : Trust))
    (hM : Holds (M Architecture.ctx) Architecture.stmts platform)
    (inside : Holds (M Architecture.ctx) Architecture.stmts insideControl)
    (slow : Holds (M Architecture.ctx) Architecture.stmts {↑World.slow_descent})
    (timing : Holds (M Architecture.ctx) Architecture.stmts {↑Timing.waits_at_tick})
    (hW : Holds (M ctx) stmts endToEnd.W) :
    Holds (M ctx) stmts endToEnd.R :=
  completed.sound M (agrees M words finer)
    (by rw [trusted]; exact ⟨nofun, nofun, trivial⟩)
    ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩
    (by rw [completed_platform]; exact .second hM)
    hW
    (by rw [completed_introduced]; exact .second ((holds_union _ _ _ _).mpr ⟨inside, slow⟩))
    (by rw [completed_unimplemented]; exact .second timing)

/-- info: 'LanderCalls.Reviewed.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Reviewed

/-! # What the review changed -/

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

/-- The filtering design needs one more statement about the world against
the tick: the radar does not sense 40 m in the period of a deployment. -/
theorem introduced_added : Reviewed.software.W \
    (Naive.software.W ∪ Reviewed.endToEnd.W.map refinement.key) = {↑World.slow_descent} := by
  decide

/-- The platform is the same. -/
theorem platform_same : Naive.platform = Reviewed.platform := rfl

/-- The timing part is the same problem in the two developments. -/
theorem timing_same : Naive.parts 1 = Reviewed.parts 1 := rfl

/-- The two implementations trust a different result of VeriFast each. -/
theorem tool_results_differ :
    Naive.implementation.result ≠ Reviewed.implementation.result := by
  decide

end LanderCalls
