import DarkCorners.Evidence
import Examples.LanderSteps.Model
import Examples.LanderSteps.Proofs
import Examples.LanderSteps.Architecture
import Examples.LanderSteps.Claims
import Examples.LanderSteps.Counterexamples
import Examples.LanderSteps.Descent
import Examples.LanderSteps.Generated

/-!
# The Lander with steps: the development

The problem of `Examples/LanderCalls`, with the game form of the consistency
check (`ConsistencyNotion.game`). One step of a behavior is one move of one
side. A call of a driver function is two steps: the software issues the
call, and the drivers return with `result`.
`Examples/LanderSteps/Architecture.lean` has the model.

The development has the rules of `Examples/LanderCalls`, and four contexts:
the system level, the architecture level, and one context for each part of
the software problem.

1. `refineNarrow`: the design, and the flight software as the machine. The
   drivers, the clock and the engines go to the environment of the software.
   The rule introduces the statements about them (`insideControl`).
2. `join`: the software problem has two parts for the same machine.
   - The function part: which calls, in which order. Its statements read
     `call` and `result`. They do not read `period`.
   - The timing part: the software issues one call at a time, and it is in
     `wait_period` again and again. Its statements read `period`.
3. `project`, one time for each part: from the part at the architecture
   level to the same problem in the context of the part.
4. Two open problems, one for each part, each in its context.

## The obligations in the game form

| Rule | Obligation | Who must have a strategy |
|---|---|---|
| `refineNarrow` | `knowledge_receptive` | the lander, the legs and the radar: for the domain knowledge of the system level |
| `refineNarrow` | `inside_realizable` | the drivers, the clock and the engines: for the statements about them |
| `join` | `join_consistent` | the software: for the two specifications. Its environment: for the domain knowledge of the software |
| leaf | `function_part_consistent`, `timing_part_consistent` | the software: for the specification of the part. Its environment: for the domain knowledge of the part |

Each strategy is a program: `softProgram` and `serveProgram` in
`Examples/LanderSteps/Programs.lean`.

## The implementation

`vf/filter.c` implements the function part. VeriFast proved it against the
header `vf/gen_filter.h`, which `Examples/LanderSteps/Gen.lean` makes from
the statements of the function part: `requires` is the step of the call, and
`ensures` is the step of the return, with `result`. `vf` is the certificate.
The timing part has no implementation.

`final` is the end-to-end claim. Its hypotheses are the result of VeriFast,
the platform statements, the statements about the drivers, the engines and
the clock, and the specification of the timing part.

Theorems about the model:

| theorem | says |
|---|---|
| `Architecture.descent_story` | the behavior that shows "not empty" is a descent: a false report of the sensor above 40 m with no shutdown, a landing, and then the shutdown. |
| `Architecture.latch_not_adequate` | with the reviewed `W`, the latching design shuts the engines down above the surface. The timing part does not help. |
| `Architecture.filter_needs_pass_short` | without `Function.pass_short` the filtering design is not adequate: a pass with two calls of `read_sensor` has its reads in different periods. |
| `Architecture.filter_needs_timing` | the function part of the filtering design alone is not adequate: a software that issues no call satisfies it. |
| `Architecture.stutterFree` | each new statement passes the check for steps. |
| `function_has_no_period` | the context of the function part has no `period`. |
| `timing_reads_no_result` | the context of the timing part has no `result`, no `sensor` and no `low`. |
| `software_does_not_see` | the software does not see `sensor`, `low` and `cutoff`. It sees `result`. |
-/

open DarkCorners

namespace LanderSteps

open Architecture
open Lander (noInformal)

/-! # The four contexts -/

/-- Two contexts with a different number of phenomena are different. -/
theorem ne_of_card {Γ Γ' : Context Temporal}
    (h : Fintype.card Γ.signature.Phenomenon ≠ Fintype.card Γ'.signature.Phenomenon) : Γ ≠ Γ' :=
  fun e => h (congrArg (fun Γ : Context Temporal => Fintype.card Γ.signature.Phenomenon) e)

/-- Two contexts with interfaces of different sizes are different. -/
theorem ne_of_interfaces {Γ Γ' : Context Temporal}
    (h : (Γ.diagram.interfaces.map fun I => I.domains.card) ≠
      Γ'.diagram.interfaces.map fun I => I.domains.card) : Γ ≠ Γ' :=
  fun e => h (congrArg
    (fun Γ : Context Temporal => Γ.diagram.interfaces.map fun I => I.domains.card) e)

theorem differ : LanderSteps.ctx ≠ Architecture.ctx := ne_of_card (by decide)

/-- The models of the four contexts agree: an informal statement means the
same, and each context sees the behavior of the architecture level. -/
structure Agree (M : ∀ Γ : Context Temporal, Γ.Model Trace) : Prop where
  words : Interpretation.Along refinement.hom (M ctx).interpretation
    (M Architecture.ctx).interpretation
  finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior
  functionWords : Interpretation.Along FunctionPart.refinement.hom
    (M FunctionPart.ctx).interpretation (M Architecture.ctx).interpretation
  functionView : Restrict.restrict FunctionPart.refinement.hom (M Architecture.ctx).behavior =
    (M FunctionPart.ctx).behavior
  timingWords : Interpretation.Along TimingPart.refinement.hom
    (M TimingPart.ctx).interpretation (M Architecture.ctx).interpretation
  timingView : Restrict.restrict TimingPart.refinement.hom (M Architecture.ctx).behavior =
    (M TimingPart.ctx).behavior

/-- A model for each context, from a behavior of the architecture level. Each
other context has what it sees of that behavior. -/
noncomputable def models (b : Trace Architecture.Sig) : ∀ Γ : Context Temporal, Γ.Model Trace :=
  open Classical in
  Function.update
    (Function.update (refinement.models ⟨noInformal, b⟩) FunctionPart.ctx
      ⟨noInformal.restrict FunctionPart.refinement.hom, functionView b⟩)
    TimingPart.ctx ⟨noInformal.restrict TimingPart.refinement.hom, timingView b⟩

theorem models_timing (b : Trace Architecture.Sig) : models b TimingPart.ctx =
    ⟨noInformal.restrict TimingPart.refinement.hom, timingView b⟩ :=
  open Classical in Function.update_self ..

theorem models_function (b : Trace Architecture.Sig) : models b FunctionPart.ctx =
    ⟨noInformal.restrict FunctionPart.refinement.hom, functionView b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_interfaces (by decide)) ..).trans (Function.update_self ..)

theorem models_architecture (b : Trace Architecture.Sig) :
    models b Architecture.ctx = ⟨noInformal, b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_card (by decide)) ..).trans
    ((Function.update_of_ne (ne_of_card (by decide)) ..).trans (refinement.models_lower differ _))

theorem models_system (b : Trace Architecture.Sig) : models b ctx =
    ⟨noInformal.restrict refinement.hom, system b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_card (by decide)) ..).trans
    ((Function.update_of_ne (ne_of_card (by decide)) ..).trans (refinement.models_upper _))

theorem models_agree (b : Trace Architecture.Sig) : Agree (models b) where
  words := by rw [models_system, models_architecture]; exact Interpretation.restrict_along _ _
  finer := by rw [models_system, models_architecture]
  functionWords := by
    rw [models_function, models_architecture]; exact Interpretation.restrict_along _ _
  functionView := by rw [models_function, models_architecture]
  timingWords := by
    rw [models_timing, models_architecture]; exact Interpretation.restrict_along _ _
  timingView := by rw [models_timing, models_architecture]

/-! # The development -/

/-- The two parts, each as an open problem in its own context. The rule
`project` goes from the part at the architecture level to it. -/
def open_ : ∀ j, Development (.game) (parts j) :=
  Fin.both
    (.project FunctionPart.refinement (.leaf FunctionPart.reviewed function_part_nonVacuous))
    (.project TimingPart.refinement (.leaf TimingPart.timing timing_part_nonVacuous))

/-- The development of `software`: the join of the two parts. -/
def joined : Development (.game) software :=
  .join software parts "software" open_

def joined.solutions : joined.Solutions :=
  Fin.both (α := fun j => (open_ j).Solutions)
    (fun _ => FunctionPart.reviewed.solution) (fun _ => TimingPart.timing.solution)

def development : Development (.game) endToEnd :=
  .refineNarrow refinement endToEnd design joined

def solutions : development.Solutions := fun _ => joined.solutions

/-- The evidence: a proof in Lean for each obligation. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.refineNarrow
    (ByProof.ofAdequate design_adequate)
    ⟨knowledge_receptive⟩
    ⟨inside_realizable⟩
    (Development.Evidence.join (s := joined.solutions)
      (ByProof.ofAdequate join_adequate)
      ⟨join_consistent⟩
      (Fin.both (α := fun j => (open_ j).Evidence J (joined.solutions j))
        (Development.Evidence.project
          (Development.Evidence.leaf (P := FunctionPart.reviewed)
            (S := FunctionPart.reviewed.solution)
            (ByProof.ofAdequate function_part_adequate)
            ⟨function_part_consistent⟩))
        (Development.Evidence.project
          (Development.Evidence.leaf (P := TimingPart.timing) (S := TimingPart.timing.solution)
            (ByProof.ofAdequate timing_part_adequate)
            ⟨timing_part_consistent⟩))))

/-- Models that agree, agree along each link of the development. The join
does not change the context. -/
theorem agrees {M : ∀ Γ : Context Temporal, Γ.Model Trace} (a : Agree M) :
    development.Agrees M :=
  fun _ => ⟨⟨a.words, a.finer⟩, Fin.both
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.functionWords, a.functionView⟩, trivial⟩⟩
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.timingWords, a.timingView⟩, trivial⟩⟩⟩

/-- The platform `M`: what VeriFast assumed about what the program runs on.
It is in the context of the function part. -/
abbrev platform : Finset FunctionPart.K :=
  {↑Tool.harness, ↑Tool.c_semantics}

/-- The platform statements are informal. In `models` each one is true. -/
theorem platform_models (b : Trace Architecture.Sig) :
    Holds (models b FunctionPart.ctx) FunctionPart.stmts platform := by
  rw [models_function]
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl <;> exact ⟨_, (Behavior.equiv _).refl _, trivial⟩

/-- The result of a tool about the program of the function part. -/
abbrev FunctionTrust : Type := ToolResult FunctionPart.ctx Cert

/-- The certificate of VeriFast for `filter.c`. The function part is in the
contracts of the calls: the tool proved the precondition of each driver
function at each call. A person wrote this value, as the reading
of the result of the tool. No reading says what a driver function returns:
that is a statement about the drivers (`Drivers.returns_sensor`,
`Drivers.returns_low`), not a platform statement. -/
def vf : Cert FunctionPart.K where
  entry_proved := [⟨"flight_software", [], []⟩]
  extern_assumed := [
    ⟨"below_40m", [Function.pass_short], []⟩,
    ⟨"engine_cutoff", [Function.filter_cut_needs_reading, Function.pass_short], []⟩,
    ⟨"read_sensor", [Function.pass_short], []⟩,
    ⟨"wait_period", [Function.filter_pass_complete], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on filter.c with gen_filter.h: 0 errors found (6 statements verified)"

/-- **The certificate is the one that the generator made** from the manifest
and the result of VeriFast (`vf/verify.sh`). -/
theorem vf_generated : vf = Generated.filter := by
  decide

/-- `M, P ⊢ S` for the function part: `filter.c` on the platform implements
it. The timing part has no implementation. -/
def implementation : Implementation FunctionPart.ctx Cert where
  program := "Examples/LanderSteps/vf/filter.c"
  specification := FunctionPart.reviewed.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- `models descent.trace` is a model for each context: the descent of
`Descent.lean`, with a false report of the sensor, a landing and a shutdown.
It satisfies the domain
knowledge of the software, the result of VeriFast, and the specification of
the timing part. -/
theorem good_below :
    Holds (models descent.trace Architecture.ctx) Architecture.stmts software.W ∧
      Models.satisfies (models descent.trace FunctionPart.ctx) implementation.result ∧
      Holds (models descent.trace TimingPart.ctx) TimingPart.stmts TimingPart.timing.solution.S := by
  obtain ⟨w, d, e, c, r, f, ps, tm⟩ := descent_spec
  refine ⟨?_, fun _ _ => ?_, ?_⟩
  · rw [models_architecture]
    exact (software_iff _).mpr ⟨w, d, e, c, r⟩
  · have proved : Certificate.proved vf = FunctionPart.reviewed.solution.S := by decide
    change Holds _ FunctionPart.stmts (Certificate.proved vf)
    rw [proved, models_function]
    exact (function_lifted ⟨noInformal, descent.trace⟩ _).mp ((filter_iff _).mpr ⟨f, ps⟩)
  · rw [models_timing]
    exact (timing_lifted ⟨noInformal, descent.trace⟩ _).mp ((timingP_iff _).mpr tm)

/-- The same model satisfies the domain knowledge of the system level. -/
theorem good_known : Holds (models descent.trace ctx) stmts endToEnd.W := by
  have h := good_below.1
  rw [models_architecture] at h
  rw [models_system]
  exact (Architecture.lifted_iff _ _).mp (h.mono (by decide))

/-- **The development, with its implementation.** All that a person must review is reachable from this
object. The groups are in the order of the contexts: the system level, the
architecture level, the function part, the timing part. -/
def completed : CompletedDevelopment (.game) (Claim (.game)) J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.cons [] (.cons [implementation] (.one [])))
  consistent := by
    obtain ⟨known, tool, timing⟩ := good_below
    have none : ∀ {Γ : Context Temporal}, Holds (models descent.trace Γ) Γ.stmts ∅ :=
      (holds_empty _ _).mpr trivial
    exact ⟨_, agrees (models_agree _),
      ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, nofun, trivial⟩,
      good_known,
      ⟨none.mono (by decide), known.mono (by decide), none.mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), (platform_models _).mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), none.mono (by decide),
        timing.mono (by decide), trivial⟩⟩

/-! ## What follows from the development -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- The specifications of the open problems: the function part and the
timing part, each in its context. -/
theorem completed_specification : completed.specification =
    .cons ∅ (.cons ∅ (.cons FunctionPart.reviewed.solution.S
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

/-- The platform of the completed development is `platform`, in the context
of the function part. -/
theorem completed_platform : completed.platform =
    .cons ∅ (.cons ∅ (.cons platform (.one ∅))) :=
  rfl

/-- **The timing part has no implementation.** VeriFast does not prove it:
its specification stays a hypothesis of the end-to-end claim. -/
theorem completed_unimplemented : completed.unimplemented =
    .cons ∅ (.cons ∅ (.cons ∅ (.one TimingPart.timing.solution.S))) := by
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each context, and they agree (`agree`).

- In the context of the function part: the result of VeriFast (`tool`) and
  the platform statements (`hM`).
- At the architecture level: the statements about the drivers, the engines
  and the clock (`inside`).
- In the context of the timing part: its specification (`timing`).

Then at the system level the domain knowledge gives the requirements of the
mission.

`timing` is a hypothesis because no tool proved it. No statement of the
function part and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Temporal, Γ.Model Trace) (agree : Agree M)
    (inside : Holds (M Architecture.ctx) Architecture.stmts insideControl)
    (tool : Models.satisfies (M FunctionPart.ctx) (⟨vf⟩ : FunctionTrust))
    (hM : Holds (M FunctionPart.ctx) FunctionPart.stmts platform)
    (timing : Holds (M TimingPart.ctx) TimingPart.stmts TimingPart.timing.solution.S)
    (hW : Holds (M ctx) stmts endToEnd.W) :
    Holds (M ctx) stmts endToEnd.R := by
  have none : ∀ {Γ : Context Temporal}, Holds (M Γ) Γ.stmts ∅ :=
    (holds_empty _ _).mpr trivial
  exact completed.sound M (agrees agree)
    (by rw [trusted]; exact ⟨nofun, nofun, nofun, nofun, trivial⟩)
    ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, nofun, trivial⟩
    (by rw [completed_platform]; exact ⟨none, none, hM, none, trivial⟩)
    hW
    (by rw [completed_introduced]; exact ⟨none, inside, none, none, trivial⟩)
    (by rw [completed_unimplemented]; exact ⟨none, none, none, timing, trivial⟩)

/-- info: 'LanderSteps.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

/-! # What a part cannot say, and what the software sees -/

/-- **The function part cannot speak of time.** Its context has no
phenomenon that is `period` at this level. So no statement of the function
part reads `period`. -/
theorem function_has_no_period :
    (∀ p : FunctionPart.Phen, FunctionPart.diagramRefinement.hom.map p ≠ Architecture.period) ∧
      ∀ k : FunctionPart.K,
        Architecture.period ∉ (Scope.scope (Architecture.stmts (FunctionPart.refinement.key k)) :
          PhenSet Architecture.Sig) := by
  decide

/-- **The timing part cannot read a value.** Its context has no phenomenon
that is `result`, `sensor` or `low` at this level. -/
theorem timing_reads_no_result :
    ∀ p : TimingPart.Phen, TimingPart.diagramRefinement.hom.map p ≠ result ∧
      TimingPart.diagramRefinement.hom.map p ≠ Architecture.sensor ∧
        TimingPart.diagramRefinement.hom.map p ≠ Architecture.low := by
  decide

/-- **The software sees `result`. It does not see `sensor`, `low` and
`cutoff`.** The drivers control `result`, and they are in the environment of
the software. -/
theorem software_does_not_see :
    software.machine = {.software} ∧
      Architecture.diagram.classOf software.machine result = .ev ∧
      Architecture.diagram.classOf software.machine Architecture.sensor = .eh ∧
      Architecture.diagram.classOf software.machine Architecture.low = .eh ∧
      Architecture.diagram.classOf software.machine Architecture.cutoff = .eh := by
  decide

end LanderSteps
