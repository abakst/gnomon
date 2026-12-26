import DarkCorners.Evidence
import Examples.LanderSteps.Model
import Examples.LanderSteps.Proofs
import Examples.LanderSteps.Architecture
import Examples.LanderSteps.Claims
import Examples.LanderSteps.Counterexamples
import Examples.LanderSteps.Descent
import Examples.LanderSteps.Calm
import Examples.LanderSteps.Generated

/-!
# The Lander with steps: the developments

The file has two developments of the same requirements
(`Examples/LanderSteps/Model.lean`): the reviewed one (`completed`, `final`)
and the naive one (`Naive.completed`, `Naive.final`). Each one also has a
form that starts from the informal statements. The text below describes the
reviewed development. The naive development has the same form, with the
naive domain knowledge, the latching design and `vf/latch.c`.

The problem of `Examples/LanderSteps/Model.lean`, with the game form of the
consistency check (`ConsistencyNotion.game`). One step of a behavior is one move of one
side. The program has two entry functions: the platform calls `init` one
time, and then `step` when each period ends. A call of a driver function is
two steps: the software issues the call, and the drivers return with
`result`. The return of an entry function is one step of the software.
`Examples/LanderSteps/Architecture.lean` has the model.

The development has four rules and four contexts:
the system level, the architecture level, and one context for each part of
the software problem.

1. `refineNarrow`: the design, and the flight software as the machine. The
   drivers, the clock and the engines go to the environment of the software.
   The rule introduces the statements about them (`insideControl`).
2. `join`: the software problem has two parts for the same machine.
   - The function part: which calls, in which order, and when an entry
     function returns. Its statements read `call` and `result`. They do not
     read `period`.
   - The timing part: the software issues one call at a time, and each
     entry function returns. Its statements read `period`.
3. `project`, one time for each part: from the part at the architecture
   level to the same problem in the context of the part.
4. `narrow`, for the function part, with no domain removed: from the
   function part to the machine problem. The machine problem has the
   statements of the function part as its requirements. Its specification
   is one statement: the program follows the machine
   (`Function.filter_machine`). A person wrote the machine
   (`Architecture.machine`).
5. Two open problems: the machine problem and the timing part, each in its
   context.

**The machine implements the specification.** The adequacy claim of the
machine problem is `functionMachine_part_adequate`: a behavior that follows
the machine satisfies the statements of the function part
(`Architecture.machineB_iff`). It is evidence of the development: `final`
needs it.

## The obligations in the game form

| Rule | Obligation | Who must have a strategy |
|---|---|---|
| `refineNarrow` | `knowledge_side` | the lander, the legs and the radar: for the domain knowledge of the system level. Also: some play satisfies it (`knowledge_play`) |
| `refineNarrow` | `inside_realizable` | the drivers, the clock and the engines: for the statements about them |
| `join` | `join_consistent` | the software: for the two specifications. Its environment: for the domain knowledge of the software |
| `narrow` | `functionMachine_part_side`, `functionMachine_goal_side` | no domain moved: each strategy wins. The environment of the function part: for its domain knowledge |
| leaf | `functionMachine_part_consistent`, `timing_part_consistent` | the software: for the machine statement, and for the specification of the timing part. Its environment: for the domain knowledge of the part |

Each strategy is a program: `softProgram` and `serveProgram` in
`Examples/LanderSteps/Programs.lean`.

## The implementation

`vf/filter.c` implements the machine statement. VeriFast proved it against
the header `vf/gen_filter.h`, which has the contracts of the machine. For a
driver function, `requires` is
the step of the call, and `ensures` is the step of the return, with
`result`. For an entry function (`init`, `step`), `ensures` is the step of
its return, and the caller establishes `requires`. `vf` is the certificate.
The timing part has two statements, and no tool proves them:

- `Timing.legal_caller` (the software issues no call and no return while a
  call is pending or no entry function is open) is a platform statement: a sequential C program on a platform
  that runs one call at a time satisfies it. `timingImplementation` says
  so, with no tool and no trusted result.
- `Timing.passes_recur` (each entry function returns) has no program. The
  header asks VeriFast for no proof of termination.

`final` is the end-to-end claim. Its hypotheses are the result of VeriFast,
the platform statements of the two parts, the statements about the drivers,
the engines and the clock, and `Timing.passes_recur`. Each one is a value of
the completed development: `completed_toolResults`, `completed_platform`,
`completed_introduced`, `completed_unimplemented`.

## From the informal statements

`informalCompleted` is the same development with one more rule above it:
`formalize`, from the problem in sentences (`informal`) to `endToEnd`. Its
obligations are ten readings, one for each sentence of `W` and of `R`. A
person accepts them; no proof gives them. `informal_final` is the end-to-end
claim about the sentences, with the readings as a hypothesis.

## What the review changed

`review_removed`, `review_added`, `same_requirements`, `same_inside`,
`tool_results_differ`: the two developments differ in four statements of
`W`, in the design, and in the function part with its program. All the rest
is the same.

Theorems about the model:

| theorem | says |
|---|---|
| `Architecture.descent_story` | the behavior that shows "not empty" is a descent: a false report of the sensor above 40 m with no shutdown, a landing, and then the shutdown. |
| `Architecture.latch_not_adequate` | with the reviewed `W`, the latching design shuts the engines down above the surface. The timing part does not help. |
| `Architecture.filter_needs_pass_short` | without `Function.pass_short` the filtering design is not adequate: a pass with two calls of `read_sensor` has its reads in different periods. |
| `Architecture.filter_needs_timing` | the function part of the filtering design alone is not adequate: a software that issues no call satisfies it. |
| `stutterClosed`, `Architecture.stutterClosed` | each formal statement is closed under stuttering. The game form asks this of each `W` and each `S`: the proofs of the game form use these theorems (`Architecture.closed`, `knowledge_side`). |
| `function_has_no_period` | the context of the function part has no `period`. |
| `timing_reads_no_result` | the context of the timing part has no `result`, no `sensor` and no `low`. |
| `software_does_not_see` | the software does not see `sensor`, `low` and `cutoff`. It sees `result`. |
-/

open DarkCorners

namespace LanderSteps

open Architecture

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

/-- A model for each context, from an interpretation and a behavior of the
architecture level. Each other context has what it sees of them. -/
noncomputable def models (i : Interpretation Architecture.Sig (Trace Architecture.Sig))
    (b : Trace Architecture.Sig) : ∀ Γ : Context Temporal, Γ.Model Trace :=
  open Classical in
  Function.update
    (Function.update (refinement.models ⟨i, b⟩) FunctionPart.ctx
      ⟨i.restrict FunctionPart.refinement.hom, functionView b⟩)
    TimingPart.ctx ⟨i.restrict TimingPart.refinement.hom, timingView b⟩

theorem models_timing (i : Interpretation Architecture.Sig (Trace Architecture.Sig))
    (b : Trace Architecture.Sig) : models i b TimingPart.ctx =
    ⟨i.restrict TimingPart.refinement.hom, timingView b⟩ :=
  open Classical in Function.update_self ..

theorem models_function (i : Interpretation Architecture.Sig (Trace Architecture.Sig))
    (b : Trace Architecture.Sig) : models i b FunctionPart.ctx =
    ⟨i.restrict FunctionPart.refinement.hom, functionView b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_interfaces (by decide)) ..).trans (Function.update_self ..)

theorem models_architecture (i : Interpretation Architecture.Sig (Trace Architecture.Sig))
    (b : Trace Architecture.Sig) : models i b Architecture.ctx = ⟨i, b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_card (by decide)) ..).trans
    ((Function.update_of_ne (ne_of_card (by decide)) ..).trans (refinement.models_lower differ _))

theorem models_system (i : Interpretation Architecture.Sig (Trace Architecture.Sig))
    (b : Trace Architecture.Sig) : models i b ctx =
    ⟨i.restrict refinement.hom, system b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_card (by decide)) ..).trans
    ((Function.update_of_ne (ne_of_card (by decide)) ..).trans (refinement.models_upper _))

theorem models_agree (i : Interpretation Architecture.Sig (Trace Architecture.Sig))
    (b : Trace Architecture.Sig) : Agree (models i b) where
  words := by rw [models_system, models_architecture]; exact Interpretation.restrict_along _ _
  finer := by rw [models_system, models_architecture]
  functionWords := by
    rw [models_function, models_architecture]; exact Interpretation.restrict_along _ _
  functionView := by rw [models_function, models_architecture]
  timingWords := by
    rw [models_timing, models_architecture]; exact Interpretation.restrict_along _ _
  timingView := by rw [models_timing, models_architecture]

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

/-- The platform `M`: what VeriFast assumed about what the program runs on.
It is in the context of the function part. -/
abbrev platform : List FunctionPart.ctx.K :=
  {↑Tool.harness, ↑Tool.c_semantics, ↑Tool.contracts}

/-- The interpretation `i` says nothing about the platform statements: each
one is true. -/
abbrev SilentAboutPlatform (i : Interpretation Architecture.Sig (Trace Architecture.Sig)) : Prop :=
  ∀ inf : _root_.Informal Architecture.Sig, inf.name ∈ ["harness", "c_semantics", "contracts"] →
    ∀ b, (i inf).val b

theorem noInformal_silent : SilentAboutPlatform noInformal := fun _ _ _ => trivial

/-- The platform statements are informal. In `models` each one is true, if
the interpretation says nothing about them. -/
theorem platform_models {i : Interpretation Architecture.Sig (Trace Architecture.Sig)}
    (silent : SilentAboutPlatform i) (b : Trace Architecture.Sig) :
    Holds (models i b FunctionPart.ctx) FunctionPart.ctx.stmts platform := by
  rw [models_function]
  intro k hk
  simp only [Keys.mem_insert, Keys.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> exact ⟨_, (Behavior.equiv _).refl _, silent _ (by decide) _⟩

/-- The result of a tool about the program of the function part. -/
abbrev FunctionTrust : Type := ToolResult FunctionPart.ctx Cert

/-- The platform of the timing part: the program is one sequential C
program, so it issues no call while a call is pending. No tool proves this.
It is a fact about how the platform runs the program, and a hypothesis of
the end-to-end claim. -/
abbrev timingPlatform : List TimingPart.ctx.K := {↑Timing.legal_caller}

/-- The part of the timing specification that no program implements: each
pass ends. VeriFast proves no termination. -/
abbrev timingOpen : List TimingPart.ctx.K := {↑Timing.passes_recur}

/-- The certificate for `Timing.legal_caller`: no tool. The platform gives
the statement. -/
def sequential : Cert TimingPart.ctx.K where
  entry_proved := []
  extern_assumed := []
  other := []
  context := []
  description := "No tool. The platform runs one sequential C program: a call does not return before the step of its return, and the program issues no call before that."
  given := [Timing.legal_caller]

/-- `M, P ⊢ S` for `Timing.legal_caller`: a program on a platform that runs
one call at a time. The statement is the platform statement. -/
def timingImplementation (program : String) : Implementation TimingPart.ctx Cert where
  program := program
  specification := timingPlatform
  platform := timingPlatform
  certificate := sequential
  complete := rfl
  assumed := by decide
  proved := by decide

/-- No result of a tool is trusted for it. -/
theorem timingImplementation_noTool (program : String) :
    (timingImplementation program).NoTool := by
  show Certificate.proved sequential ⊆ Certificate.assumed sequential
  decide

/-- The certificate of VeriFast for `filter.c`: `Presentation.certificate` for
the presentation of the machine of the filtering design, with the result
line of VeriFast (`Examples/LanderSteps/Generated.lean`, from
`vf/verify.sh`). No person wrote a reading. -/
abbrev vf : Cert FunctionPart.ctx.K := Generated.filter

/-- **The certificate proves the machine statement only**, and it assumes
the three platform statements only. Nothing says what a driver function
returns: that is a statement about the drivers (`Drivers.returns_sensor`,
`Drivers.returns_low`), not a platform statement. -/
theorem vf_reads : Certificate.proved vf = {↑Function.filter_machine} ∧
    Certificate.assumed vf = platform := by
  decide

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

/-- info: 'LanderSteps.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

/-! # From the informal statements to the formulas

The development above starts from formulas. Each formula has a sentence
beside it, and nothing says that the two agree.

The development below is larger. It starts from the informal problem
(`informal`): each statement of `W` and of `R` is a sentence with no
formula. The rule `formalize` replaces each sentence by its formula. Its
obligations are the readings: a sentence and its formula are true in the
same behaviors. No proof gives a reading, so each reading has a text as
evidence, and it is a trusted item. The development above is the part below
the rule, with no change. -/

/-- Each sentence with its reading, for the two developments. -/
abbrev allReadings : List (ctx.K × ctx.K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.reads_only_on_contact, ↑Landing.reads_only_on_contact),
   (↑Informal.spurious_at_deploy, ↑Landing.spurious_at_deploy),
   (↑Informal.deploys_high, ↑Landing.deploys_high),
   (↑Informal.slow_descent, ↑World.slow_descent),
   (↑Informal.engines_run, ↑World.engines_run),
   (↑Informal.no_early_cutoff, ↑Mission.no_early_cutoff),
   (↑Informal.cutoff_after_landing, ↑Mission.cutoff_after_landing)]

/-- The interpretation of the system level in which each sentence means its
formula. -/
def asRead : Interpretation Sig (Trace Sig) :=
  Ltl.interpretation
    [("informal_contact_reads", contactReads),
     ("informal_landed_is_low", landedIsLow),
     ("informal_stays_landed", staysLanded),
     ("informal_low_stays", lowStays),
     ("informal_reads_only_on_contact", readsOnlyOnContact),
     ("informal_spurious_at_deploy", spuriousAtDeploy),
     ("informal_deploys_high", deploysHigh),
     ("informal_slow_descent", slowDescent),
     ("informal_engines_run", enginesRun),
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
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun _ => Iff.rfl

/-- `asRead` at the architecture level: a sentence of the system level has
its meaning in `asRead`, and each other informal statement is true. -/
noncomputable def asReadBelow : Interpretation Architecture.Sig (Trace Architecture.Sig) :=
  asRead.extend refinement.hom

/-- At the system level, `asReadBelow` is `asRead`. -/
theorem asReadBelow_system (b : Trace Architecture.Sig) :
    models asReadBelow b ctx = ⟨asRead, system b⟩ := by
  rw [models_system, asReadBelow,
    Interpretation.restrict_extend _ refinement.diagram.phenomenon_inj]

/-- The sentences are about the system level: `asReadBelow` says nothing
about the platform statements. -/
theorem asReadBelow_silent : SilentAboutPlatform asReadBelow := by
  intro inf name b
  unfold asReadBelow Interpretation.extend
  split
  · rename_i h
    refine Ltl.interpretation_none ?_ _
    have e : h.choose.name = inf.name := congrArg _root_.Informal.name h.choose_spec
    rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at name
    rcases name with h | h | h <;> rw [h] <;> decide
  · trivial

/-- The evidence for a claim: a proof in Lean, or a text. -/
abbrev JInformal (Γ : Context Temporal) : Justification (Claim (.game) Γ) :=
  fun c => ByProof (Γ.Interp Trace) c ⊕ ByText c

/-- The text of each reading. -/
def accepted (c : Claim (.game) ctx) : ByText c :=
  "accepted in the review of the model: the formula says what the sentence says"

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

/-! ## What follows from the larger development -/

/-- The evidence trusts the readings, and no other claim: one reading for
each sentence of `W` and of `R`. They are all at the system level. -/
theorem informal_trusted : informalCompleted.trusted =
    .cons (Rule.readings informal (readings ++ missionReadings) (by decide))
      (.cons ∅ (.cons ∅ (.one ∅))) :=
  rfl

/-- A person must accept ten readings. -/
theorem informal_trusted_card : informalCompleted.trusted.head.length = 10 := by
  decide

/-- The readings can be true together. -/
theorem informal_readings_hold :
    ∀ t ∈ informalCompleted.trusted.head, Models.satisfies asRead t := by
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

/-- info: 'LanderSteps.informal_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms informal_final

/-! # The naive development

The development of the problem as the designers saw it (`Naive.endToEnd`),
with the latching design. It has the same rules, the same contexts and the
same timing part as the development above. The function part is that of the
latching design, and `vf/latch.c` implements it. Each obligation has a proof
in Lean: with the naive domain knowledge, the design that flew is correct. -/

namespace Naive

/-- The development of the function part: the rule `narrow` with no domain
removed, and the machine problem as an open problem. The specification of
the machine problem is the machine statement. -/
abbrev functionDevelopment : Development (.game) FunctionPart.latch :=
  .narrow FunctionPart.latch FunctionPart.latch.solution
    (.leaf FunctionPart.latchMachine latchMachine_part_nonVacuous)

abbrev functionSolutions : functionDevelopment.Solutions :=
  fun _ => FunctionPart.latchMachine.solution

/-- The evidence for the function part. The adequacy claim of the machine
problem is the proof that the machine implements the specification. -/
def functionEvidence : functionDevelopment.Evidence J functionSolutions :=
  Development.Evidence.narrow (J := J) (G := FunctionPart.latch)
    (D := FunctionPart.latch.solution)
    (sub := .leaf FunctionPart.latchMachine latchMachine_part_nonVacuous)
    (s := show (Development.leaf (N := .game) FunctionPart.latchMachine
      latchMachine_part_nonVacuous).Solutions from FunctionPart.latchMachine.solution)
    (ByProof.ofAdequate latch_part_adequate)
    ⟨latchMachine_part_side⟩
    ⟨latchMachine_goal_side⟩
    (Development.Evidence.leaf (P := FunctionPart.latchMachine)
      (S := FunctionPart.latchMachine.solution)
      (ByProof.ofAdequate latchMachine_part_adequate)
      ⟨latchMachine_part_consistent⟩)

/-- The two parts, each as an open problem in its own context. -/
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
    ⟨naive_inside_realizable⟩
    (Development.Evidence.join (s := joined.solutions)
      (ByProof.ofAdequate naive_join_adequate)
      ⟨naive_join_consistent⟩
      (Fin.both (α := fun j => (open_ j).Evidence J (joined.solutions j))
        (Development.Evidence.project
          functionEvidence)
        (Development.Evidence.project
          (Development.Evidence.leaf (P := TimingPart.timing) (S := TimingPart.timing.solution)
            (ByProof.ofAdequate timing_part_adequate)
            ⟨timing_part_consistent⟩))))

/-- Models that agree, agree along each link of the development. -/
theorem agrees {M : ∀ Γ : Context Temporal, Γ.Model Trace} (a : Agree M) :
    development.Agrees M :=
  fun _ => ⟨⟨a.words, a.finer⟩, Fin.both
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.functionWords, a.functionView⟩, fun _ => ⟨⟨rfl, rfl⟩, trivial⟩⟩⟩
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.timingWords, a.timingView⟩, trivial⟩⟩⟩

/-- The certificate of VeriFast for `latch.c`: `Presentation.certificate` for
the presentation of the machine of the latching design, with the result
line of VeriFast (`Examples/LanderSteps/Generated.lean`, from
`vf/verify.sh`). No person wrote a reading. -/
abbrev vf : Cert FunctionPart.ctx.K := Generated.latch

/-- **The certificate proves the machine statement only**, and it assumes
the three platform statements only. Nothing says what a driver function
returns: that is a statement about the drivers (`Drivers.returns_sensor`,
`Drivers.returns_low`), not a platform statement. -/
theorem vf_reads : Certificate.proved vf = {↑Function.latch_machine} ∧
    Certificate.assumed vf = platform := by
  decide

/-- `M, P ⊢ S` for the function part of the latching design: `latch.c` on
the platform implements it. -/
def implementation : Implementation FunctionPart.ctx Cert where
  program := "Examples/LanderSteps/vf/latch.c"
  specification := FunctionPart.latchMachine.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- `models i calm.trace` is a model for each context: the descent with no
false report of `Calm.lean`. It satisfies the domain knowledge of the
software, the result of VeriFast, and the specification of the timing
part. -/
theorem good_below (i : Interpretation Architecture.Sig (Trace Architecture.Sig)) :
    Holds (models i calm.trace Architecture.ctx) Architecture.ctx.stmts software.W ∧
      Models.satisfies (models i calm.trace FunctionPart.ctx) implementation.result ∧
      Holds (models i calm.trace TimingPart.ctx) TimingPart.ctx.stmts
        TimingPart.timing.solution.S := by
  obtain ⟨w, d, e, c, r, f, ps, tm⟩ := calm_spec
  refine ⟨?_, fun _ _ => ?_, ?_⟩
  · rw [models_architecture]
    exact (naive_software_iff _).mpr ⟨w, d, e, c, r⟩
  · have proved : Certificate.proved vf = FunctionPart.latchMachine.solution.S := by decide
    change Holds _ FunctionPart.ctx.stmts (Certificate.proved vf)
    rw [proved, models_function]
    exact (function_lifted ⟨i, calm.trace⟩ _).mp
      ((latchMachine_iff _).mpr ((machineB_iff true _).mpr ⟨f, ps⟩))
  · rw [models_timing]
    exact (timing_lifted ⟨i, calm.trace⟩ _).mp ((timingP_iff _).mpr tm)

/-- The same model satisfies the naive domain knowledge of the system
level. -/
theorem good_known (i : Interpretation Architecture.Sig (Trace Architecture.Sig)) :
    Holds (models i calm.trace ctx) ctx.stmts endToEnd.W := by
  have h := (good_below i).1
  rw [models_architecture] at h
  rw [models_system]
  exact (Architecture.lifted_iff _ _).mp (h.mono (by decide))

/-- **The naive development, with its implementation.** -/
def completed : CompletedDevelopment (.game) (Claim (.game)) J Cert endToEnd where
  nonvacuous := endToEnd_nonVacuous
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.cons [] (.cons [implementation]
    (.one [timingImplementation implementation.program])))
  consistent := by
    obtain ⟨known, tool, timing⟩ := good_below noInformal
    have none : ∀ {Γ : Context Temporal}, Holds (models noInformal calm.trace Γ) Γ.stmts ∅ :=
      (holds_empty _ _).mpr trivial
    exact ⟨_, agrees (models_agree _ _),
      ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool,
        fun I hI => by
          rw [List.mem_singleton.mp hI]; exact (timingImplementation_noTool _).result _,
        trivial⟩,
      good_known _,
      ⟨none.mono (by decide), known.mono (by decide), none.mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide),
        (platform_models noInformal_silent _).mono (by decide), timing.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), none.mono (by decide),
        timing.mono (by decide), trivial⟩⟩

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
those of `LanderSteps.final`, with the result of VeriFast for `latch.c`.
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

/-! ## From the informal statements -/

/-- The naive development from the informal statements. -/
def informalDevelopment : Development (.game) informal :=
  .formalize informal endToEnd readings missionReadings development

def informalSolutions : informalDevelopment.Solutions := fun _ => solutions

def informalEvidence : informalDevelopment.Evidence JInformal informalSolutions :=
  Development.Evidence.formalize (Evidence.all (fun c => .inr (accepted c)) _)
    (Development.Evidence.map (fun _ _ j => .inl j) development solutions evidence)

/-- The descent with no false report, with each sentence as its formula,
satisfies the sentences of the naive `W`. -/
theorem told_calm : Holds (models asReadBelow calm.trace ctx) ctx.stmts informal.W := by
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
      (by decide) (by decide)).mpr ((naive_iff _).mpr ⟨onSurface_surface, fun _ _ => rfl, rfl⟩),
    fun h => onSurface_not_requirements ((naive_mission_iff _).mp
      ((holds_readings _ _ missionReadings
        (fun p hp => asRead_reads p ((by decide : ∀ p ∈ missionReadings, p ∈ allReadings) p hp) onSurface)
        (by decide) (by decide)).mp h))⟩

/-- **The naive development from the informal statements, with its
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
    have none : ∀ {Γ : Context Temporal}, Holds (models asReadBelow calm.trace Γ) Γ.stmts ∅ :=
      (holds_empty _ _).mpr trivial
    exact ⟨_, fun _ => ⟨⟨rfl, rfl⟩, agrees (models_agree _ _)⟩,
      ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool,
        fun I hI => by
          rw [List.mem_singleton.mp hI]; exact (timingImplementation_noTool _).result _,
        trivial⟩,
      told_calm,
      ⟨none.mono (by decide), known.mono (by decide), none.mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide),
        (platform_models asReadBelow_silent _).mono (by decide), timing.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), none.mono (by decide),
        timing.mono (by decide), trivial⟩⟩

/-- The evidence trusts the readings, and no other claim. -/
theorem informal_trusted : informalCompleted.trusted =
    .cons (Rule.readings informal (readings ++ missionReadings) (by decide))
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

/-! # What the review changed -/

/-- The two developments have the same requirements. -/
theorem same_requirements : Naive.endToEnd.R = endToEnd.R := rfl

/-- The review removed one statement from the domain knowledge: what the
designers believed about the sensor. -/
theorem review_removed : Naive.endToEnd.W \ endToEnd.W = {↑Landing.reads_only_on_contact} := by
  decide

/-- The review added three statements: the two about the legs that the
tests permit, and the requirement on the deployment. -/
theorem review_added : endToEnd.W \ Naive.endToEnd.W =
    {↑Landing.spurious_at_deploy, ↑Landing.deploys_high, ↑World.slow_descent} := by
  decide

/-- The two developments have the same statements about the drivers, the
engines and the clock, the same platform, and the same timing part. -/
theorem same_inside : Naive.completed.introduced = completed.introduced ∧
    Naive.completed.platform = completed.platform ∧
    Naive.completed.unimplemented = completed.unimplemented :=
  ⟨Naive.completed_introduced.trans completed_introduced.symm,
    Naive.completed_platform.trans completed_platform.symm,
    Naive.completed_unimplemented.trans completed_unimplemented.symm⟩

/-- The two implementations trust a different result of VeriFast each. -/
theorem tool_results_differ : Naive.implementation.result ≠ implementation.result := by
  decide

/-! # What a part cannot say, and what the software sees -/

/-- **The function part cannot speak of time.** Its context has no
phenomenon that is `period` at this level. So no statement of the function
part reads `period`. -/
theorem function_has_no_period :
    (∀ p : FunctionPart.Phen, FunctionPart.diagramRefinement.hom.map p ≠ Architecture.period) ∧
      ∀ k : FunctionPart.ctx.K,
        Architecture.period ∉ (Scope.scope (Architecture.ctx.stmts (FunctionPart.refinement.key k)) :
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

/-- info: 'LanderSteps.final_of_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms final_of_items

end LanderSteps
