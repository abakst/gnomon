import DarkCorners.Evidence
import Examples.LanderCalls.Model
import Examples.LanderCalls.Proofs
import Examples.LanderCalls.Architecture
import Examples.LanderCalls.ArchitectureProofs
import Examples.LanderCalls.Generated

/-!
# The Lander with calls: the developments

The same problem as `Examples/Lander`, with the software as a sequence of
calls. `Examples/LanderCalls/Architecture.lean` has the model.

Each development has four rules, and four contexts: the system level, the
architecture level, and one context for each part of the software problem.

1. `refineNarrow`: the design, and the flight software as the machine. It
   introduces the statements about the engines and the clock
   (`insideControl`). The reviewed development uses `refineAssume`, which
   also introduces a statement about the environment:
   `World.slow_descent`. Its obligation is stronger: the introduced
   statements exclude no behavior of the lander, the legs and the radar.
2. `join`: the software problem has two parts for the same machine.
   - The function part: the order of the calls. Its statements do not read
     `tick`. `latch.c` or `filter.c` implements it, and VeriFast proves it.
   - The timing part: `wait_period` at each tick. It has no implementation.
3. `project`, one time for each part: from the part at the architecture
   level to the same problem in the context of the part.
4. Two open problems, one for each part, each in its context.

The obligations of `join`: the designed behaviors of the parts give the
design (obligation 1), and one software can satisfy the two specifications
(obligation 2). The proof of obligation 2 uses `Clock.room`.

The evidence for the function part is the result of VeriFast on `vf/latch.c`
or `vf/filter.c`, with a generated header (`Examples/LanderCalls/Gen.lean`).
`vf/verify.sh` runs the generator and VeriFast. The timing part has no
evidence. What would give it: a bound from a timing analysis of the binary,
less than the period.

`final` is the end-to-end claim. The specification of the timing part is a
hypothesis of it (`completed_unimplemented`): no tool proved it.

Theorems about the model, in `Examples/LanderCalls/ArchitectureProofs.lean`:

| theorem | says |
|---|---|
| `latch_reviewed_not_adequate` | with the reviewed `W`, the latching design shuts the engines down above the surface. The timing part does not help. |
| `filter_needs_timing` | the function part of the filtering design alone is not adequate: a late pass has the two reads in different periods. |
| `run_seen_stays`, `run_seen_forgets` | the latch keeps a report of any age. The filter forgets it at `wait_period`. |
| `world_waits_not_consistent` | "the world waits for the software" passes the scope check, and relative consistency refuses it. |
| `function_has_no_tick` | the context of the function part has no `tick`. |
| `timing_reads_no_sensor` | the context of the timing part has no `sensor` and no `low`. |
-/

open DarkCorners

namespace LanderCalls

open Architecture
open Lander (noInformal)

/-! # The four contexts -/

/-- Two contexts with a different number of phenomena are different. -/
theorem ne_of_card {Γ Γ' : Context Temporal}
    (h : Fintype.card Γ.signature.Phenomenon ≠ Fintype.card Γ'.signature.Phenomenon) : Γ ≠ Γ' :=
  fun e => h (congrArg (fun Γ : Context Temporal => Fintype.card Γ.signature.Phenomenon) e)

theorem differ : LanderCalls.ctx ≠ Architecture.ctx := ne_of_card (by decide)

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
noncomputable def models (b : Trace Sig) : ∀ Γ : Context Temporal, Γ.Model Trace :=
  open Classical in
  Function.update
    (Function.update (refinement.models ⟨noInformal, b⟩) FunctionPart.ctx
      ⟨noInformal.restrict FunctionPart.refinement.hom, functionView b⟩)
    TimingPart.ctx ⟨noInformal.restrict TimingPart.refinement.hom, timingView b⟩

theorem models_timing (b : Trace Sig) : models b TimingPart.ctx =
    ⟨noInformal.restrict TimingPart.refinement.hom, timingView b⟩ :=
  open Classical in Function.update_self ..

theorem models_function (b : Trace Sig) : models b FunctionPart.ctx =
    ⟨noInformal.restrict FunctionPart.refinement.hom, functionView b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_card (by decide)) ..).trans (Function.update_self ..)

theorem models_architecture (b : Trace Sig) : models b Architecture.ctx = ⟨noInformal, b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_card (by decide)) ..).trans
    ((Function.update_of_ne (ne_of_card (by decide)) ..).trans (refinement.models_lower differ _))

theorem models_system (b : Trace Sig) : models b ctx =
    ⟨noInformal.restrict refinement.hom, system b⟩ :=
  open Classical in
  (Function.update_of_ne (ne_of_card (by decide)) ..).trans
    ((Function.update_of_ne (ne_of_card (by decide)) ..).trans (refinement.models_upper _))

theorem models_agree (b : Trace Sig) : Agree (models b) where
  words := by rw [models_system, models_architecture]; exact Interpretation.restrict_along _ _
  finer := by rw [models_system, models_architecture]
  functionWords := by
    rw [models_function, models_architecture]; exact Interpretation.restrict_along _ _
  functionView := by rw [models_function, models_architecture]
  timingWords := by
    rw [models_timing, models_architecture]; exact Interpretation.restrict_along _ _
  timingView := by rw [models_timing, models_architecture]

/-- The platform `M`: what VeriFast assumed about what the program runs on.
It is in the context of the function part. -/
abbrev platform : List FunctionPart.ctx.K :=
  {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}

/-- The platform statements are informal. In `models` each one is true. -/
theorem platform_models (b : Trace Sig) :
    Holds (models b FunctionPart.ctx) FunctionPart.ctx.stmts platform := by
  rw [models_function]
  intro k hk
  simp only [Keys.mem_insert, Keys.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> exact ⟨b, (Behavior.equiv _).refl _, trivial⟩

/-- The result of a tool about the program of the function part. -/
abbrev FunctionTrust : Type := ToolResult FunctionPart.ctx Cert

namespace Naive

/-- The two parts, each as an open problem in its own context. The rule
`project` goes from the part at the architecture level to it. -/
def open_ : ∀ j, Development (.relative Trace) (parts j) :=
  Fin.both
    (.project FunctionPart.refinement (.leaf FunctionPart.naive naive_part_nonVacuous))
    (.project TimingPart.refinement (.leaf TimingPart.timing timing_part_nonVacuous))

/-- The development of `software`: the join of the two parts. -/
def joined : Development (.relative Trace) software :=
  .join software parts "naive_software" open_

def joined.solutions : joined.Solutions :=
  Fin.both (α := fun j => (open_ j).Solutions)
    (fun _ => FunctionPart.naive.solution) (fun _ => TimingPart.timing.solution)

def development : Development (.relative Trace) endToEnd :=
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
        (Development.Evidence.project
          (Development.Evidence.leaf (P := FunctionPart.naive) (S := FunctionPart.naive.solution)
            (ByProof.ofAdequate naive_part_adequate)
            ⟨naive_part_relativelyConsistent⟩))
        (Development.Evidence.project
          (Development.Evidence.leaf (P := TimingPart.timing) (S := TimingPart.timing.solution)
            (ByProof.ofAdequate timing_part_adequate)
            ⟨timing_part_relativelyConsistent⟩))))

/-- Models that agree, agree along each link of the development. The join
does not change the context. -/
theorem agrees {M : ∀ Γ : Context Temporal, Γ.Model Trace} (a : Agree M) :
    development.Agrees M :=
  fun _ => ⟨⟨a.words, a.finer⟩, Fin.both
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.functionWords, a.functionView⟩, trivial⟩⟩
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.timingWords, a.timingView⟩, trivial⟩⟩⟩

/-- The certificate of VeriFast for `latch.c`. The function part is in the
contracts of the calls: the tool proved the precondition of `engine_cutoff`
and of `wait_period` at each call. A person wrote this value, as the reading
of the result of the tool. -/
def vf : Cert FunctionPart.ctx.K where
  entry_proved := [⟨"flight_software", [], []⟩]
  extern_assumed := [
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [Function.latch_cut_needs_reading], []⟩,
    ⟨"read_sensor", [], [Tool.drivers]⟩,
    ⟨"wait_period", [Function.latch_pass_complete], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on latch.c with gen_latch.h: 0 errors found (8 statements verified)"

/-- **The certificate is the one that the generator made** from the manifest
and the result of VeriFast (`vf/verify.sh`). -/
theorem vf_generated : vf = Generated.latch := by
  decide

/-- `M, P ⊢ S` for the function part: `latch.c` on the platform implements
it. The timing part has no implementation. -/
def implementation : Implementation FunctionPart.ctx Cert where
  program := "Examples/LanderCalls/vf/latch.c"
  specification := FunctionPart.naive.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- `models calm` is a model for each context: the calm descent, with a software of the latching design.
It satisfies the domain knowledge of the software, the result of
VeriFast, and the specification of the timing part. -/
theorem good_below :
    Holds (models calm Architecture.ctx) Architecture.ctx.stmts software.W ∧
      Models.satisfies (models calm FunctionPart.ctx) implementation.result ∧
        Holds (models calm TimingPart.ctx) TimingPart.ctx.stmts TimingPart.timing.solution.S := by
  obtain ⟨hf, hw⟩ := machine_spec true calmWorld (clock_world _ _ _ _ _)
  refine ⟨?_, fun _ _ => ?_, ?_⟩
  · rw [models_architecture]
    exact (compose_holds (by decide) (calmWorld_holds noInformal) _).mono (by decide)
  · have proved : Certificate.proved vf = FunctionPart.naive.solution.S := by decide
    change Holds _ FunctionPart.ctx.stmts (Certificate.proved vf)
    rw [proved, models_function]
    exact (function_lifted ⟨noInformal, calm⟩ _).mp ((latch_iff _).mpr hf)
  · rw [models_timing]
    exact (timing_lifted ⟨noInformal, calm⟩ _).mp ((waits_iff _).mpr hw)

/-- The same model satisfies the domain knowledge of the system level. -/
theorem good_known : Holds (models calm ctx) ctx.stmts endToEnd.W := by
  have h := good_below.1
  rw [models_architecture] at h
  rw [models_system]
  exact (lifted_iff _ _).mp (h.mono (by decide))

/-- **The naive development, with its implementation.** All that a person
must review is reachable from this object. The groups are in the order of
the contexts: the system level, the architecture level, the function part,
the timing part. -/
def completed : CompletedDevelopment (.relative Trace) (Claim (.relative Trace)) J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.cons [] (.cons [implementation] (.one [])))
  consistent := by
    obtain ⟨known, tool, waits⟩ := good_below
    have none : ∀ {Γ : Context Temporal}, Holds (models calm Γ) Γ.stmts ∅ :=
      (holds_empty _ _).mpr trivial
    exact ⟨_, agrees (models_agree _),
      ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, nofun, trivial⟩,
      good_known,
      ⟨none.mono (by decide), known.mono (by decide), none.mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), (platform_models _).mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), none.mono (by decide),
        waits.mono (by decide), trivial⟩⟩

/-! ## What follows from the development -/

/-- The specification of `endToEnd` is the design. -/
theorem completed_solution : completed.solution = design := rfl

/-- The specifications of the open problems: the function part and the
timing part, each in its context. -/
theorem completed_specification : completed.specification =
    .cons ∅ (.cons ∅ (.cons FunctionPart.naive.solution.S
      (.one TimingPart.timing.solution.S))) := by
  rfl

/-- What a person must accept about the inside of the descent control: the
statements about the engines and the clock.
The rule `refineNarrow` introduced them, at the architecture level. -/
theorem completed_introduced : completed.introduced =
    .cons ∅ (.cons (insideControl) (.cons ∅ (.one ∅))) := by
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
its statement stays a hypothesis of the end-to-end claim. -/
theorem completed_unimplemented : completed.unimplemented =
    .cons ∅ (.cons ∅ (.cons ∅ (.one {↑Timing.waits_at_tick}))) := by
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each context, and they agree (`agree`).

- In the context of the function part: the result of VeriFast and the
  platform statements.
- At the architecture level: the statements about the engines and the
  clock.
- In the context of the timing part: its specification (`timing`).

Then at the system level the domain knowledge about the lander gives the
requirements of the mission.

`timing` is a hypothesis because no tool proved it. No statement of the
function part and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Temporal, Γ.Model Trace) (agree : Agree M)
    (tool : Models.satisfies (M FunctionPart.ctx) (⟨vf⟩ : FunctionTrust))
    (hM : Holds (M FunctionPart.ctx) FunctionPart.ctx.stmts platform)
    (inside : Holds (M Architecture.ctx) Architecture.ctx.stmts insideControl)
    (timing : Holds (M TimingPart.ctx) TimingPart.ctx.stmts {↑Timing.waits_at_tick})
    (hW : Holds (M ctx) ctx.stmts endToEnd.W) :
    Holds (M ctx) ctx.stmts endToEnd.R := by
  have none : ∀ {Γ : Context Temporal}, Holds (M Γ) Γ.stmts ∅ :=
    (holds_empty _ _).mpr trivial
  exact completed.sound M (agrees agree)
    (by rw [trusted]; exact ⟨nofun, nofun, nofun, nofun, trivial⟩)
    ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, nofun, trivial⟩
    (by rw [completed_platform]; exact ⟨none, none, hM, none, trivial⟩)
    hW
    (by rw [completed_introduced]; exact ⟨none, inside, none, none, trivial⟩)
    (by rw [completed_unimplemented]; exact ⟨none, none, none, timing, trivial⟩)

/-- info: 'LanderCalls.Naive.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Naive

namespace Reviewed

/-- The two parts, each as an open problem in its own context. The rule
`project` goes from the part at the architecture level to it. -/
def open_ : ∀ j, Development (.relative Trace) (parts j) :=
  Fin.both
    (.project FunctionPart.refinement (.leaf FunctionPart.reviewed reviewed_part_nonVacuous))
    (.project TimingPart.refinement (.leaf TimingPart.timing timing_part_nonVacuous))

/-- The development of `software`: the join of the two parts. -/
def joined : Development (.relative Trace) software :=
  .join software parts "reviewed_software" open_

def joined.solutions : joined.Solutions :=
  Fin.both (α := fun j => (open_ j).Solutions)
    (fun _ => FunctionPart.reviewed.solution) (fun _ => TimingPart.timing.solution)

def development : Development (.relative Trace) endToEnd :=
  .refineAssume refinement endToEnd design {↑World.slow_descent} joined

def solutions : development.Solutions := fun _ => joined.solutions

def evidence : development.Evidence J solutions :=
  Development.Evidence.refineAssume
    (ByProof.ofAdequate reviewed_design_adequate)
    ⟨reviewed_design_envFeasible⟩
    ⟨reviewed_conservative⟩
    (Development.Evidence.join (s := joined.solutions)
      (ByProof.ofAdequate reviewed_join_adequate)
      ⟨reviewed_join_consistent⟩
      (Fin.both (α := fun j => (open_ j).Evidence J (joined.solutions j))
        (Development.Evidence.project
          (Development.Evidence.leaf (P := FunctionPart.reviewed) (S := FunctionPart.reviewed.solution)
            (ByProof.ofAdequate reviewed_part_adequate)
            ⟨reviewed_part_relativelyConsistent⟩))
        (Development.Evidence.project
          (Development.Evidence.leaf (P := TimingPart.timing) (S := TimingPart.timing.solution)
            (ByProof.ofAdequate timing_part_adequate)
            ⟨timing_part_relativelyConsistent⟩))))

/-- Models that agree, agree along each link of the development. The join
does not change the context. -/
theorem agrees {M : ∀ Γ : Context Temporal, Γ.Model Trace} (a : Agree M) :
    development.Agrees M :=
  fun _ => ⟨⟨a.words, a.finer⟩, Fin.both
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.functionWords, a.functionView⟩, trivial⟩⟩
    ⟨⟨rfl, rfl⟩, fun _ => ⟨⟨a.timingWords, a.timingView⟩, trivial⟩⟩⟩

/-- The certificate of VeriFast for `filter.c`. The function part is in the
contracts of the calls: the tool proved the precondition of `engine_cutoff`
and of `wait_period` at each call. A person wrote this value, as the reading
of the result of the tool. -/
def vf : Cert FunctionPart.ctx.K where
  entry_proved := [⟨"flight_software", [], []⟩]
  extern_assumed := [
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [Function.filter_cut_needs_reading], []⟩,
    ⟨"read_sensor", [], [Tool.drivers]⟩,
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
  program := "Examples/LanderCalls/vf/filter.c"
  specification := FunctionPart.reviewed.solution.S
  platform := platform
  certificate := vf
  complete := rfl
  assumed := by decide
  proved := by decide

/-- `models descent` is a model for each context: the descent with the false report, with a software of the filtering design.
It satisfies the domain knowledge of the software, the result of
VeriFast, and the specification of the timing part. -/
theorem good_below :
    Holds (models descent Architecture.ctx) Architecture.ctx.stmts software.W ∧
      Models.satisfies (models descent FunctionPart.ctx) implementation.result ∧
        Holds (models descent TimingPart.ctx) TimingPart.ctx.stmts TimingPart.timing.solution.S := by
  obtain ⟨hf, hw⟩ := machine_spec false lossWorld (clock_world _ _ _ _ _)
  refine ⟨?_, fun _ _ => ?_, ?_⟩
  · rw [models_architecture]
    exact (compose_holds (by decide) (lossWorld_holds noInformal) _).mono (by decide)
  · have proved : Certificate.proved vf = FunctionPart.reviewed.solution.S := by decide
    change Holds _ FunctionPart.ctx.stmts (Certificate.proved vf)
    rw [proved, models_function]
    exact (function_lifted ⟨noInformal, descent⟩ _).mp ((filter_iff _).mpr hf)
  · rw [models_timing]
    exact (timing_lifted ⟨noInformal, descent⟩ _).mp ((waits_iff _).mpr hw)

/-- The same model satisfies the domain knowledge of the system level. -/
theorem good_known : Holds (models descent ctx) ctx.stmts endToEnd.W := by
  have h := good_below.1
  rw [models_architecture] at h
  rw [models_system]
  exact (lifted_iff _ _).mp (h.mono (by decide))

/-- **The reviewed development, with its implementation.** All that a person
must review is reachable from this object. The groups are in the order of
the contexts: the system level, the architecture level, the function part,
the timing part. -/
def completed : CompletedDevelopment (.relative Trace) (Claim (.relative Trace)) J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.cons [] (.cons [implementation] (.one [])))
  consistent := by
    obtain ⟨known, tool, waits⟩ := good_below
    have none : ∀ {Γ : Context Temporal}, Holds (models descent Γ) Γ.stmts ∅ :=
      (holds_empty _ _).mpr trivial
    exact ⟨_, agrees (models_agree _),
      ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, nofun, trivial⟩,
      good_known,
      ⟨none.mono (by decide), known.mono (by decide), none.mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), (platform_models _).mono (by decide),
        none.mono (by decide), trivial⟩,
      ⟨none.mono (by decide), none.mono (by decide), none.mono (by decide),
        waits.mono (by decide), trivial⟩⟩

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
statements about the engines and the clock, the statement about the rate of descent.
The rule `refineAssume` introduced them, at the architecture level. -/
theorem completed_introduced : completed.introduced =
    .cons ∅ (.cons (insideControl ∪ {↑World.slow_descent}) (.cons ∅ (.one ∅))) := by
  rfl

/-- Of these, the statement about the rate of descent is about the
environment. The scope check does not apply to it: it reads `deploying`,
which the descent control does not see. -/
theorem completed_assumed : completed.assumed =
    .cons ∅ (.cons {↑World.slow_descent} (.cons ∅ (.one ∅))) := by
  rfl

/-- The statements about the inside of the descent control are the same as
in the naive development. -/
theorem completed_inside : completed.inside =
    .cons ∅ (.cons insideControl (.cons ∅ (.one ∅))) := by
  rfl

/-- Without the rule `refineAssume`, the scope check refuses the introduced
statements. -/
theorem introduced_not_onMachineSide :
    ¬OnMachineSide development.machines development.introduced := by
  decide

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .cons ∅ (.cons ∅ (.cons ∅ (.one ∅))) :=
  rfl

/-- The platform of the completed development is `platform`, in the context
of the function part. -/
theorem completed_platform : completed.platform =
    .cons ∅ (.cons ∅ (.cons platform (.one ∅))) :=
  rfl

/-- **The timing part has no implementation.** VeriFast does not prove it:
its statement stays a hypothesis of the end-to-end claim. -/
theorem completed_unimplemented : completed.unimplemented =
    .cons ∅ (.cons ∅ (.cons ∅ (.one {↑Timing.waits_at_tick}))) := by
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each context, and they agree (`agree`).

- In the context of the function part: the result of VeriFast and the
  platform statements.
- At the architecture level: the statements about the engines and the
  clock, the statement about the rate of descent.
- In the context of the timing part: its specification (`timing`).

Then at the system level the domain knowledge about the lander gives the
requirements of the mission.

`timing` is a hypothesis because no tool proved it. No statement of the
function part and no statement of the design is a hypothesis. -/
theorem final (M : ∀ Γ : Context Temporal, Γ.Model Trace) (agree : Agree M)
    (tool : Models.satisfies (M FunctionPart.ctx) (⟨vf⟩ : FunctionTrust))
    (hM : Holds (M FunctionPart.ctx) FunctionPart.ctx.stmts platform)
    (inside : Holds (M Architecture.ctx) Architecture.ctx.stmts insideControl)
    (slow : Holds (M Architecture.ctx) Architecture.ctx.stmts {↑World.slow_descent})
    (timing : Holds (M TimingPart.ctx) TimingPart.ctx.stmts {↑Timing.waits_at_tick})
    (hW : Holds (M ctx) ctx.stmts endToEnd.W) :
    Holds (M ctx) ctx.stmts endToEnd.R := by
  have none : ∀ {Γ : Context Temporal}, Holds (M Γ) Γ.stmts ∅ :=
    (holds_empty _ _).mpr trivial
  exact completed.sound M (agrees agree)
    (by rw [trusted]; exact ⟨nofun, nofun, nofun, nofun, trivial⟩)
    ⟨nofun, nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, nofun, trivial⟩
    (by rw [completed_platform]; exact ⟨none, none, hM, none, trivial⟩)
    hW
    (by rw [completed_introduced]; exact ⟨none, (holds_union _ _ _ _).mpr ⟨inside, slow⟩, none, none, trivial⟩)
    (by rw [completed_unimplemented]; exact ⟨none, none, none, timing, trivial⟩)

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

/-- The timing part is the same problem in the two developments. -/
theorem timing_same : Naive.parts 1 = Reviewed.parts 1 := rfl

/-- The two implementations trust a different result of VeriFast each. -/
theorem tool_results_differ :
    Naive.implementation.result ≠ Reviewed.implementation.result := by
  decide

end LanderCalls
