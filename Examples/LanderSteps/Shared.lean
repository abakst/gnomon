module

public import DarkCorners.Evidence
public import Examples.LanderSteps.System.Model
public import Examples.LanderSteps.System.Proofs
public import Examples.LanderSteps.Architecture.Model
public import Examples.LanderSteps.Claims
public import Examples.LanderSteps.Architecture.Witnesses.Descent
public import Examples.LanderSteps.Architecture.Witnesses.Calm
public import Examples.LanderSteps.Generated

/-!
# lander with steps: what the two developments share

- The four contexts, and models of them that agree (`Agree`, `models`).
- The platform of the function part, and the implementation of the timing
  part (`platform`, `timingPlatform`, `timingOpen`, `timingImplementation`).
- The sentences with their readings, and the interpretation in which each
  sentence means its formula (`allReadings`, `asRead`, `asReadBelow`).

`Reviewed.lean` and `Naive.lean` have the two developments.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps

open Architecture

/-! # The four contexts -/

/-- Two contexts with a different number of phenomena are different. -/
private theorem ne_of_card {Γ Γ' : Context Temporal}
    (h : Fintype.card Γ.signature.Phenomenon ≠ Fintype.card Γ'.signature.Phenomenon) : Γ ≠ Γ' :=
  fun e => h (congrArg (fun Γ : Context Temporal => Fintype.card Γ.signature.Phenomenon) e)

/-- Two contexts with interfaces of different sizes are different. -/
private theorem ne_of_interfaces {Γ Γ' : Context Temporal}
    (h : (Γ.diagram.interfaces.map fun I => I.domains.card) ≠
      Γ'.diagram.interfaces.map fun I => I.domains.card) : Γ ≠ Γ' :=
  fun e => h (congrArg
    (fun Γ : Context Temporal => Γ.diagram.interfaces.map fun I => I.domains.card) e)

private theorem differ : LanderSteps.ctx ≠ Architecture.ctx := ne_of_card (by decide)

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

/-! # The platform, and the implementation of the timing part -/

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

/-- In `asRead`, the sentences of a list hold exactly when their formulas
hold: the two lists are the two sides of a list of readings. -/
theorem asRead_holds (rs : List (ctx.K × ctx.K)) (b : Trace Sig) {told read : List ctx.K}
    (known : ∀ p ∈ rs, p ∈ allReadings := by decide)
    (hf : Keys.Same told (rs.map Prod.fst) := by decide)
    (hs : Keys.Same read (rs.map Prod.snd) := by decide) :
    Holds (⟨asRead, b⟩ : M) ctx.stmts told ↔ Holds (⟨asRead, b⟩ : M) ctx.stmts read :=
  holds_readings _ _ rs (fun p hp => asRead_reads p (known p hp) b) hf hs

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
abbrev JInformal (Γ : Context Temporal) : Justification (Claim Trace Γ) :=
  fun c => ByProof (Γ.Interp Trace) c ⊕ ByText c

/-- The text of each reading. -/
def accepted (c : Claim Trace ctx) : ByText c :=
  "accepted in the review of the model: the formula says what the sentence says"

end LanderSteps
