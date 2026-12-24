import Examples.LanderSteps.Architecture
import Examples.LanderSteps.Proofs

/-!
# lander with steps: the statements of the architecture level in ordinary Lean

A reviewer does not need to read this file.

- `histRun`, `callsRun`: the ghosts as functions of a behavior.
- `DriversW`, `EngineW`, `ClockW`, `ReplyW`, `FunctionB`, `TimingS`, `TimingB`:
  the statements in ordinary Lean.
-/

open DarkCorners

namespace LanderSteps.Architecture

abbrev M := Structure Sig (Trace Sig)

/-- The behavior of the system level that a behavior of this level gives. -/
abbrev system (t : Trace Sig) : Trace LanderSteps.Sig :=
  Restrict.restrict diagramRefinement.hom t

/-- What the function part sees of a behavior of this level. -/
abbrev functionView (t : Trace Sig) : Trace FunctionPart.Sig :=
  Restrict.restrict FunctionPart.diagramRefinement.hom t

/-- What the timing part sees of a behavior of this level. -/
abbrev timingView (t : Trace Sig) : Trace TimingPart.Sig :=
  Restrict.restrict TimingPart.diagramRefinement.hom t

/-! ## The ghosts as functions of a behavior -/

/-- The history of the calls before the state `n`. -/
def histRun (t : Trace Sig) : Nat → Hist
  | 0 => {}
  | n + 1 => Hist.next (histRun t n) (t n call) (t n cbit) (t n rbit) (t n period)

/-- The history of the function part before the state `n`. -/
def callsRun (keep : Bool) (t : Trace Sig) : Nat → Calls
  | 0 => {}
  | n + 1 => Calls.next keep (callsRun keep t n) (t n call) (t n cbit) (t n result) (t n rbit)

/-- The calls of the present pass before the state `n`. -/
def passRun (t : Trace Sig) : Nat → Pass
  | 0 => {}
  | n + 1 => Pass.next (passRun t n) (t n call) (t n cbit)

/-- `cutoff` in the state before the state `n`. -/
def cutRun (t : Trace Sig) : Nat → Bool
  | 0 => false
  | n + 1 => t n cutoff

theorem ghist_hist (t : Trace Sig) : ghist hist t = histRun t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_engineHist (t : Trace Sig) :
    ghist engineHist t = fun n => (histRun t n, cutRun t n) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_timing (t : Trace Sig) : ghist TimingPart.hist (timingView t) = histRun t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_latch (t : Trace Sig) : ghist latchStep (functionView t) = callsRun true t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_filter (t : Trace Sig) : ghist filterStep (functionView t) = callsRun false t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_pass (t : Trace Sig) : ghist passStep (functionView t) = passRun t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

/-- **The history `Pass` is a part of the history `Hist`.** -/
theorem passRun_eq (t : Trace Sig) (n : Nat) :
    (passRun t n).started = (histRun t n).started ∧ (passRun t n).cbit = (histRun t n).cbit ∧
      (passRun t n).sensor = (histRun t n).sensorRead ∧
      (passRun t n).radar = (histRun t n).radarRead ∧ (passRun t n).cut = (histRun t n).cut := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
      (simp only [passRun, histRun, Pass.next, Hist.next, Pass.called, Hist.called, a, b, c, d, e]
       rfl)

/-! ## The statements in ordinary Lean -/

/-- The drivers: `Drivers`. -/
structure DriversW (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).returned (t n rbit) = true → (histRun t n).busy = true
  sensor : ∀ n, (histRun t n).returned (t n rbit) = true ∧ (histRun t n).fn = Fn.read_sensor →
    t n result = t n sensor
  low : ∀ n, (histRun t n).returned (t n rbit) = true ∧ (histRun t n).fn = Fn.below_40m →
    t n result = t n low
  cutoff : ∀ n, (histRun t n).returned (t n rbit) = true ∧ (histRun t n).fn = Fn.engine_cutoff →
    t n cutoff = true

/-- The engines: `Engine`. -/
def EngineW (t : Trace Sig) : Prop :=
  ∀ n, (histRun t n).started = true ∧ cutRun t n = false ∧ t n cutoff = true →
    (histRun t n).pending = true ∧ (histRun t n).fn = Fn.engine_cutoff

/-- The clock: `Clock`. -/
structure ClockW (t : Trace Sig) : Prop where
  inPass : ∀ n, (histRun t n).ticked (t n period) = true →
    (histRun t n).waiting = true ∨ (histRun t n).long = true
  runs : ∀ n, ∃ k, (histRun t (n + k)).waiting = false

/-- Each call returns: `Reply`. -/
def ReplyW (t : Trace Sig) : Prop :=
  ∀ n, ∃ k, (histRun t (n + k)).busy = false

/-- The function part, for a design: what a call needs from the ghost. -/
structure FunctionB (keep : Bool) (t : Trace Sig) : Prop where
  cutNeeds : ∀ n, (callsRun keep t n).called (t n cbit) = true ∧ t n call = Fn.engine_cutoff →
    (callsRun keep t n).st.seen = true ∧ (callsRun keep t n).st.low = true
  pass : ∀ n, (callsRun keep t n).called (t n cbit) = true ∧ t n call = Fn.wait_period →
    (callsRun keep t n).st.readSensor = true ∧ (callsRun keep t n).st.readRadar = true ∧
      ((callsRun keep t n).st.seen = true ∧ (callsRun keep t n).st.low = true →
        (callsRun keep t n).st.cut = true)

/-- `Function.pass_short`: a pass has at most one call of each driver
function. -/
def PassShort (t : Trace Sig) : Prop :=
  ∀ n, (passRun t n).called (t n cbit) = true → (passRun t n).repeats (t n call) = false

/-- The specification of the timing part. -/
structure TimingP (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).pending = false
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

/-- The specification of the timing part, and `Function.pass_short` in the
words of the history `Hist`. -/
structure TimingS (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).pending = false
  short : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).repeats (t n call) = false
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

/-- What the schedule and `TimingS` give: the software is in `wait_period`
at each tick. -/
structure TimingB (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).pending = false
  waits : ∀ n, (histRun t n).ticked (t n period) = true → (histRun t n).waiting = true
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

/-- `Function.pass_short` says the same in the words of the two histories. -/
theorem passShort_iff (t : Trace Sig) : PassShort t ↔
    ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).repeats (t n call) = false := by
  have ec : ∀ n b, (passRun t n).called b = (histRun t n).called b := fun n b => by
    obtain ⟨h₁, h₂, -⟩ := passRun_eq t n
    simp only [Pass.called, Hist.called, h₁, h₂]
  have er : ∀ n f, (passRun t n).repeats f = (histRun t n).repeats f := fun n f => by
    obtain ⟨-, -, h₃, h₄, h₅⟩ := passRun_eq t n
    cases f <;> simp only [Pass.repeats, Hist.repeats, h₃, h₄, h₅]
  constructor
  · intro h n hc
    rw [← er]
    exact h n (by rw [ec]; exact hc)
  · intro h n hc
    rw [er]
    exact h n (by rw [← ec]; exact hc)

/-- The two specifications give `TimingS`, and `TimingS` gives the two. -/
theorem timingS_iff_parts (t : Trace Sig) : TimingS t ↔ TimingP t ∧ PassShort t :=
  ⟨fun s => ⟨⟨s.legal, s.recur⟩, (passShort_iff t).mpr s.short⟩,
    fun ⟨p, s⟩ => ⟨p.legal, (passShort_iff t).mp s, p.recur⟩⟩

local macro "unfold_architecture" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Architecture.stmts, newStmts, Table.sum, Drivers.stmt, Engine.stmt,
    legalReturner, returnsSensor, returnsLow, returnsAfterCutoff, cutoffOnlyOnCall] at *)

/-- Unfold the statements of the function part, in its context. -/
local macro "unfold_function" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    FunctionPart.stmts, Table.sum, FunctionPart.functionStmt, prohibition, passComplete,
    passShort] at *)

/-- Unfold the statements of the timing part, in its context. -/
local macro "unfold_timing" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    TimingPart.stmts, Table.sum, TimingPart.scheduleStmt, TimingPart.clockStmt,
    TimingPart.replyStmt, TimingPart.timingStmt, passFits, clockRuns, driversReturn,
    legalCaller, passesRecur] at *)

section
variable (m : M)

/-- Statements of the system level are true in a behavior of this level
exactly when they are true in its restriction. -/
theorem lifted_iff (ks : Finset LanderSteps.K) :
    Holds m stmts (ks.map refinement.key) ↔
      Holds (⟨m.interpretation.restrict diagramRefinement.hom, system m.behavior⟩ : LanderSteps.M)
        LanderSteps.stmts ks :=
  refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

/-- Statements of the function part are true in a behavior of this level
exactly when they are true in what the part sees of it. -/
theorem function_lifted (ks : Finset FunctionPart.K) :
    Holds m stmts (ks.map FunctionPart.refinement.key) ↔
      Holds (⟨m.interpretation.restrict FunctionPart.diagramRefinement.hom,
          functionView m.behavior⟩ : Structure FunctionPart.Sig (Trace FunctionPart.Sig))
        FunctionPart.stmts ks :=
  FunctionPart.refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

/-- The same for the timing part. -/
theorem timing_lifted (ks : Finset TimingPart.K) :
    Holds m stmts (ks.map TimingPart.refinement.key) ↔
      Holds (⟨m.interpretation.restrict TimingPart.diagramRefinement.hom,
          timingView m.behavior⟩ : Structure TimingPart.Sig (Trace TimingPart.Sig))
        TimingPart.stmts ks :=
  TimingPart.refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

theorem world_iff : Holds m stmts (endToEnd.W.map refinement.key) ↔ WorldW (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.world_iff _)

theorem design_iff :
    Holds m stmts (design.S.map refinement.key) ↔
      FilterDesign (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.design_iff _)

theorem naive_iff :
    Holds m stmts (Naive.endToEnd.W.map refinement.key) ↔ NaiveW (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.naive_iff _)

theorem latchDesign_iff :
    Holds m stmts (Naive.design.S.map refinement.key) ↔ LatchDesign (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.latchDesign_iff _)

theorem drivers_iff :
    Holds m stmts {↑Drivers.legal_returner, ↑Drivers.returns_sensor, ↑Drivers.returns_low,
      ↑Drivers.returns_after_cutoff} ↔ DriversW m.behavior := by
  unfold_architecture
  simp only [ghist_hist]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem engine_iff : Holds m stmts {↑Engine.cutoff_only_on_call} ↔ EngineW m.behavior := by
  unfold_architecture
  simp only [ghist_engineHist]
  exact Iff.rfl

theorem clock_iff :
    Holds m stmts {↑Schedule.pass_fits, ↑Clock.clock_runs} ↔ ClockW m.behavior := by
  have e : ({↑Schedule.pass_fits, ↑Clock.clock_runs} : Finset K) =
      ({↑Schedule.pass_fits, ↑Clock.clock_runs} : Finset TimingPart.K).map
        TimingPart.refinement.key := by
    decide
  rw [e, timing_lifted]
  unfold_timing
  simp only [ghist_timing]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem reply_iff : Holds m stmts {↑Reply.drivers_return} ↔ ReplyW m.behavior := by
  have e : ({↑Reply.drivers_return} : Finset K) =
      ({↑Reply.drivers_return} : Finset TimingPart.K).map TimingPart.refinement.key := by
    decide
  rw [e, timing_lifted]
  unfold_timing
  simp only [ghist_timing]
  exact Iff.rfl

theorem inside_iff : Holds m stmts insideControl ↔
    DriversW m.behavior ∧ EngineW m.behavior ∧ ClockW m.behavior ∧ ReplyW m.behavior := by
  have e : insideControl = ({↑Drivers.legal_returner, ↑Drivers.returns_sensor,
      ↑Drivers.returns_low, ↑Drivers.returns_after_cutoff} : Finset K) ∪
      ({↑Engine.cutoff_only_on_call} ∪ ({↑Schedule.pass_fits, ↑Clock.clock_runs} ∪
        {↑Reply.drivers_return})) := by
    decide
  rw [e, holds_union, holds_union, holds_union, drivers_iff, engine_iff, clock_iff, reply_iff]

theorem timingW_iff : Holds m stmts timing.W ↔ ClockW m.behavior ∧ ReplyW m.behavior := by
  have e : timing.W = ({↑Schedule.pass_fits, ↑Clock.clock_runs} : Finset K) ∪
      {↑Reply.drivers_return} := by
    decide
  rw [e, holds_union, clock_iff, reply_iff]

theorem timingP_iff : Holds m stmts timing.solution.S ↔ TimingP m.behavior := by
  refine (timing_lifted m TimingPart.timing.solution.S).trans ?_
  unfold TimingPart.timing.solution
  unfold_timing
  simp only [ghist_timing]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- The three parts of `Function.pass_short` are `PassShort`. -/
theorem passShort_parts (t : Trace Sig) :
    (∀ n, ((passRun t n).called (t n cbit) = true ∧ t n call = Fn.read_sensor →
        (passRun t n).sensor = false) ∧
      ((passRun t n).called (t n cbit) = true ∧ t n call = Fn.below_40m →
        (passRun t n).radar = false) ∧
      ((passRun t n).called (t n cbit) = true ∧ t n call = Fn.engine_cutoff →
        (passRun t n).cut = false)) ↔ PassShort t := by
  constructor
  · intro h n hc
    obtain ⟨a, b, c⟩ := h n
    generalize hf : t n call = f at a b c ⊢
    cases f
    · rfl
    · exact a ⟨hc, rfl⟩
    · exact b ⟨hc, rfl⟩
    · exact c ⟨hc, rfl⟩
  · intro h n
    refine ⟨fun ⟨hc, hf⟩ => ?_, fun ⟨hc, hf⟩ => ?_, fun ⟨hc, hf⟩ => ?_⟩ <;>
      · have := h n hc
        rw [hf] at this
        exact this

theorem filter_iff : Holds m stmts function.R ↔
    FunctionB false m.behavior ∧ PassShort m.behavior := by
  refine (function_lifted m FunctionPart.reviewed.R).trans ?_
  unfold FunctionPart.reviewed
  unfold_function
  simp only [ghist_filter, ghist_pass]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, (passShort_parts _).mp c⟩,
    fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, (passShort_parts _).mpr c⟩⟩

/-- The two statements of the filtering design, without
`Function.pass_short`. -/
abbrev filterOnly : Finset K :=
  ({↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete} :
    Finset FunctionPart.K).map FunctionPart.refinement.key

/-- `Function.pass_short` at this level. -/
abbrev passOnly : Finset K :=
  ({↑Function.pass_short} : Finset FunctionPart.K).map FunctionPart.refinement.key

theorem filterOnly_iff : Holds m stmts filterOnly ↔ FunctionB false m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_filter]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem passOnly_iff : Holds m stmts passOnly ↔ PassShort m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_pass]
  exact passShort_parts _

theorem latch_iff :
    Holds m stmts (FunctionPart.latch.lift FunctionPart.refinement).R ↔
      FunctionB true m.behavior ∧ PassShort m.behavior := by
  refine (function_lifted m FunctionPart.latch.R).trans ?_
  unfold FunctionPart.latch
  unfold_function
  simp only [ghist_latch, ghist_pass]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, (passShort_parts _).mp c⟩,
    fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, (passShort_parts _).mpr c⟩⟩

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx} {S : Solution K}
    (h : ∀ m : M, Holds m stmts (P.W ∪ S.S) → Holds m stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

end LanderSteps.Architecture
