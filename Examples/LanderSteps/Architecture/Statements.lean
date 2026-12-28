module

public import Examples.LanderSteps.Architecture.Model
public import Examples.LanderSteps.System.Statements

/-!
# lander with steps: the statements of the architecture level in ordinary Lean

A reviewer does not need to read this file.

- `histRun`, `callsRun`: the ghosts as functions of a behavior.
- `DriversW`, `EngineW`, `ClockW`, `ReplyW`, `FunctionB`, `TimingS`, `TimingB`:
  the statements in ordinary Lean.
-/

open DarkCorners

namespace LanderSteps.Architecture

public abbrev M := Structure Sig (Trace Sig)

/-- The behavior of the system level that a behavior of this level gives. -/
public abbrev system (t : Trace Sig) : Trace LanderSteps.Sig :=
  Restrict.restrict diagramRefinement.hom t

/-- What the function part sees of a behavior of this level. -/
public abbrev functionView (t : Trace Sig) : Trace FunctionPart.Sig :=
  Restrict.restrict FunctionPart.diagramRefinement.hom t

/-- What the timing part sees of a behavior of this level. -/
public abbrev timingView (t : Trace Sig) : Trace TimingPart.Sig :=
  Restrict.restrict TimingPart.diagramRefinement.hom t

/-! ## The ghosts as functions of a behavior -/

/-- The history of the calls before the state `n`. -/
@[expose] public def histRun (t : Trace Sig) : Nat → Hist
  | 0 => {}
  | n + 1 => Hist.next (histRun t n) (t n call) (t n cbit) (t n rbit) (t n period)

/-- The history of the function part before the state `n`. -/
@[expose] public def callsRun (kind : DesignKind) (t : Trace Sig) : Nat → Calls
  | 0 => {}
  | n + 1 => Calls.next kind (callsRun kind t n) (t n call) (t n cbit) (t n result) (t n rbit)

/-- The calls of the present pass before the state `n`. -/
@[expose] public def passRun (t : Trace Sig) : Nat → Pass
  | 0 => {}
  | n + 1 => Pass.next (passRun t n) (t n call) (t n cbit)

/-- The history of the machine statement before the state `n`. -/
@[expose] public def machRun (kind : DesignKind) (t : Trace Sig) : Nat → MHist
  | 0 => {}
  | n + 1 => MHist.next kind (machRun kind t n) (t n call) (t n cbit) (t n result) (t n rbit)

/-- `cutoff` in the state before the state `n`. -/
@[expose] public def cutRun (t : Trace Sig) : Nat → Bool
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

theorem ghist_latch (t : Trace Sig) : ghist latchStep (functionView t) = callsRun .latching t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_filter (t : Trace Sig) : ghist filterStep (functionView t) = callsRun .filtering t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_pass (t : Trace Sig) : ghist passStep (functionView t) = passRun t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_latchMachine (t : Trace Sig) :
    ghist latchMachineStep (functionView t) = machRun .latching t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_filterMachine (t : Trace Sig) :
    ghist filterMachineStep (functionView t) = machRun .filtering t := by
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
public structure DriversW (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).returned (t n rbit) = true → (histRun t n).busy = true
  sensor : ∀ n, (histRun t n).returned (t n rbit) = true ∧ (histRun t n).fn = Fn.read_sensor →
    t n result = t n sensor
  low : ∀ n, (histRun t n).returned (t n rbit) = true ∧ (histRun t n).fn = Fn.below_40m →
    t n result = t n low
  cutoff : ∀ n, (histRun t n).returned (t n rbit) = true ∧ (histRun t n).fn = Fn.engine_cutoff →
    t n cutoff = true

/-- The engines: `Engine`. -/
@[expose] public def EngineW (t : Trace Sig) : Prop :=
  ∀ n, (histRun t n).started = true ∧ cutRun t n = false ∧ t n cutoff = true →
    (histRun t n).pending = true ∧ (histRun t n).fn = Fn.engine_cutoff

/-- The clock: `Clock`. -/
public structure ClockW (t : Trace Sig) : Prop where
  inPass : ∀ n, (histRun t n).ticked (t n period) = true →
    (histRun t n).waiting = true ∨ (histRun t n).long = true
  runs : ∀ n, ∃ k, (histRun t (n + k)).waiting = false

/-- Each call returns: `Reply`. -/
@[expose] public def ReplyW (t : Trace Sig) : Prop :=
  ∀ n, ∃ k, (histRun t (n + k)).busy = false

/-- The function part, for a design: what a call needs from the ghost. -/
public structure FunctionB (kind : DesignKind) (t : Trace Sig) : Prop where
  cutNeeds : ∀ n, (callsRun kind t n).called (t n cbit) = true ∧ t n call = Fn.engine_cutoff →
    (callsRun kind t n).st.seen = true ∧ (callsRun kind t n).st.low = true
  pass : ∀ n, (callsRun kind t n).called (t n cbit) = true ∧ t n call = Fn.finish →
    (callsRun kind t n).st.readSensor = true ∧ (callsRun kind t n).st.readRadar = true ∧
      ((callsRun kind t n).st.seen = true ∧ (callsRun kind t n).st.low = true →
        (callsRun kind t n).st.cut = true)

/-- `Function.pass_short`: a pass has at most one call of each driver
function. -/
@[expose] public def PassShort (t : Trace Sig) : Prop :=
  ∀ n, (passRun t n).called (t n cbit) = true → (passRun t n).repeats (t n call) = false

/-- The specification of the timing part. -/
public structure TimingP (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).pending = false
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

/-- The specification of the timing part, and `Function.pass_short` in the
words of the history `Hist`. -/
public structure TimingS (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).pending = false
  short : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).repeats (t n call) = false
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

/-- What the schedule and `TimingS` give: no entry function is open
at each tick. -/
public structure TimingB (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).called (t n cbit) = true → (histRun t n).pending = false
  waits : ∀ n, (histRun t n).ticked (t n period) = true → (histRun t n).waiting = true
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

/-- `Function.pass_short` says the same in the words of the two histories. -/
public theorem passShort_iff (t : Trace Sig) : PassShort t ↔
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
public theorem timingS_iff_parts (t : Trace Sig) : TimingS t ↔ TimingP t ∧ PassShort t :=
  ⟨fun s => ⟨⟨s.legal, s.recur⟩, (passShort_iff t).mpr s.short⟩,
    fun ⟨p, s⟩ => ⟨p.legal, (passShort_iff t).mp s, p.recur⟩⟩

local macro "unfold_architecture" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    newStmts, Table.sum, Drivers.stmt, Engine.stmt,
    legalReturner, returnsSensor, returnsLow, returnsAfterCutoff, cutoffOnlyOnCall] at *)

/-- Unfold the statements of the function part, in its context. -/
local macro "unfold_function" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, FunctionPart.functionStmt, prohibition, passComplete,
    passShort, latchFollows, filterFollows] at *)

/-- Unfold the statements of the timing part, in its context. -/
local macro "unfold_timing" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, TimingPart.scheduleStmt, TimingPart.clockStmt,
    TimingPart.replyStmt, TimingPart.timingStmt, passFits, clockRuns, driversReturn,
    legalCaller, passesRecur] at *)

section
variable (m : M)

/-- Statements of the system level are true in a behavior of this level
exactly when they are true in its restriction. -/
public theorem lifted_iff (ks : List LanderSteps.ctx.K) :
    Holds m ctx.stmts (ks.map refinement.key) ↔
      Holds (⟨m.interpretation.restrict diagramRefinement.hom, system m.behavior⟩ : LanderSteps.M)
        LanderSteps.ctx.stmts ks :=
  refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

/-- Statements of the function part are true in a behavior of this level
exactly when they are true in what the part sees of it. -/
public theorem function_lifted (ks : List FunctionPart.ctx.K) :
    Holds m ctx.stmts (ks.map FunctionPart.refinement.key) ↔
      Holds (⟨m.interpretation.restrict FunctionPart.diagramRefinement.hom,
          functionView m.behavior⟩ : Structure FunctionPart.Sig (Trace FunctionPart.Sig))
        FunctionPart.ctx.stmts ks :=
  FunctionPart.refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

/-- The same for the timing part. -/
public theorem timing_lifted (ks : List TimingPart.ctx.K) :
    Holds m ctx.stmts (ks.map TimingPart.refinement.key) ↔
      Holds (⟨m.interpretation.restrict TimingPart.diagramRefinement.hom,
          timingView m.behavior⟩ : Structure TimingPart.Sig (Trace TimingPart.Sig))
        TimingPart.ctx.stmts ks :=
  TimingPart.refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

public theorem world_iff : Holds m ctx.stmts (endToEnd.W.map refinement.key) ↔ WorldW (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.world_iff _)

public theorem design_iff :
    Holds m ctx.stmts (design.S.map refinement.key) ↔
      FilterDesign (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.design_iff _)

public theorem naive_iff :
    Holds m ctx.stmts (Naive.endToEnd.W.map refinement.key) ↔ NaiveW (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.naive_iff _)

public theorem latchDesign_iff :
    Holds m ctx.stmts (Naive.design.S.map refinement.key) ↔ LatchDesign (system m.behavior) :=
  (lifted_iff m _).trans (LanderSteps.latchDesign_iff _)

theorem drivers_iff :
    Holds m ctx.stmts {↑Drivers.legal_returner, ↑Drivers.returns_sensor, ↑Drivers.returns_low,
      ↑Drivers.returns_after_cutoff} ↔ DriversW m.behavior := by
  unfold_architecture
  simp only [ghist_hist]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem engine_iff : Holds m ctx.stmts {↑Engine.cutoff_only_on_call} ↔ EngineW m.behavior := by
  unfold_architecture
  simp only [ghist_engineHist]
  exact Iff.rfl

theorem clock_iff :
    Holds m ctx.stmts {↑Schedule.pass_fits, ↑Clock.clock_runs} ↔ ClockW m.behavior := by
  have e : ({↑Schedule.pass_fits, ↑Clock.clock_runs} : List ctx.K) =
      ({↑Schedule.pass_fits, ↑Clock.clock_runs} : List TimingPart.ctx.K).map
        TimingPart.refinement.key := by
    decide
  rw [e, timing_lifted]
  unfold_timing
  simp only [ghist_timing]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem reply_iff : Holds m ctx.stmts {↑Reply.drivers_return} ↔ ReplyW m.behavior := by
  have e : ({↑Reply.drivers_return} : List ctx.K) =
      ({↑Reply.drivers_return} : List TimingPart.ctx.K).map TimingPart.refinement.key := by
    decide
  rw [e, timing_lifted]
  unfold_timing
  simp only [ghist_timing]
  exact Iff.rfl

public theorem inside_iff : Holds m ctx.stmts insideControl ↔
    DriversW m.behavior ∧ EngineW m.behavior ∧ ClockW m.behavior ∧ ReplyW m.behavior := by
  have e : insideControl = ({↑Drivers.legal_returner, ↑Drivers.returns_sensor,
      ↑Drivers.returns_low, ↑Drivers.returns_after_cutoff} : List ctx.K) ∪
      ({↑Engine.cutoff_only_on_call} ∪ ({↑Schedule.pass_fits, ↑Clock.clock_runs} ∪
        {↑Reply.drivers_return})) := by
    decide
  rw [e, holds_union, holds_union, holds_union, drivers_iff, engine_iff, clock_iff, reply_iff]

public theorem timingW_iff : Holds m ctx.stmts timing.W ↔ ClockW m.behavior ∧ ReplyW m.behavior := by
  have e : timing.W = ({↑Schedule.pass_fits, ↑Clock.clock_runs} : List ctx.K) ∪
      {↑Reply.drivers_return} := by
    decide
  rw [e, holds_union, clock_iff, reply_iff]

public theorem timingP_iff : Holds m ctx.stmts timing.solution.S ↔ TimingP m.behavior := by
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

public theorem filter_iff : Holds m ctx.stmts function.R ↔
    FunctionB .filtering m.behavior ∧ PassShort m.behavior := by
  refine (function_lifted m FunctionPart.reviewed.R).trans ?_
  unfold FunctionPart.reviewed
  unfold_function
  simp only [ghist_filter, ghist_pass]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, (passShort_parts _).mp c⟩,
    fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, (passShort_parts _).mpr c⟩⟩

/-- The two statements of the filtering design, without
`Function.pass_short`. -/
public abbrev filterOnly : List ctx.K :=
  ({↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete} :
    List FunctionPart.ctx.K).map FunctionPart.refinement.key

/-- `Function.pass_short` at this level. -/
public abbrev passOnly : List ctx.K :=
  ({↑Function.pass_short} : List FunctionPart.ctx.K).map FunctionPart.refinement.key

public theorem filterOnly_iff : Holds m ctx.stmts filterOnly ↔ FunctionB .filtering m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_filter]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

public theorem passOnly_iff : Holds m ctx.stmts passOnly ↔ PassShort m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_pass]
  exact passShort_parts _

/-! ## The machine statement

`MachineB` is the machine statement in ordinary Lean. `machineB_iff` is the
proof that the machine implements the specification: a behavior follows the
machine exactly when it satisfies the three statements of the function
part. -/

/-- The machine statement: each action of the software has the guard of the
machine. -/
@[expose] public def MachineB (kind : DesignKind) (t : Trace Sig) : Prop :=
  ∀ n, (machRun kind t n).called (t n cbit) = true →
    (machine kind).allows (machRun kind t n).run ((machRun kind t n).act (t n call)) = true

/-- An action is allowed with the ghosts `g` and `p`: the guards of the
machine, as a function of the ghosts of the function part. -/
@[expose] public def allowed (g : St) (p : Pass) : Fn → Bool
  | .engine_cutoff => g.seen && g.low && !p.cut
  | .finish => g.readSensor && g.readRadar && (!(g.seen && g.low) || g.cut)
  | .read_sensor => !p.sensor
  | .below_40m => !p.radar

theorem pass_called (kind : DesignKind) (t : Trace Sig) (n : Nat) (b : Bool) :
    (passRun t n).called b = (callsRun kind t n).called b := by
  cases n <;> rfl

/-- **The function part is true exactly when each action is allowed.** -/
theorem allowed_iff (kind : DesignKind) (t : Trace Sig) :
    FunctionB kind t ∧ PassShort t ↔ ∀ n, (callsRun kind t n).called (t n cbit) = true →
      allowed (callsRun kind t n).st (passRun t n) (t n call) = true := by
  have ec := pass_called kind t
  constructor
  · intro ⟨h, ps⟩ n hn
    have r := ps n (by rw [ec]; exact hn)
    generalize hc : t n call = c at r ⊢
    cases c
    · have := h.pass n ⟨hn, hc⟩
      simp only [allowed]
      cases hs : (callsRun kind t n).st.seen <;> cases hl : (callsRun kind t n).st.low <;>
        simp_all
    · simpa [allowed, Pass.repeats] using r
    · simpa [allowed, Pass.repeats] using r
    · have := h.cutNeeds n ⟨hn, hc⟩
      simp only [Pass.repeats] at r
      simp [allowed, this.1, this.2, r]
  · intro h
    refine ⟨⟨fun n hc => ?_, fun n hc => ?_⟩, fun n hn => ?_⟩
    · have := h n hc.1
      rw [hc.2] at this
      simp only [allowed, Bool.and_eq_true] at this
      exact this.1
    · have := h n hc.1
      rw [hc.2] at this
      simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      refine ⟨this.1.1, this.1.2, fun hsl => ?_⟩
      rcases this.2 with h' | h'
      · rw [hsl.1, hsl.2] at h'; exact Bool.noConfusion h'
      · exact h'
    · have := h n (by rw [← ec]; exact hn)
      generalize t n call = c at this ⊢
      cases c <;> simp_all [allowed, Pass.repeats]

set_option maxHeartbeats 2000000 in
/-- **The ghost of the machine is the ghosts of the function part**, at each
instant: the wires and `St` of `Calls`, and the calls of the two reads of
`Pass`. The call of `engine_cutoff` of `Pass` is `cut` of `St`. -/
theorem machRun_eq (kind : DesignKind) (t : Trace Sig) (n : Nat) :
    (machRun kind t n).started = (callsRun kind t n).started ∧
      (machRun kind t n).cbit = (callsRun kind t n).cbit ∧
      (machRun kind t n).rbit = (callsRun kind t n).rbit ∧
      (machRun kind t n).fn = (callsRun kind t n).fn ∧
      ((machRun kind t n).run.seen = (callsRun kind t n).st.seen ∧
        (machRun kind t n).run.low = (callsRun kind t n).st.low ∧
        (machRun kind t n).run.cut = (callsRun kind t n).st.cut ∧
        (machRun kind t n).run.sensor.complete = (callsRun kind t n).st.readSensor ∧
        (machRun kind t n).run.radar.complete = (callsRun kind t n).st.readRadar) ∧
      (machRun kind t n).run.sensor.called = (passRun t n).sensor ∧
      (machRun kind t n).run.radar.called = (passRun t n).radar ∧
      (callsRun kind t n).st.cut = (passRun t n).cut := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c, d, ⟨e₁, e₂, e₃, e₄, e₅⟩, f, g, h⟩ := ih
    have pc := pass_called kind t n (t n cbit)
    have mc : (machRun kind t n).called (t n cbit) = (callsRun kind t n).called (t n cbit) := by
      simp only [MHist.called, Calls.called, a, b]
    have mr : (machRun kind t n).returned (t n rbit) =
        (callsRun kind t n).returned (t n rbit) := by
      simp only [MHist.returned, Calls.returned, a, c]
    refine ⟨rfl, rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [machRun, callsRun, MHist.next, Calls.next, mc, d]
    all_goals
      simp only [machRun, callsRun, passRun, MHist.next, Calls.next, Pass.next, MHist.events,
        mc, mr, pc, d]
      cases kind <;> cases (callsRun _ t n).called (t n cbit) <;>
        cases (callsRun _ t n).returned (t n rbit) <;>
        cases t n call <;> cases hf : (callsRun _ t n).fn <;>
        simp [DarkCorners.ContractVerifier.Machine.steps,
          DarkCorners.ContractVerifier.Machine.step, MHist.act, Fn.driver?, machine,
          St.call, St.ret, St.nextPass, Run.nextPass,
          e₁, e₂, e₃, e₄, e₅, f, g, h]

/-- The ghost `St` that says the same as the ghost of the machine. -/
@[expose] public def Run.st (g : Run) : St :=
  ⟨g.seen, g.low, g.sensor.complete, g.radar.complete, g.cut⟩

theorem allows_act (kind : DesignKind) (g : MHist) (f : Fn) :
    (machine kind).allows g.run (g.act f) =
      allowed g.run.st ⟨true, false, g.run.sensor.called, g.run.radar.called, g.run.cut⟩ f := by
  cases f <;> simp [MHist.act, Fn.driver?, DarkCorners.ContractVerifier.Machine.allows, machine,
    allowed, Run.st]

/-- **The machine implements the specification.** A behavior follows the
machine exactly when it satisfies the statements of the function part. -/
public theorem machineB_iff (kind : DesignKind) (t : Trace Sig) :
    MachineB kind t ↔ FunctionB kind t ∧ PassShort t := by
  rw [allowed_iff]
  refine forall_congr' fun n => ?_
  obtain ⟨a, b, -, -, ⟨e₁, e₂, e₃, e₄, e₅⟩, f, g, h⟩ := machRun_eq kind t n
  have mc : (machRun kind t n).called (t n cbit) = (callsRun kind t n).called (t n cbit) := by
    simp only [MHist.called, Calls.called, a, b]
  rw [mc, allows_act]
  have : allowed (machRun kind t n).run.st
      ⟨true, false, (machRun kind t n).run.sensor.called, (machRun kind t n).run.radar.called,
        (machRun kind t n).run.cut⟩ (t n call) =
      allowed (callsRun kind t n).st (passRun t n) (t n call) := by
    cases t n call <;> simp [allowed, Run.st, e₁, e₂, e₃, e₄, e₅, f, g, h]
  rw [this]

/-- The machine statement of the filtering design at this level. -/
public abbrev filterMachineOnly : List ctx.K :=
  ({↑Function.filter_machine} : List FunctionPart.ctx.K).map FunctionPart.refinement.key

/-- The machine statement of the latching design at this level. -/
public abbrev latchMachineOnly : List ctx.K :=
  ({↑Function.latch_machine} : List FunctionPart.ctx.K).map FunctionPart.refinement.key

public theorem filterMachine_iff : Holds m ctx.stmts filterMachineOnly ↔ MachineB .filtering m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_filterMachine]
  exact Iff.rfl

public theorem latchMachine_iff : Holds m ctx.stmts latchMachineOnly ↔ MachineB .latching m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_latchMachine]
  exact Iff.rfl

public theorem latch_iff :
    Holds m ctx.stmts (FunctionPart.latch.lift FunctionPart.refinement).R ↔
      FunctionB .latching m.behavior ∧ PassShort m.behavior := by
  refine (function_lifted m FunctionPart.latch.R).trans ?_
  unfold FunctionPart.latch
  unfold_function
  simp only [ghist_latch, ghist_pass]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, (passShort_parts _).mp c⟩,
    fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, (passShort_parts _).mpr c⟩⟩

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
public theorem adequate_of_holds {P : Problem ctx} {S : Solution ctx.K}
    (h : ∀ m : M, Holds m ctx.stmts (P.W ∪ S.S) → Holds m ctx.stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

end LanderSteps.Architecture
