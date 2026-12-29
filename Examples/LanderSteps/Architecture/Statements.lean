module

public import Examples.LanderSteps.Architecture.Model
public import Examples.LanderSteps.System.Statements

/-!
# lander with steps: the statements of the architecture level in ordinary Lean

A reviewer does not need to read this file.

- `histRun`, `callsRun`: the ghosts as functions of a behavior.
- `DriversW`, `EngineW`, `ClockW`, `ReplyW`, `FunctionB`, `TimingP`, `TimingB`:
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
@[expose] public def histRun (t : Trace Sig) : Nat → TimingHistory
  | 0 => {}
  | n + 1 => TimingHistory.next (histRun t n) (t n call) (t n cbit) (t n rbit) (t n period)

/-- The history of the function part before the state `n`. -/
@[expose] public def callsRun (design : Design) (t : Trace Sig) : Nat → FunctionHistory
  | 0 => {}
  | n + 1 => FunctionHistory.next design (callsRun design t n) (t n call) (t n cbit) (t n result) (t n rbit)

/-- The history of the machine statement before the state `n`. -/
@[expose] public def machRun (design : Design) (t : Trace Sig) : Nat → MachineHistory
  | 0 => {}
  | n + 1 => MachineHistory.next design (machRun design t n) (t n call) (t n cbit) (t n result) (t n rbit)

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

theorem ghist_latch (t : Trace Sig) : ghist latchStep (functionView t) = callsRun Latching.design t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_filter (t : Trace Sig) : ghist filterStep (functionView t) = callsRun Filtering.design t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_latchMachine (t : Trace Sig) :
    ghist latchMachineStep (functionView t) = machRun Latching.design t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_filterMachine (t : Trace Sig) :
    ghist filterMachineStep (functionView t) = machRun Filtering.design t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

/-! ## The statements in ordinary Lean -/

/-- The drivers: `Drivers`. -/
public structure DriversW (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).driverReturned (t n rbit) = true → (histRun t n).busy = true
  sensor : ∀ n, (histRun t n).driverReturned (t n rbit) = true ∧ (histRun t n).lastAction = SoftwareAction.call .read_sensor →
    t n result = t n sensor
  low : ∀ n, (histRun t n).driverReturned (t n rbit) = true ∧ (histRun t n).lastAction = SoftwareAction.call .below_40m →
    t n result = t n low
  cutoff : ∀ n, (histRun t n).driverReturned (t n rbit) = true ∧ (histRun t n).lastAction = SoftwareAction.call .engine_cutoff →
    t n cutoff = true

/-- The engines: `Engine`. -/
@[expose] public def EngineW (t : Trace Sig) : Prop :=
  ∀ n, (histRun t n).hasPrev = true ∧ cutRun t n = false ∧ t n cutoff = true →
    (histRun t n).pending = true ∧ (histRun t n).lastAction = SoftwareAction.call .engine_cutoff

/-- The clock: `Clock`. -/
public structure ClockW (t : Trace Sig) : Prop where
  inPass : ∀ n, (histRun t n).ticked (t n period) = true →
    (histRun t n).waiting = true
  runs : ∀ n, ∃ k, (histRun t (n + k)).waiting = false

/-- Each call returns: `Reply`. -/
@[expose] public def ReplyW (t : Trace Sig) : Prop :=
  ∀ n, ∃ k, (histRun t (n + k)).busy = false

/-- The function part, for a design: what a call needs from the ghost. -/
public structure FunctionB (design : Design) (t : Trace Sig) : Prop where
  cutNeeds : ∀ n, (callsRun design t n).softwareActed (t n cbit) = true ∧ t n call = SoftwareAction.call .engine_cutoff →
    (callsRun design t n).memory.sawContact = true ∧ (callsRun design t n).memory.sawLow = true
  pass : ∀ n, (callsRun design t n).softwareActed (t n cbit) = true ∧ t n call = SoftwareAction.endPass →
    (callsRun design t n).memory.readSensor = true ∧ (callsRun design t n).memory.readRadar = true ∧
      ((callsRun design t n).memory.sawContact = true ∧ (callsRun design t n).memory.sawLow = true →
        (callsRun design t n).memory.cutThisPass = true)

/-- The specification of the timing part. -/
public structure TimingP (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).softwareActed (t n cbit) = true → (histRun t n).pending = false
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

/-- What the schedule and `TimingP` give: no entry function is open
at each tick. -/
public structure TimingB (t : Trace Sig) : Prop where
  legal : ∀ n, (histRun t n).softwareActed (t n cbit) = true → (histRun t n).pending = false
  waits : ∀ n, (histRun t n).ticked (t n period) = true → (histRun t n).waiting = true
  recur : ∀ n, ∃ k, (histRun t (n + k)).waiting = true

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
    latchFollows, filterFollows] at *)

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

public theorem filter_iff : Holds m ctx.stmts function.R ↔ FunctionB Filtering.design m.behavior := by
  refine (function_lifted m FunctionPart.reviewed.R).trans ?_
  unfold FunctionPart.reviewed
  unfold_function
  simp only [ghist_filter]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-! ## The machine statement

`MachineB` is the machine statement in ordinary Lean. `machineB_iff` is the
proof that the machine implements the specification: a behavior follows the
machine exactly when it satisfies the two statements of the function
part. -/

/-- The machine statement: each action of the software has the guard of the
machine. -/
@[expose] public def MachineB (design : Design) (t : Trace Sig) : Prop :=
  ∀ n, (machRun design t n).softwareActed (t n cbit) = true →
    (machine design).allows (machRun design t n).state ((machRun design t n).machineEvent (t n call)) = true

/-- An action is allowed with the ghost `g`: the guards of the machine. -/
@[expose] public def allowed (g : SoftwareMemory) : SoftwareAction → Bool
  | .call .engine_cutoff => g.sawContact && g.sawLow
  | .endPass => g.readSensor && g.readRadar && (!(g.sawContact && g.sawLow) || g.cutThisPass)
  | .call .read_sensor => true
  | .call .below_40m => true

/-- **The function part is true exactly when each action is allowed.** -/
theorem allowed_iff (design : Design) (t : Trace Sig) :
    FunctionB design t ↔ ∀ n, (callsRun design t n).softwareActed (t n cbit) = true →
      allowed (callsRun design t n).memory (t n call) = true := by
  constructor
  · intro h n hn
    generalize hc : t n call = c
    rcases c with _ | (_ | _ | _)
    · have := h.pass n ⟨hn, hc⟩
      simp only [allowed]
      cases hs : (callsRun design t n).memory.sawContact <;> cases hl : (callsRun design t n).memory.sawLow <;>
        simp_all
    · rfl
    · rfl
    · have := h.cutNeeds n ⟨hn, hc⟩
      simp [allowed, this.1, this.2]
  · intro h
    refine ⟨fun n hc => ?_, fun n hc => ?_⟩
    · have := h n hc.1
      rw [hc.2] at this
      simpa only [allowed, Bool.and_eq_true] using this
    · have := h n hc.1
      rw [hc.2] at this
      simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      refine ⟨this.1.1, this.1.2, fun hsl => ?_⟩
      rcases this.2 with h' | h'
      · rw [hsl.1, hsl.2] at h'; exact Bool.noConfusion h'
      · exact h'

/-- **The ghost of the machine is the ghost of the function part**, at each
instant. -/
theorem machRun_eq (design : Design) (t : Trace Sig) (n : Nat) :
    (machRun design t n).hasPrev = (callsRun design t n).hasPrev ∧
      (machRun design t n).prevCbit = (callsRun design t n).prevCbit ∧
      (machRun design t n).prevRbit = (callsRun design t n).prevRbit ∧
      (machRun design t n).lastAction = (callsRun design t n).lastAction ∧
      (machRun design t n).state = (callsRun design t n).memory := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    have mc : (machRun design t n).softwareActed (t n cbit) = (callsRun design t n).softwareActed (t n cbit) := by
      simp only [PrevCallBit.softwareActed, a, b]
    have mr : (machRun design t n).driverReturned (t n rbit) =
        (callsRun design t n).driverReturned (t n rbit) := by
      simp only [PrevWireBits.driverReturned, a, c]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · simp only [machRun, callsRun, MachineHistory.next, FunctionHistory.next, mc, d]
    · simp only [machRun, callsRun, MachineHistory.next, FunctionHistory.next, MachineHistory.events,
        mc, mr, d, e]
      cases (callsRun design t n).softwareActed (t n cbit) <;>
        cases (callsRun design t n).driverReturned (t n rbit) <;>
        rcases t n call with _ | (_ | _ | _) <;>
        rcases hf : (callsRun design t n).lastAction with _ | (_ | _ | _) <;>
        simp [DarkCorners.ContractVerifier.Machine.steps,
          DarkCorners.ContractVerifier.Machine.step, MachineHistory.machineEvent, machine,
          SoftwareMemory.afterCall, SoftwareMemory.afterReturn]

theorem allows_act (design : Design) (g : MachineHistory) (f : SoftwareAction) :
    (machine design).allows g.state (g.machineEvent f) = allowed g.state f := by
  rcases f with _ | (_ | _ | _) <;>
    simp [MachineHistory.machineEvent, DarkCorners.ContractVerifier.Machine.allows, machine, allowed]

/-- **The machine implements the specification.** A behavior follows the
machine exactly when it satisfies the statements of the function part. -/
public theorem machineB_iff (design : Design) (t : Trace Sig) :
    MachineB design t ↔ FunctionB design t := by
  rw [allowed_iff]
  refine forall_congr' fun n => ?_
  obtain ⟨a, b, -, -, e⟩ := machRun_eq design t n
  have mc : (machRun design t n).softwareActed (t n cbit) = (callsRun design t n).softwareActed (t n cbit) := by
    simp only [PrevCallBit.softwareActed, a, b]
  rw [mc, allows_act, e]

/-- The machine statement of the filtering design at this level. -/
public abbrev filterMachineOnly : List ctx.K :=
  ({↑Function.filter_machine} : List FunctionPart.ctx.K).map FunctionPart.refinement.key

/-- The machine statement of the latching design at this level. -/
public abbrev latchMachineOnly : List ctx.K :=
  ({↑Function.latch_machine} : List FunctionPart.ctx.K).map FunctionPart.refinement.key

public theorem filterMachine_iff : Holds m ctx.stmts filterMachineOnly ↔ MachineB Filtering.design m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_filterMachine]
  exact Iff.rfl

public theorem latchMachine_iff : Holds m ctx.stmts latchMachineOnly ↔ MachineB Latching.design m.behavior := by
  refine (function_lifted m _).trans ?_
  unfold_function
  simp only [ghist_latchMachine]
  exact Iff.rfl

public theorem latch_iff :
    Holds m ctx.stmts (FunctionPart.latch.lift FunctionPart.refinement).R ↔
      FunctionB Latching.design m.behavior := by
  refine (function_lifted m FunctionPart.latch.R).trans ?_
  unfold FunctionPart.latch
  unfold_function
  simp only [ghist_latch]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
public theorem adequate_of_holds {P : Problem ctx} {S : Solution ctx.K}
    (h : ∀ m : M, Holds m ctx.stmts (P.W ∪ S.S) → Holds m ctx.stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

end LanderSteps.Architecture
