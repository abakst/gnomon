module

public import Examples.LanderSteps.Architecture.Consistency.Programs

/-!
# lander with steps: a behavior as a list of states

A lasso is a list of states, then a loop of states with no end. A statement
about each instant is true for a lasso, if it is true at each instant of the
list and of one turn of the loop (`Lasso.all`). Lean decides that.

`Lasso.good` gives the domain knowledge of the software and the function
part from checks that Lean decides. `Findings/Counterexamples.lean` and `Architecture/Witnesses/Descent.lean`
use it.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps.Architecture

/-- A state, as a record. -/
structure Snap where
  landed : Bool
  deploying : Bool
  sensor : Bool
  low : Bool
  cutoff : Bool
  result : Bool
  rbit : Bool
  period : Bool
  cbit : Bool
  call : SoftwareAction
  deriving DecidableEq

/-- The state of a record. -/
def stateOf (s : Snap) : State Sig := fun p =>
  match p with
  | ⟨.body, .landed⟩ => s.landed
  | ⟨.legs, .deploying⟩ => s.deploying
  | ⟨.legs, .sensor⟩ => s.sensor
  | ⟨.radar, .low⟩ => s.low
  | ⟨.engine, .cutoff⟩ => s.cutoff
  | ⟨.drivers, .result⟩ => s.result
  | ⟨.drivers, .rbit⟩ => s.rbit
  | ⟨.clock, .period⟩ => s.period
  | ⟨.software, .cbit⟩ => s.cbit
  | ⟨.software, .call⟩ => s.call

/-- A list of states, then a loop of states. -/
structure Lasso where
  pre : List Snap
  loop : List Snap

namespace Lasso

variable (l : Lasso)

def idle : Snap := ⟨false, false, false, false, false, false, false, false, false, .endPass⟩

/-- The state at each instant. -/
def snap (n : Nat) : Snap :=
  if n < l.pre.length then l.pre.getD n idle
  else l.loop.getD ((n - l.pre.length) % l.loop.length) idle

/-- The behavior. -/
def trace : Trace Sig := fun n => stateOf (l.snap n)

/-- The histories before each instant: of the calls, and of the function part
for each design. -/
structure Gh where
  h : TimingHistory
  latch : FunctionHistory
  filter : FunctionHistory
  deriving DecidableEq

def gh (n : Nat) : Gh :=
  ⟨histRun l.trace n, callsRun .latching l.trace n, callsRun .filtering l.trace n⟩

def Gh.next (g : Gh) (s : Snap) : Gh :=
  ⟨g.h.next s.call s.cbit s.rbit s.period, g.latch.next .latching s.call s.cbit s.result s.rbit,
    g.filter.next .filtering s.call s.cbit s.result s.rbit⟩

private theorem gh_succ (n : Nat) : l.gh (n + 1) = (l.gh n).next (l.snap n) := rfl

variable (hP : 0 < l.loop.length)
include hP

private theorem snap_period {n : Nat} (hn : l.pre.length ≤ n) :
    l.snap (n + l.loop.length) = l.snap n := by
  unfold snap
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show n + l.loop.length - l.pre.length = n - l.pre.length + l.loop.length by omega,
    Nat.add_mod_right]

theorem snap_mem {n : Nat} (hn : l.pre.length ≤ n) : l.snap n ∈ l.loop := by
  unfold snap
  rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ hP), Option.getD_some]
  exact List.getElem_mem _

variable (per : l.gh (l.pre.length + l.loop.length) = l.gh l.pre.length)
include per

private theorem gh_period (j : Nat) :
    l.gh (l.pre.length + j + l.loop.length) = l.gh (l.pre.length + j) := by
  induction j with
  | zero => exact per
  | succ j ih =>
    rw [show l.pre.length + (j + 1) + l.loop.length = l.pre.length + j + l.loop.length + 1 by
      omega, gh_succ, ih, l.snap_period hP (by omega)]
    rfl

/-- A statement about each step is true, if it is true at each step of the
list and of one turn of the loop. -/
theorem all (C : Gh → Snap → Snap → Prop)
    (chk : ∀ n, n < l.pre.length + l.loop.length → C (l.gh n) (l.snap n) (l.snap (n + 1))) :
    ∀ n, C (l.gh n) (l.snap n) (l.snap (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < l.pre.length + l.loop.length
    · exact chk n h
    · obtain ⟨j, rfl⟩ : ∃ j, n = l.pre.length + j + l.loop.length :=
        ⟨n - l.pre.length - l.loop.length, by omega⟩
      rw [l.gh_period hP per j, l.snap_period hP (by omega),
        show l.pre.length + j + l.loop.length + 1 = l.pre.length + j + 1 + l.loop.length by
          omega, l.snap_period hP (by omega)]
      exact ih (l.pre.length + j) (by omega)

/-- A statement about the history is true again and again, if it is true at
one instant of the loop. -/
theorem often (Q : Gh → Prop) (j : Nat) (hj : Q (l.gh (l.pre.length + j))) :
    ∀ n, ∃ k, Q (l.gh (n + k)) := by
  have rep : ∀ c, l.gh (l.pre.length + j + c * l.loop.length) = l.gh (l.pre.length + j) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show l.pre.length + j + (c + 1) * l.loop.length =
        l.pre.length + (j + c * l.loop.length) + l.loop.length by rw [Nat.succ_mul]; omega,
        l.gh_period hP per, ← Nat.add_assoc, ih]
  intro n
  have le : n ≤ n * l.loop.length := Nat.le_mul_of_pos_right n hP
  exact Instant.later (P := fun x => Q (l.gh x)) (show n ≤ l.pre.length + j + n * l.loop.length by omega)
    (by rw [rep]; exact hj)

end Lasso

/-! ## The checks of one step -/

/-- The statements about the drivers, the engines and the clock, the function
part, and the lander, for one step: `h` and `c` are the histories before the
state `s'`, and `s` is the state before `s'`. -/
def StepOK (h : TimingHistory) (c : FunctionHistory) (s s' : Snap) : Prop :=
  (h.driverReturned s'.rbit = true → h.busy = true ∧ (h.lastAction = SoftwareAction.read_sensor → s'.result = s'.sensor) ∧
      (h.lastAction = SoftwareAction.below_40m → s'.result = s'.low) ∧ (h.lastAction = SoftwareAction.engine_cutoff → s'.cutoff = true)) ∧
    (s.cutoff = false ∧ s'.cutoff = true → h.pending = true ∧ h.lastAction = SoftwareAction.engine_cutoff) ∧
    (h.ticked s'.period = true → h.waiting = true ∨ h.repeatedCall = true) ∧
    (c.softwareActed s'.cbit = true ∧ s'.call = SoftwareAction.engine_cutoff →
      c.memory.sawContact = true ∧ c.memory.sawLow = true) ∧
    (c.softwareActed s'.cbit = true ∧ s'.call = SoftwareAction.endPass →
      c.memory.readSensor = true ∧ c.memory.readRadar = true ∧
        (c.memory.sawContact = true ∧ c.memory.sawLow = true → c.memory.cutThisPass = true)) ∧
    (s.landed = true → s.sensor = true) ∧ (s.landed = true → s.low = true) ∧
    (s.landed = true → s'.landed = true) ∧
    (s.sensor = true ∧ s.landed = false → s.deploying = true) ∧
    (s.deploying = true → s.low = false) ∧ (s.low = true → s'.low = true)

instance (h : TimingHistory) (c : FunctionHistory) (s s' : Snap) : Decidable (StepOK h c s s') := by
  unfold StepOK
  infer_instance

/-- The safety statements of the timing part, for one step. -/
def TimingOK (h : TimingHistory) (s' : Snap) : Prop :=
  (h.softwareActed s'.cbit = true → h.pending = false ∧ h.alreadyCalled s'.call = false) ∧
    (h.ticked s'.period = true → h.waiting = true)

instance (h : TimingHistory) (s' : Snap) : Decidable (TimingOK h s') := by
  unfold TimingOK
  infer_instance

/-- What the checks give for a lasso. -/
structure Lasso.Good (l : Lasso) (kind : DesignKind) : Prop where
  world : WorldW (system l.trace)
  drivers : DriversW l.trace
  engine : EngineW l.trace
  clock : ClockW l.trace
  reply : ReplyW l.trace
  function : FunctionB kind l.trace

namespace Lasso

/-- The checks of a lasso give the statements, for the design `kind`. The
argument `deploys` says that the legs deploy only in the list, and
`slow` is `World.slow_descent`, which is not a statement about one step. -/
theorem good (l : Lasso) (kind : DesignKind) (hP : 0 < l.loop.length)
    (per : l.gh (l.pre.length + l.loop.length) = l.gh l.pre.length)
    (chk : ∀ n, n < l.pre.length + l.loop.length →
      StepOK ((l.gh n).next (l.snap n)).h
        (if kind = .latching then ((l.gh n).next (l.snap n)).latch
          else ((l.gh n).next (l.snap n)).filter) (l.snap n) (l.snap (n + 1)))
    (first : (l.snap 0).cutoff = false)
    (awake : ∃ j, (l.gh (l.pre.length + j)).h.waiting = false)
    (free : ∃ j, (l.gh (l.pre.length + j)).h.busy = false)
    (slow : SlowDescent (system l.trace)) : l.Good kind := by
  have ok := l.all hP per
    (fun g s s' => StepOK (g.next s).h
      (if kind = .latching then (g.next s).latch else (g.next s).filter) s s') chk
  have calls : ∀ n, callsRun kind l.trace (n + 1) =
      if kind = .latching then ((l.gh n).next (l.snap n)).latch
      else ((l.gh n).next (l.snap n)).filter := by
    intro n
    cases kind <;> rfl
  have w := fun n => (ok n).2.2.2.2.2
  refine ⟨⟨⟨⟨fun n h => (w n).1 h, fun n h => (w n).2.1 h, fun n h => (w n).2.2.1 h,
        fun n h => (w n).2.2.2.2.2 h⟩,
      fun n h => (w n).2.2.2.1 h, fun n h => (w n).2.2.2.2.1 h⟩, slow, first⟩,
    driversW_iff.mpr fun n => ?_, fun n => ?_, ⟨fun n => ?_, ?_⟩, ?_, ⟨fun n h => ?_, fun n h => ?_⟩⟩
  · cases n with
    | zero => exact driversAt_zero _
    | succ n => exact fun hr => (ok n).1 hr
  · cases n with
    | zero => exact engineAt_zero _
    | succ n => exact fun h => (ok n).2.1 ⟨h.2.1, h.2.2⟩
  · cases n with
    | zero => exact inPassAt_zero _
    | succ n => exact fun h => (ok n).2.2.1 h
  · obtain ⟨j, hj⟩ := awake
    exact l.often hP per (fun g => g.h.waiting = false) j hj
  · obtain ⟨j, hj⟩ := free
    exact l.often hP per (fun g => g.h.busy = false) j hj
  · cases n with
    | zero => exact absurd h.1 (by simp [callsRun, PrevCallBit.softwareActed])
    | succ n =>
      rw [calls] at h ⊢
      exact (ok n).2.2.2.1 h
  · cases n with
    | zero => exact absurd h.1 (by simp [callsRun, PrevCallBit.softwareActed])
    | succ n =>
      rw [calls] at h ⊢
      exact (ok n).2.2.2.2.1 h

end Lasso

end LanderSteps.Architecture
