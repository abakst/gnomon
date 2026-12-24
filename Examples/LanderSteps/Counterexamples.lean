import Examples.LanderSteps.Claims

/-!
# lander with steps: two behaviors with a shutdown above the surface

A reviewer reads the two theorems at the end, and the two behaviors.

- `latch_not_adequate`: the latching design is not adequate with the
  reviewed domain knowledge. The timing part does not help.
- `filter_needs_pass_short`: without `Function.pass_short`, the filtering
  design is not adequate.
- `filter_needs_timing`: the function part of the filtering design alone is
  not adequate. Its behavior is `still`: the software issues no call.

Each behavior is a lasso: a list of states, then a loop of states with no
end. A statement about each instant is true for a lasso, if it is true at
each instant of the list and of one turn of the loop (`Lasso.all`). Lean
decides that.
-/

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
  call : Fn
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

def idle : Snap := ⟨false, false, false, false, false, false, false, false, false, .wait_period⟩

/-- The state at each instant. -/
def snap (n : Nat) : Snap :=
  if n < l.pre.length then l.pre.getD n idle
  else l.loop.getD ((n - l.pre.length) % l.loop.length) idle

/-- The behavior. -/
def trace : Trace Sig := fun n => stateOf (l.snap n)

/-- The histories before each instant: of the calls, and of the function part
for each design. -/
structure Gh where
  h : Hist
  latch : Calls
  filter : Calls
  deriving DecidableEq

def gh (n : Nat) : Gh :=
  ⟨histRun l.trace n, callsRun true l.trace n, callsRun false l.trace n⟩

def Gh.next (g : Gh) (s : Snap) : Gh :=
  ⟨g.h.next s.call s.cbit s.rbit s.period, g.latch.next true s.call s.cbit s.result s.rbit,
    g.filter.next false s.call s.cbit s.result s.rbit⟩

theorem gh_succ (n : Nat) : l.gh (n + 1) = (l.gh n).next (l.snap n) := rfl

variable (hP : 0 < l.loop.length)
include hP

theorem snap_period {n : Nat} (hn : l.pre.length ≤ n) :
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

theorem gh_period (j : Nat) :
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
  exact at_ (P := fun x => Q (l.gh x)) (show n ≤ l.pre.length + j + n * l.loop.length by omega)
    (by rw [rep]; exact hj)

end Lasso

/-! ## The checks of one step -/

/-- The statements about the drivers, the engines and the clock, the function
part, and the lander, for one step: `h` and `c` are the histories before the
state `s'`, and `s` is the state before `s'`. In the two behaviors the lander
is never on the surface. -/
def StepOK (h : Hist) (c : Calls) (s s' : Snap) : Prop :=
  (h.returned s'.rbit = true → h.busy = true ∧ (h.fn = Fn.read_sensor → s'.result = s'.sensor) ∧
      (h.fn = Fn.below_40m → s'.result = s'.low) ∧ (h.fn = Fn.engine_cutoff → s'.cutoff = true)) ∧
    (s.cutoff = false ∧ s'.cutoff = true → h.pending = true ∧ h.fn = Fn.engine_cutoff) ∧
    (h.ticked s'.period = true → h.waiting = true ∨ h.long = true) ∧
    (c.called s'.cbit = true ∧ s'.call = Fn.engine_cutoff →
      c.st.seen = true ∧ c.st.low = true) ∧
    (c.called s'.cbit = true ∧ s'.call = Fn.wait_period →
      c.st.readSensor = true ∧ c.st.readRadar = true ∧
        (c.st.seen = true ∧ c.st.low = true → c.st.cut = true)) ∧
    s.landed = false ∧ (s.sensor = true → s.deploying = true) ∧
    (s.deploying = true → s.low = false) ∧ (s.low = true → s'.low = true)

instance (h : Hist) (c : Calls) (s s' : Snap) : Decidable (StepOK h c s s') := by
  unfold StepOK
  infer_instance

/-- The safety statements of the timing part, for one step. -/
def TimingOK (h : Hist) (s' : Snap) : Prop :=
  (h.called s'.cbit = true → h.pending = false ∧ h.repeats s'.call = false) ∧
    (h.ticked s'.period = true → h.waiting = true)

instance (h : Hist) (s' : Snap) : Decidable (TimingOK h s') := by
  unfold TimingOK
  infer_instance

/-- What the checks give for a lasso. -/
structure Lasso.Good (l : Lasso) (keep : Bool) : Prop where
  world : WorldW (system l.trace)
  drivers : DriversW l.trace
  engine : EngineW l.trace
  clock : ClockW l.trace
  reply : ReplyW l.trace
  function : FunctionB keep l.trace

namespace Lasso

/-- The checks of a lasso give the statements, for the design `keep`. The
argument `deploys` says that the legs deploy only in the list, and
`slow` is `World.slow_descent`, which is not a statement about one step. -/
theorem good (l : Lasso) (keep : Bool) (hP : 0 < l.loop.length)
    (per : l.gh (l.pre.length + l.loop.length) = l.gh l.pre.length)
    (chk : ∀ n, n < l.pre.length + l.loop.length →
      StepOK ((l.gh n).next (l.snap n)).h
        (if keep = true then ((l.gh n).next (l.snap n)).latch
          else ((l.gh n).next (l.snap n)).filter) (l.snap n) (l.snap (n + 1)))
    (first : (l.snap 0).cutoff = false)
    (awake : ∃ j, (l.gh (l.pre.length + j)).h.waiting = false)
    (free : ∃ j, (l.gh (l.pre.length + j)).h.busy = false)
    (slow : SlowDescent (system l.trace)) : l.Good keep := by
  have ok := l.all hP per
    (fun g s s' => StepOK (g.next s).h
      (if keep = true then (g.next s).latch else (g.next s).filter) s s') chk
  have calls : ∀ n, callsRun keep l.trace (n + 1) =
      if keep = true then ((l.gh n).next (l.snap n)).latch
      else ((l.gh n).next (l.snap n)).filter := by
    intro n
    cases keep <;> rfl
  have air : ∀ n, l.trace n landed = false := fun n => (ok n).2.2.2.2.2.1
  refine ⟨⟨⟨⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => (ok n).2.2.2.2.2.2.2.2 h⟩,
      fun n h => (ok n).2.2.2.2.2.2.1 h.1, fun n h => (ok n).2.2.2.2.2.2.2.1 h⟩, slow, first⟩,
    driversW_iff.mpr fun n => ?_, fun n => ?_, ⟨fun n => ?_, ?_⟩, ?_, ⟨fun n h => ?_, fun n h => ?_⟩⟩
  · have h : l.trace n landed = true := h
    rw [air n] at h
    exact Bool.noConfusion h
  · have h : l.trace n landed = true := h
    rw [air n] at h
    exact Bool.noConfusion h
  · have h : l.trace n landed = true := h
    rw [air n] at h
    exact Bool.noConfusion h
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
    | zero => exact absurd h.1 (by simp [callsRun, Calls.called])
    | succ n =>
      rw [calls] at h ⊢
      exact (ok n).2.2.2.1 h
  · cases n with
    | zero => exact absurd h.1 (by simp [callsRun, Calls.called])
    | succ n =>
      rw [calls] at h ⊢
      exact (ok n).2.2.2.2.1 h

end Lasso

/-! ## The latching design -/

local notation "T" => true
local notation "F" => false

/-- **The loss, with a software of the latching design.**

| Instant | Step |
|---|---|
| 1, 2 | `wait_period`, and the period ends |
| 3 | call of `read_sensor`. The legs deploy: `sensor` is true |
| 4 | the call returns true |
| 5, 6 | `below_40m` returns false |
| 7, 8 | `wait_period`, and the period ends. The radar senses 40 m |
| 9, 10 | `read_sensor` returns false |
| 11, 12 | `below_40m` returns true |
| 13 | call of `engine_cutoff`: the software kept the report of instant 4 |
| 14 | the engines shut down. The lander is not on the surface |
| 15 to 17 | the call returns, `wait_period`, and the period ends |

Then two passes with no end: the lander does not come to the surface. -/
def loss : Lasso where
  pre := [
    --  landed deploying sensor low cutoff result rbit period cbit call
    ⟨F, F, F, F, F, F, F, F, F, .wait_period⟩,
    ⟨F, F, F, F, F, F, F, F, T, .wait_period⟩,
    ⟨F, F, F, F, F, F, F, T, T, .wait_period⟩,
    ⟨F, T, T, F, F, F, F, T, F, .read_sensor⟩,
    ⟨F, T, T, F, F, T, T, T, F, .read_sensor⟩,
    ⟨F, F, F, F, F, T, T, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, F, .wait_period⟩,
    ⟨F, F, F, T, F, F, F, F, F, .wait_period⟩,
    ⟨F, F, F, T, F, F, F, F, T, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, F, T, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, F, F, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, F, F, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, F, .wait_period⟩,
    ⟨F, F, F, T, T, T, T, T, F, .wait_period⟩]
  loop := [
    ⟨F, F, F, T, T, T, T, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, F, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, F, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, T, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, T, T, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, T, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, T, F, .wait_period⟩,
    ⟨F, F, F, T, T, T, F, F, F, .wait_period⟩,
    ⟨F, F, F, T, T, T, F, F, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, F, .wait_period⟩,
    ⟨F, F, F, T, T, T, T, T, F, .wait_period⟩]

set_option maxRecDepth 100000 in
theorem loss_period : loss.gh (loss.pre.length + loss.loop.length) = loss.gh loss.pre.length := by
  decide

theorem loss_slow : SlowDescent (system loss.trace) := by
  intro n hd k hk
  have hd : (loss.snap n).deploying = true := hd
  show (loss.snap (n + k)).low = false
  by_cases hn : n < 18
  · rcases (by decide : ∀ n < 18, (loss.snap n).deploying = true → n = 3 ∨ n = 4) n hn hd with
      rfl | rfl
    · by_cases hk5 : k < 5
      · exact (by decide : ∀ k < 5, (loss.snap (3 + k)).low = false) k hk5
      · have h : (loss.snap (3 + 5)).period = (loss.snap 3).period := hk 5 (by omega)
        exact absurd h (by decide)
    · by_cases hk4 : k < 4
      · exact (by decide : ∀ k < 4, (loss.snap (4 + k)).low = false) k hk4
      · have h : (loss.snap (4 + 4)).period = (loss.snap 4).period := hk 4 (by omega)
        exact absurd h (by decide)
  · have := (by decide : ∀ s ∈ loss.loop, s.deploying = false) _
      (loss.snap_mem (by decide) (n := n) (show 18 ≤ n by omega))
    rw [this] at hd
    exact Bool.noConfusion hd

set_option maxRecDepth 100000 in
theorem loss_good : loss.Good true :=
  Lasso.good loss true (by decide) loss_period (by decide) rfl ⟨0, by decide⟩ ⟨0, by decide⟩
    loss_slow

set_option maxRecDepth 100000 in
/-- `loss` satisfies the specification of the timing part and
`Function.pass_short`: each pass is inside one period. -/
theorem loss_timing : TimingS loss.trace := by
  have tm := loss.all (by decide) loss_period (fun g s s' => TimingOK (g.next s).h s')
    (by decide)
  refine ⟨fun n h => ?_, fun n h => ?_, ?_⟩
  · cases n with
    | zero => exact absurd h (not_called_zero _)
    | succ n => exact ((tm n).1 h).1
  · cases n with
    | zero => exact absurd h (not_called_zero _)
    | succ n => exact ((tm n).1 h).2
  · exact loss.often (by decide) loss_period (fun g => g.h.waiting = true) 7 (by decide)

/-- **The design that flew is not adequate with the reviewed domain
knowledge.** `loss` satisfies the domain knowledge of the software, the
function part of the latching design with `Function.pass_short`, and the
specification of the timing part. The software keeps the report of instant 4. In the next period the
radar senses 40 m, and the engines shut down at instant 14. The lander is not
on the surface. The timing part does not help. -/
theorem latch_not_adequate (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, loss.trace⟩ : M) stmts
        (software.W ∪ (FunctionPart.latch.lift FunctionPart.refinement).R ∪
          timing.solution.S) ∧
      ¬Holds (⟨i, loss.trace⟩ : M) stmts software.R ∧
      ¬Holds (⟨i, loss.trace⟩ : M) stmts (endToEnd.R.map refinement.key) := by
  have g := loss_good
  obtain ⟨tp, ps⟩ := (timingS_iff_parts _).mp loss_timing
  refine ⟨(holds_union _ _ _ _).mpr ⟨(holds_union _ _ _ _).mpr
      ⟨(software_iff _).mpr ⟨g.world, g.drivers, g.engine, g.clock, g.reply⟩,
        (latch_iff _).mpr ⟨g.function, ps⟩⟩, (timingP_iff _).mpr tp⟩,
    fun h => ?_, fun h => ?_⟩
  · have d := (design_iff _).mp h
    have h₂ : (loss.snap 14).sensor = true := (d.only 14 rfl).2
    exact absurd h₂ (by decide)
  · have r := (LanderSteps.mission_iff _).mp ((lifted_iff _ _).mp h)
    have h₂ : (loss.snap 14).landed = true := r.noEarly 14 rfl
    exact absurd h₂ (by decide)

/-! ## The filtering design without `Function.pass_short` -/

/-- **A late pass of the filtering design.**

| Instant | Step |
|---|---|
| 1, 2 | `wait_period`, and the period ends |
| 3, 4 | `read_sensor` returns true: the legs deploy |
| 5, 6 | a second call of `read_sensor`. It returns false |
| 7 | the period ends in the pass. The radar senses 40 m |
| 8, 9 | `below_40m` returns true |
| 10 | call of `engine_cutoff`: the report of instant 4 is of this pass |
| 11 | the engines shut down. The lander is not on the surface |
| 12 to 14 | the call returns, `wait_period`, and the period ends |

Then two passes with no end. The clock statement permits the tick of
instant 7: the pass has two calls of `read_sensor`. -/
def late : Lasso where
  pre := [
    --  landed deploying sensor low cutoff result rbit period cbit call
    ⟨F, F, F, F, F, F, F, F, F, .wait_period⟩,
    ⟨F, F, F, F, F, F, F, F, T, .wait_period⟩,
    ⟨F, F, F, F, F, F, F, T, T, .wait_period⟩,
    ⟨F, T, T, F, F, F, F, T, F, .read_sensor⟩,
    ⟨F, T, T, F, F, T, T, T, F, .read_sensor⟩,
    ⟨F, F, F, F, F, T, T, T, T, .read_sensor⟩,
    ⟨F, F, F, F, F, F, F, T, T, .read_sensor⟩,
    ⟨F, F, F, T, F, F, F, F, T, .read_sensor⟩,
    ⟨F, F, F, T, F, F, F, F, F, .below_40m⟩,
    ⟨F, F, F, T, F, T, T, F, F, .below_40m⟩,
    ⟨F, F, F, T, F, T, T, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, F, F, .wait_period⟩,
    ⟨F, F, F, T, T, T, F, T, F, .wait_period⟩]
  loop := [
    ⟨F, F, F, T, T, T, F, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, T, T, .wait_period⟩,
    ⟨F, F, F, T, T, T, F, F, T, .wait_period⟩,
    ⟨F, F, F, T, T, T, F, F, F, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, F, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, T, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, T, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, F, .wait_period⟩,
    ⟨F, F, F, T, T, T, F, T, F, .wait_period⟩]

set_option maxRecDepth 100000 in
theorem late_period : late.gh (late.pre.length + late.loop.length) = late.gh late.pre.length := by
  decide

theorem late_slow : SlowDescent (system late.trace) := by
  intro n hd k hk
  have hd : (late.snap n).deploying = true := hd
  show (late.snap (n + k)).low = false
  by_cases hn : n < 15
  · rcases (by decide : ∀ n < 15, (late.snap n).deploying = true → n = 3 ∨ n = 4) n hn hd with
      rfl | rfl
    · by_cases hk4 : k < 4
      · exact (by decide : ∀ k < 4, (late.snap (3 + k)).low = false) k hk4
      · have h : (late.snap (3 + 4)).period = (late.snap 3).period := hk 4 (by omega)
        exact absurd h (by decide)
    · by_cases hk3 : k < 3
      · exact (by decide : ∀ k < 3, (late.snap (4 + k)).low = false) k hk3
      · have h : (late.snap (4 + 3)).period = (late.snap 4).period := hk 3 (by omega)
        exact absurd h (by decide)
  · have := (by decide : ∀ s ∈ late.loop, s.deploying = false) _
      (late.snap_mem (by decide) (n := n) (show 15 ≤ n by omega))
    rw [this] at hd
    exact Bool.noConfusion hd

set_option maxRecDepth 100000 in
theorem late_good : late.Good false :=
  Lasso.good late false (by decide) late_period (by decide) rfl ⟨0, by decide⟩ ⟨0, by decide⟩
    late_slow

set_option maxRecDepth 100000 in
/-- `late` satisfies the specification of the timing part. -/
theorem late_timing : TimingP late.trace := by
  have tm := late.all (by decide) late_period
    (fun g s s' => (g.next s).h.called s'.cbit = true → (g.next s).h.pending = false)
    (by decide)
  refine ⟨fun n h => ?_, ?_⟩
  · cases n with
    | zero => exact absurd h (not_called_zero _)
    | succ n => exact tm n h
  · exact late.often (by decide) late_period (fun g => g.h.waiting = true) 5 (by decide)

/-- **The filtering design needs `Function.pass_short`.** `late` satisfies
the domain knowledge of the software, the two other statements of the
function part, and the specification of the timing part. Its first pass has
two calls of `read_sensor`, so the schedule permits a tick in it: the period
ends at instant 7, between the reads. The engines shut down at instant 11,
and the lander is not on the surface. -/
theorem filter_needs_pass_short (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, late.trace⟩ : M) stmts (software.W ∪ filterOnly ∪ timing.solution.S) ∧
      ¬Holds (⟨i, late.trace⟩ : M) stmts passOnly ∧
      ¬TimingB late.trace ∧
      ¬Holds (⟨i, late.trace⟩ : M) stmts software.R := by
  have g := late_good
  refine ⟨(holds_union _ _ _ _).mpr ⟨(holds_union _ _ _ _).mpr
      ⟨(software_iff _).mpr ⟨g.world, g.drivers, g.engine, g.clock, g.reply⟩,
        (filterOnly_iff _).mpr g.function⟩, (timingP_iff _).mpr late_timing⟩,
    fun s => ?_, fun b => ?_, fun h => ?_⟩
  · have ps : PassShort late.trace := (passOnly_iff _).mp s
    exact absurd ((passShort_iff _).mp ps 5 (by decide)) (by decide)
  · exact absurd (b.waits 7 (by decide)) (by decide)
  · have d := (design_iff _).mp h
    have h₂ : (late.snap 11).sensor = true := (d.only 11 rfl).2
    exact absurd h₂ (by decide)

/-! ## The filtering design without the timing part -/

/-- **The filtering design needs the timing part.** In `still` the lander is
on the surface, the sensor reports contact, the radar has sensed 40 m, and
the software issues no call. `still` satisfies the domain knowledge of the
software and the function part: no statement of the function part says that
the software issues a call. It does not satisfy the specification of the
timing part (`passes_recur`). The engines are never shut down. -/
theorem filter_needs_timing (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, still⟩ : M) stmts (software.W ∪ function.solution.S) ∧
      ¬Holds (⟨i, still⟩ : M) stmts timing.solution.S ∧
      ¬Holds (⟨i, still⟩ : M) stmts software.R := by
  obtain ⟨w, d, e, c, r, f, ps⟩ := still_spec
  refine ⟨(holds_union _ _ _ _).mpr
      ⟨(software_iff _).mpr ⟨w, d, e, c, r⟩, (filter_iff _).mpr ⟨f, ps⟩⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := ((timingP_iff _).mp h).recur 0
    have hp := ((Hist.waiting_iff _).mp hk).1
    rw [still_not_pending] at hp
    exact Bool.noConfusion hp
  · obtain ⟨k, hk⟩ := ((design_iff _).mp h).later 0 ⟨rfl, rfl⟩
    exact Bool.noConfusion (show false = true from hk)

end LanderSteps.Architecture
