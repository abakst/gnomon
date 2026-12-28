module

public import Examples.LanderSteps.Architecture.Witnesses.Lasso

/-!
# lander with steps: a descent with no false report

One behavior of the architecture level, as a lasso (`Architecture/Witnesses/Lasso.lean`), for the
naive development. A reviewer reads the table of `calm` and `calm_spec`.

- `calm_spec`: the behavior satisfies the naive domain knowledge, the
  statements about the drivers, the engines, the schedule and the clock, the
  function part of the latching design, and the specification of the timing
  part. `Naive.lean` uses it to show that the hypotheses of
  the end-to-end claim of the naive development can be true together.

The naive domain knowledge permits no false report of the sensor. So this
behavior is `descent` (`Architecture/Witnesses/Descent.lean`) with no deployment of the legs.
-/

open DarkCorners

namespace LanderSteps.Architecture

local notation "T" => true
local notation "F" => false

/-- **A descent with no false report, with a software of the latching
design.**

| Instants | Pass | What occurs |
|---|---|---|
| 1 to 16 | 1, 2 | in each pass `read_sensor` and `below_40m` return false: no command |
| 17 | 3 | the radar senses 40 m |
| 18 to 23 | 3 | `read_sensor` returns false, `below_40m` returns true: no command |
| 24 | 4 | the lander is on the surface: `sensor` is true |
| 25 to 28 | 4 | `read_sensor` and `below_40m` return true |
| 29, 30 | 4 | call of `engine_cutoff`, and the engines shut down |
| 31 to 33 | 4 | the call returns; the entry function returns, the platform calls `step` |

Then two passes with no end: the software calls `engine_cutoff` in each
pass. -/
@[expose] public def calm : Lasso where
  pre := [
    --  landed deploying sensor low cutoff result rbit period cbit call
    ⟨F, F, F, F, F, F, F, F, F, .endPass⟩,
    ⟨F, F, F, F, F, F, F, F, T, .endPass⟩,
    ⟨F, F, F, F, F, F, F, T, T, .endPass⟩,
    ⟨F, F, F, F, F, F, F, T, F, .read_sensor⟩,
    ⟨F, F, F, F, F, F, T, T, F, .read_sensor⟩,
    ⟨F, F, F, F, F, F, T, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, F, .endPass⟩,
    ⟨F, F, F, F, F, F, F, F, F, .endPass⟩,
    ⟨F, F, F, F, F, F, F, F, F, .endPass⟩,
    ⟨F, F, F, F, F, F, F, F, T, .read_sensor⟩,
    ⟨F, F, F, F, F, F, T, F, T, .read_sensor⟩,
    ⟨F, F, F, F, F, F, T, F, T, .read_sensor⟩,
    ⟨F, F, F, F, F, F, T, F, F, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, F, F, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, F, T, .endPass⟩,
    ⟨F, F, F, F, F, F, F, T, T, .endPass⟩,
    ⟨F, F, F, T, F, F, F, T, T, .endPass⟩,
    ⟨F, F, F, T, F, F, F, T, F, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, T, F, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, T, T, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, T, T, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, T, F, .endPass⟩,
    ⟨F, F, F, T, F, T, F, F, F, .endPass⟩,
    ⟨T, F, T, T, F, T, F, F, F, .endPass⟩,
    ⟨T, F, T, T, F, T, F, F, T, .read_sensor⟩,
    ⟨T, F, T, T, F, T, T, F, T, .read_sensor⟩,
    ⟨T, F, T, T, F, T, T, F, F, .below_40m⟩,
    ⟨T, F, T, T, F, T, F, F, F, .below_40m⟩,
    ⟨T, F, T, T, F, T, F, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, F, .endPass⟩,
    ⟨T, F, T, T, T, T, T, T, F, .endPass⟩]
  loop := [
    ⟨T, F, T, T, T, T, T, T, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, F, T, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, F, T, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, T, T, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, T, T, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, F, T, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, F, T, F, .endPass⟩,
    ⟨T, F, T, T, T, T, F, F, F, .endPass⟩,
    ⟨T, F, T, T, T, T, F, F, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, T, F, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, T, F, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, F, F, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, F, .endPass⟩,
    ⟨T, F, T, T, T, T, T, T, F, .endPass⟩]

set_option maxRecDepth 100000 in
theorem calm_period :
    calm.gh (calm.pre.length + calm.loop.length) = calm.gh calm.pre.length := by
  decide

set_option maxRecDepth 100000 in
/-- The legs do not deploy in `calm`. -/
theorem calm_no_deploy (n : Nat) : (calm.snap n).deploying = false :=
  calm.all (by decide) calm_period (fun _ s _ => s.deploying = false) (by decide) n

theorem calm_slow : SlowDescent (system calm.trace) := by
  intro n hd
  have hd : (calm.snap n).deploying = true := hd
  rw [calm_no_deploy n] at hd
  exact Bool.noConfusion hd

set_option maxRecDepth 100000 in
theorem calm_good : calm.Good .latching :=
  Lasso.good calm .latching (by decide) calm_period (by decide) rfl ⟨0, by decide⟩
    ⟨0, by decide⟩ calm_slow

set_option maxRecDepth 100000 in
/-- `calm` satisfies the specification of the timing part and
`Function.pass_short`. -/
theorem calm_timing : TimingS calm.trace := by
  have tm := calm.all (by decide) calm_period (fun g s s' => TimingOK (g.next s).h s')
    (by decide)
  refine ⟨fun n h => ?_, fun n h => ?_, ?_⟩
  · cases n with
    | zero => exact absurd h (not_called_zero _)
    | succ n => exact ((tm n).1 h).1
  · cases n with
    | zero => exact absurd h (not_called_zero _)
    | succ n => exact ((tm n).1 h).2
  · exact calm.often (by decide) calm_period (fun g => g.h.waiting = true) 7 (by decide)

set_option maxRecDepth 100000 in
/-- In `calm` the sensor reports contact only at contact. -/
theorem calm_only_contact (n : Nat) :
    (calm.snap n).sensor = true → (calm.snap n).landed = true :=
  calm.all (by decide) calm_period (fun _ s _ => s.sensor = true → s.landed = true)
    (by decide) n

/-- **The descent with no false report satisfies each statement of the
software level of the naive development.** The naive domain knowledge, the
statements about the drivers, the engines, the schedule and the clock, the
returns, the function part of the latching design with `Function.pass_short`,
and the specification of the timing part. -/
public theorem calm_spec : NaiveW (system calm.trace) ∧ DriversW calm.trace ∧
    EngineW calm.trace ∧ ClockW calm.trace ∧ ReplyW calm.trace ∧
    FunctionB .latching calm.trace ∧ PassShort calm.trace ∧ TimingP calm.trace :=
  have g := calm_good
  have tm := (timingS_iff_parts _).mp calm_timing
  ⟨⟨g.world.reviewed.surface, calm_only_contact, g.world.run⟩, g.drivers, g.engine, g.clock,
    g.reply, g.function, tm.2, tm.1⟩

end LanderSteps.Architecture
