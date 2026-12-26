import Examples.LanderSteps.Lasso

/-!
# lander with steps: a descent with a landing

One behavior of the architecture level, as a lasso (`Lasso.lean`). A reviewer
reads the table of `descent` and the two theorems at the end.

- `descent_spec`: the behavior satisfies the domain knowledge of the
  software, the function part of the filtering design, and the specification
  of the timing part. `Examples/LanderSteps.lean` uses it to show that the
  hypotheses of the end-to-end claim can be true together.
- `descent_story`: the behavior has a false report of the sensor above 40 m,
  and the engines shut down after the landing and not before.
- `deploy_test_fits_reviewed`: the behavior satisfies the reviewed domain
  knowledge and the test of the legs.
-/

open DarkCorners

namespace LanderSteps.Architecture

local notation "T" => true
local notation "F" => false

/-- **A descent, with a software of the filtering design.**

| Instants | Pass | What occurs |
|---|---|---|
| 1 to 8 | 1 | the entry function returns, the platform calls `step`; `read_sensor` and `below_40m` return false; the entry function returns, the platform calls `step` |
| 9 | 2 | the legs deploy: `sensor` is true |
| 10, 11 | 2 | `read_sensor` returns true: a false report |
| 12 | 2 | the deployment is complete: `sensor` is false |
| 13 to 16 | 2 | `below_40m` returns false: no command. the entry function returns, the platform calls `step` |
| 17 | 3 | the radar senses 40 m |
| 18 to 23 | 3 | `read_sensor` returns false, `below_40m` returns true: no command. The software does not use the report of pass 2 |
| 24 | 4 | the lander is on the surface: `sensor` is true |
| 25 to 28 | 4 | `read_sensor` and `below_40m` return true |
| 29, 30 | 4 | call of `engine_cutoff`, and the engines shut down |
| 31 to 33 | 4 | the call returns; the entry function returns, the platform calls `step` |

Then two passes with no end: the lander is on the surface, the two reads
return true, and the software calls `engine_cutoff` in each pass. -/
def descent : Lasso where
  pre := [
    --  landed deploying sensor low cutoff result rbit period cbit call
    ⟨F, F, F, F, F, F, F, F, F, .finish⟩,
    ⟨F, F, F, F, F, F, F, F, T, .finish⟩,
    ⟨F, F, F, F, F, F, F, T, T, .finish⟩,
    ⟨F, F, F, F, F, F, F, T, F, .read_sensor⟩,
    ⟨F, F, F, F, F, F, T, T, F, .read_sensor⟩,
    ⟨F, F, F, F, F, F, T, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, F, .finish⟩,
    ⟨F, F, F, F, F, F, F, F, F, .finish⟩,
    ⟨F, T, T, F, F, F, F, F, F, .finish⟩,
    ⟨F, T, T, F, F, F, F, F, T, .read_sensor⟩,
    ⟨F, T, T, F, F, T, T, F, T, .read_sensor⟩,
    ⟨F, F, F, F, F, T, T, F, T, .read_sensor⟩,
    ⟨F, F, F, F, F, T, T, F, F, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, F, F, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, F, T, .finish⟩,
    ⟨F, F, F, F, F, F, F, T, T, .finish⟩,
    ⟨F, F, F, T, F, F, F, T, T, .finish⟩,
    ⟨F, F, F, T, F, F, F, T, F, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, T, F, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, T, T, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, T, T, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, T, F, .finish⟩,
    ⟨F, F, F, T, F, T, F, F, F, .finish⟩,
    ⟨T, F, T, T, F, T, F, F, F, .finish⟩,
    ⟨T, F, T, T, F, T, F, F, T, .read_sensor⟩,
    ⟨T, F, T, T, F, T, T, F, T, .read_sensor⟩,
    ⟨T, F, T, T, F, T, T, F, F, .below_40m⟩,
    ⟨T, F, T, T, F, T, F, F, F, .below_40m⟩,
    ⟨T, F, T, T, F, T, F, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, F, .finish⟩,
    ⟨T, F, T, T, T, T, T, T, F, .finish⟩]
  loop := [
    ⟨T, F, T, T, T, T, T, T, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, F, T, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, F, T, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, T, T, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, T, T, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, F, T, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, F, T, F, .finish⟩,
    ⟨T, F, T, T, T, T, F, F, F, .finish⟩,
    ⟨T, F, T, T, T, T, F, F, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, T, F, T, .read_sensor⟩,
    ⟨T, F, T, T, T, T, T, F, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, F, F, F, .below_40m⟩,
    ⟨T, F, T, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨T, F, T, T, T, T, T, F, F, .finish⟩,
    ⟨T, F, T, T, T, T, T, T, F, .finish⟩]

set_option maxRecDepth 100000 in
theorem descent_period :
    descent.gh (descent.pre.length + descent.loop.length) = descent.gh descent.pre.length := by
  decide

/-- The legs deploy at the instants 9, 10 and 11. The period of these
instants ends at instant 16, and the radar senses 40 m at instant 17. -/
theorem descent_slow : SlowDescent (system descent.trace) := by
  intro n hd k hk
  have hd : (descent.snap n).deploying = true := hd
  show (descent.snap (n + k)).low = false
  by_cases hn : n < 34
  · rcases (by decide : ∀ n < 34, (descent.snap n).deploying = true → n = 9 ∨ n = 10 ∨ n = 11)
      n hn hd with rfl | rfl | rfl
    · by_cases hk7 : k < 7
      · exact (by decide : ∀ k < 7, (descent.snap (9 + k)).low = false) k hk7
      · have h : (descent.snap (9 + 7)).period = (descent.snap 9).period := hk 7 (by omega)
        exact absurd h (by decide)
    · by_cases hk6 : k < 6
      · exact (by decide : ∀ k < 6, (descent.snap (10 + k)).low = false) k hk6
      · have h : (descent.snap (10 + 6)).period = (descent.snap 10).period := hk 6 (by omega)
        exact absurd h (by decide)
    · by_cases hk5 : k < 5
      · exact (by decide : ∀ k < 5, (descent.snap (11 + k)).low = false) k hk5
      · have h : (descent.snap (11 + 5)).period = (descent.snap 11).period := hk 5 (by omega)
        exact absurd h (by decide)
  · have := (by decide : ∀ s ∈ descent.loop, s.deploying = false) _
      (descent.snap_mem (by decide) (n := n) (show 34 ≤ n by omega))
    rw [this] at hd
    exact Bool.noConfusion hd

set_option maxRecDepth 100000 in
theorem descent_good : descent.Good false :=
  Lasso.good descent false (by decide) descent_period (by decide) rfl ⟨0, by decide⟩
    ⟨0, by decide⟩ descent_slow

set_option maxRecDepth 100000 in
/-- `descent` satisfies the specification of the timing part and
`Function.pass_short`. -/
theorem descent_timing : TimingS descent.trace := by
  have tm := descent.all (by decide) descent_period (fun g s s' => TimingOK (g.next s).h s')
    (by decide)
  refine ⟨fun n h => ?_, fun n h => ?_, ?_⟩
  · cases n with
    | zero => exact absurd h (not_called_zero _)
    | succ n => exact ((tm n).1 h).1
  · cases n with
    | zero => exact absurd h (not_called_zero _)
    | succ n => exact ((tm n).1 h).2
  · exact descent.often (by decide) descent_period (fun g => g.h.waiting = true) 7 (by decide)

/-- **The descent satisfies each statement of the software level.** The
domain knowledge of the software: the lander, the drivers, the engines, the
schedule and the clock, the returns. The function part of the filtering
design, with `Function.pass_short`. The specification of the timing part. -/
theorem descent_spec : WorldW (system descent.trace) ∧ DriversW descent.trace ∧
    EngineW descent.trace ∧ ClockW descent.trace ∧ ReplyW descent.trace ∧
    FunctionB false descent.trace ∧ PassShort descent.trace ∧ TimingP descent.trace :=
  have g := descent_good
  have tm := (timingS_iff_parts _).mp descent_timing
  ⟨g.world, g.drivers, g.engine, g.clock, g.reply, g.function, tm.2, tm.1⟩

set_option maxRecDepth 100000 in
/-- **What the descent shows.**

1. At instant 11, `read_sensor` returns true, and the lander is not on the
   surface: a false report.
2. At each instant, if the engines are shut down, the lander is on the
   surface.
3. The lander comes to the surface at instant 24, and the engines shut down
   at instant 30. -/
theorem descent_story :
    ((descent.snap 11).result = true ∧ (descent.snap 11).landed = false) ∧
      (∀ n, (descent.snap n).cutoff = true → (descent.snap n).landed = true) ∧
      ((descent.snap 23).landed = false ∧ (descent.snap 24).landed = true ∧
        (descent.snap 29).cutoff = false ∧ (descent.snap 30).cutoff = true) :=
  ⟨by decide,
    descent.all (by decide) descent_period (fun _ s _ => s.cutoff = true → s.landed = true)
      (by decide),
    by decide⟩

/-- **The reviewed domain knowledge permits the test of the legs.** The
descent satisfies the two: at instant 9 the legs deploy, the sensor reports
contact, and the lander is not on the surface. -/
theorem deploy_test_fits_reviewed (i : Interpretation LanderSteps.Sig (Trace LanderSteps.Sig)) :
    Holds (⟨i, system descent.trace⟩ : LanderSteps.M) LanderSteps.ctx.stmts
      (endToEnd.W ∪ {↑Observation.deploy_test}) :=
  (holds_union _ _ _ _).mpr ⟨(LanderSteps.world_iff _).mpr descent_spec.1,
    (LanderSteps.test_iff _).mpr ⟨9,
      (by decide : (descent.snap 9).deploying = true ∧ (descent.snap 9).sensor = true ∧
        (descent.snap 9).landed = false)⟩⟩

end LanderSteps.Architecture
