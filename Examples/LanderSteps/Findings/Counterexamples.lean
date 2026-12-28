module

public import Examples.LanderSteps.Claims
public import Examples.LanderSteps.Architecture.Witnesses.Lasso
public import Examples.LanderSteps.Architecture.Witnesses.Descent

/-!
# lander with steps: counterexamples

Findings about the model. No development uses a theorem of this file.

What each part of the development is necessary for:

- `latch_not_adequate`: the latching design is not adequate with the
  reviewed domain knowledge. The timing part does not help. The behavior is
  `loss`.
- `filter_needs_pass_short`: without `Function.pass_short`, the filtering
  design is not adequate. The behavior is `late`.
- `filter_needs_timing`: the function part of the filtering design alone is
  not adequate. Its behavior is `still`: the software issues no call.

The test of the legs:

- `deploy_test_refutes_naive`: no behavior satisfies the test and the naive
  domain knowledge.
- `deploy_test_fits_reviewed`: the descent satisfies the test and the
  reviewed domain knowledge.
- `descent_story`: what the descent of `Architecture/Witnesses/Descent.lean` shows.

A behavior is a lasso (`Architecture/Witnesses/Lasso.lean`): a list of states, then a loop of
states with no end.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps.Architecture

/-! ## The latching design -/

local notation "T" => true
local notation "F" => false

/-- **The loss, with a software of the latching design.**

| Instant | Step |
|---|---|
| 1, 2 | the entry function returns, and the platform calls `step` |
| 3 | call of `read_sensor`. The legs deploy: `sensor` is true |
| 4 | the call returns true |
| 5, 6 | `below_40m` returns false |
| 7, 8 | the entry function returns, and the platform calls `step`. The radar senses 40 m |
| 9, 10 | `read_sensor` returns false |
| 11, 12 | `below_40m` returns true |
| 13 | call of `engine_cutoff`: the software kept the report of instant 4 |
| 14 | the engines shut down. The lander is not on the surface |
| 15 to 17 | the call returns, the entry function returns, and the platform calls `step` |

Then two passes with no end: the lander does not come to the surface. -/
def loss : Lasso where
  pre := [
    --  landed deploying sensor low cutoff result rbit period cbit call
    ⟨F, F, F, F, F, F, F, F, F, .endPass⟩,
    ⟨F, F, F, F, F, F, F, F, T, .endPass⟩,
    ⟨F, F, F, F, F, F, F, T, T, .endPass⟩,
    ⟨F, T, T, F, F, F, F, T, F, .read_sensor⟩,
    ⟨F, T, T, F, F, T, T, T, F, .read_sensor⟩,
    ⟨F, F, F, F, F, T, T, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, T, .below_40m⟩,
    ⟨F, F, F, F, F, F, F, T, F, .endPass⟩,
    ⟨F, F, F, T, F, F, F, F, F, .endPass⟩,
    ⟨F, F, F, T, F, F, F, F, T, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, F, T, .read_sensor⟩,
    ⟨F, F, F, T, F, F, T, F, F, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, F, F, .below_40m⟩,
    ⟨F, F, F, T, F, T, F, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, F, .endPass⟩,
    ⟨F, F, F, T, T, T, T, T, F, .endPass⟩]
  loop := [
    ⟨F, F, F, T, T, T, T, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, F, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, F, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, T, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, T, T, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, T, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, F, T, F, .endPass⟩,
    ⟨F, F, F, T, T, T, F, F, F, .endPass⟩,
    ⟨F, F, F, T, T, T, F, F, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, T, .engine_cutoff⟩,
    ⟨F, F, F, T, T, T, T, F, F, .endPass⟩,
    ⟨F, F, F, T, T, T, T, T, F, .endPass⟩]

set_option maxRecDepth 100000 in
private theorem loss_period : loss.gh (loss.pre.length + loss.loop.length) = loss.gh loss.pre.length := by
  decide

private theorem loss_slow : SlowDescent (system loss.trace) := by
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
private theorem loss_good : loss.Good .latching :=
  Lasso.good loss .latching (by decide) loss_period (by decide) rfl ⟨0, by decide⟩ ⟨0, by decide⟩
    loss_slow

set_option maxRecDepth 100000 in
/-- `loss` satisfies the specification of the timing part and
`Function.pass_short`: each pass is inside one period. -/
private theorem loss_timing : TimingS loss.trace := by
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
    Holds (⟨i, loss.trace⟩ : M) ctx.stmts
        (software.W ∪ (FunctionPart.latch.lift FunctionPart.refinement).R ∪
          timing.solution.S) ∧
      ¬Holds (⟨i, loss.trace⟩ : M) ctx.stmts software.R ∧
      ¬Holds (⟨i, loss.trace⟩ : M) ctx.stmts (endToEnd.R.map refinement.key) := by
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
| 1, 2 | the entry function returns, and the platform calls `step` |
| 3, 4 | `read_sensor` returns true: the legs deploy |
| 5, 6 | a second call of `read_sensor`. It returns false |
| 7 | the period ends in the pass. The radar senses 40 m |
| 8, 9 | `below_40m` returns true |
| 10 | call of `engine_cutoff`: the report of instant 4 is of this pass |
| 11 | the engines shut down. The lander is not on the surface |
| 12 to 14 | the call returns, the entry function returns, and the platform calls `step` |

Then two passes with no end. The clock statement permits the tick of
instant 7: the pass has two calls of `read_sensor`. -/
def late : Lasso where
  pre := [
    --  landed deploying sensor low cutoff result rbit period cbit call
    ⟨F, F, F, F, F, F, F, F, F, .endPass⟩,
    ⟨F, F, F, F, F, F, F, F, T, .endPass⟩,
    ⟨F, F, F, F, F, F, F, T, T, .endPass⟩,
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
    ⟨F, F, F, T, T, T, F, F, F, .endPass⟩,
    ⟨F, F, F, T, T, T, F, T, F, .endPass⟩]
  loop := [
    ⟨F, F, F, T, T, T, F, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, T, T, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, T, F, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, T, T, .endPass⟩,
    ⟨F, F, F, T, T, T, F, F, T, .endPass⟩,
    ⟨F, F, F, T, T, T, F, F, F, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, F, .read_sensor⟩,
    ⟨F, F, F, T, T, F, T, F, T, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, T, .below_40m⟩,
    ⟨F, F, F, T, T, T, F, F, F, .endPass⟩,
    ⟨F, F, F, T, T, T, F, T, F, .endPass⟩]

set_option maxRecDepth 100000 in
private theorem late_period : late.gh (late.pre.length + late.loop.length) = late.gh late.pre.length := by
  decide

private theorem late_slow : SlowDescent (system late.trace) := by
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
private theorem late_good : late.Good .filtering :=
  Lasso.good late .filtering (by decide) late_period (by decide) rfl ⟨0, by decide⟩ ⟨0, by decide⟩
    late_slow

set_option maxRecDepth 100000 in
/-- `late` satisfies the specification of the timing part. -/
private theorem late_timing : TimingP late.trace := by
  have tm := late.all (by decide) late_period
    (fun g s s' => (g.next s).h.softwareActed s'.cbit = true → (g.next s).h.pending = false)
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
    Holds (⟨i, late.trace⟩ : M) ctx.stmts (software.W ∪ filterOnly ∪ timing.solution.S) ∧
      ¬Holds (⟨i, late.trace⟩ : M) ctx.stmts passOnly ∧
      ¬TimingB late.trace ∧
      ¬Holds (⟨i, late.trace⟩ : M) ctx.stmts software.R := by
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
    Holds (⟨i, still⟩ : M) ctx.stmts (software.W ∪ function.solution.S) ∧
      ¬Holds (⟨i, still⟩ : M) ctx.stmts timing.solution.S ∧
      ¬Holds (⟨i, still⟩ : M) ctx.stmts software.R := by
  obtain ⟨w, d, e, c, r, f, ps⟩ := still_spec
  refine ⟨(holds_union _ _ _ _).mpr
      ⟨(software_iff _).mpr ⟨w, d, e, c, r⟩, (filter_iff _).mpr ⟨f, ps⟩⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := ((timingP_iff _).mp h).recur 0
    have hp := ((TimingHistory.waiting_iff _).mp hk).1
    rw [still_not_pending] at hp
    exact Bool.noConfusion hp
  · obtain ⟨k, hk⟩ := ((design_iff _).mp h).later 0 ⟨rfl, rfl⟩
    exact Bool.noConfusion (show false = true from hk)

/-! ## The test of the legs -/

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

namespace LanderSteps

/-- **The test of the legs falsifies the naive domain knowledge.** No
behavior satisfies the two. -/
theorem deploy_test_refutes_naive (m : M) (obs : Holds m ctx.stmts {↑Observation.deploy_test}) :
    ¬Holds m ctx.stmts Naive.endToEnd.W := by
  intro h
  obtain ⟨n, -, hs, hl⟩ := (test_iff m).mp obs
  have := ((naive_iff m).mp h).onlyContact n hs
  rw [hl] at this
  exact Bool.noConfusion this

end LanderSteps
