module

public import Examples.LanderSteps.System.Model

/-!
# lander with steps: the proofs of the system level

A reviewer does not need to read this file.

- `WorldW`, `FilterDesign`, `Requirements`: the statements in ordinary Lean.
  A theorem `…_iff` proves that each set of statements means its structure.
- `design_adequate`: the filtering design is adequate.
- `knowledge_frozen`: each statement of the domain knowledge stays true when
  the lander, the legs and the radar stop to change. The library has this
  from the form of each formula (`DarkCorners/Trace/Stop.lean`), but for
  `World.slow_descent` (`slow_frozen`). It gives the claim of the game form
  about the environment: the descent control cannot make the domain knowledge
  false (`knowledge_receptive`).
-/

open DarkCorners Instant

namespace LanderSteps

public abbrev M := Structure Sig (Trace Sig)

/-- The interpretation of the informal statements in which each one is
true. -/
@[expose] public def noInformal {S : Signature} : Interpretation S (Trace S) :=
  fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

local macro "unfold_system" : tactic => `(tactic|
  unfold_ltl [endToEnd, design, Naive.endToEnd, Naive.design,
    holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, Landing.stmt, Mission.stmt, Design.stmt, World.stmt, Observation.stmt,
    deployTest,
    contactReads, landedIsLow, staysLanded, lowStays, readsOnlyOnContact, spuriousAtDeploy,
    deploysHigh, slowDescent, enginesRun, noEarlyCutoff, cutoffAfterLanding, cutsOnlyLow,
    waitsForReading, cutsOnlyOnReading, cutsLater] at *)

/-! ## The statements in ordinary Lean -/

/-- The statements about the lander on the surface and about the radar. -/
public structure Surface (t : Trace Sig) : Prop where
  contact : ∀ n, t n landed = true → t n sensor = true
  low : ∀ n, t n landed = true → t n LanderSteps.low = true
  stays : ∀ n, t n landed = true → t (n + 1) landed = true
  lowStays : ∀ n, t n LanderSteps.low = true → t (n + 1) LanderSteps.low = true

/-- The domain knowledge about the lander, its legs and its radar, after the
review. -/
public structure ReviewedWorld (t : Trace Sig) : Prop where
  surface : Surface t
  spurious : ∀ n, t n sensor = true ∧ t n landed = false → t n deploying = true
  high : ∀ n, t n deploying = true → t n low = false

/-- The domain knowledge of the naive development: the sensor reports
contact only at contact. -/
public structure NaiveW (t : Trace Sig) : Prop where
  surface : Surface t
  onlyContact : ∀ n, t n sensor = true → t n landed = true
  run : t 0 cutoff = false

/-- `World.slow_descent`. -/
@[expose] public def SlowDescent (t : Trace Sig) : Prop :=
  ∀ n, t n deploying = true →
    ∀ k, (∀ j ≤ k, t (n + j) period = t n period) → t (n + k) low = false

/-- `World.slow_descent` gives `Landing.deploys_high`: the moment of the
deployment is in its period. The reviewed `W` has the two statements: the
report gives `deploys_high` directly. -/
public theorem SlowDescent.high {t : Trace Sig} (h : SlowDescent t) :
    ∀ n, t n deploying = true → t n low = false := fun n hd =>
  h n hd 0 fun j hj => by
    obtain rfl : j = 0 := by omega
    rfl

/-- The domain knowledge of the system level. -/
public structure WorldW (t : Trace Sig) : Prop where
  reviewed : ReviewedWorld t
  slow : SlowDescent t
  run : t 0 cutoff = false

/-- The filtering design: the engines are shut down only below 40 m and with
a report of the sensor, and a report below 40 m gives a shutdown at that
moment or later. -/
public structure FilterDesign (t : Trace Sig) : Prop where
  only : ∀ n, t n cutoff = true → t n low = true ∧ t n sensor = true
  later : ∀ n, t n sensor = true ∧ t n low = true → ∃ k, t (n + k) cutoff = true

/-- The latching design: the engines are shut down only below 40 m and not
before a report of the sensor, and a report below 40 m gives a shutdown at
that moment or later. -/
public structure LatchDesign (t : Trace Sig) : Prop where
  onlyLow : ∀ n, t n cutoff = true → t n low = true
  waits : ∀ n, (∀ k ≤ n, ¬t k sensor = true) → t n cutoff = false
  later : ∀ n, t n sensor = true ∧ t n low = true → ∃ k, t (n + k) cutoff = true

/-- The requirements of the mission. -/
public structure Requirements (t : Trace Sig) : Prop where
  noEarly : ∀ n, t n cutoff = true → t n landed = true
  after : ∀ n, t n landed = true → ∃ k, t (n + k) cutoff = true

section
variable (m : M)

theorem slow_iff : Holds m ctx.stmts {↑World.slow_descent} ↔ SlowDescent m.behavior := by
  unfold_system
  constructor
  · rintro ⟨h₁, h₂⟩ n hd k hk
    cases hp : m.behavior n period
    · exact h₂ n ⟨hd, hp⟩ k fun j hj => by rw [hk j hj, hp]; exact Bool.false_ne_true
    · exact h₁ n ⟨hd, hp⟩ k fun j hj => by rw [hk j hj, hp]; exact Bool.noConfusion
  · intro h
    refine ⟨fun n hd k hk => h n hd.1 k fun j hj => ?_, fun n hd k hk => h n hd.1 k fun j hj => ?_⟩
    · rw [hd.2]
      exact Bool.not_eq_false _ ▸ (hk j hj)
    · rw [hd.2]
      exact Bool.not_eq_true _ ▸ (hk j hj)

theorem reviewed_iff :
    Holds m ctx.stmts {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
      ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high} ↔
      ReviewedWorld m.behavior := by
  unfold_system
  exact ⟨fun ⟨c, l, s, ls, sp, h⟩ =>
      ⟨⟨c, l, (stays_iff (m.behavior · landed)).mpr s, (stays_iff (m.behavior · low)).mpr ls⟩,
        sp, h⟩,
    fun ⟨⟨c, l, s, ls⟩, sp, h⟩ =>
      ⟨c, l, (stays_iff (m.behavior · landed)).mp s, (stays_iff (m.behavior · low)).mp ls, sp, h⟩⟩

theorem run_iff : Holds m ctx.stmts {↑World.engines_run} ↔ m.behavior 0 cutoff = false := by
  unfold_system

public theorem world_iff : Holds m ctx.stmts endToEnd.W ↔ WorldW m.behavior := by
  have e : endToEnd.W = {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
      ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high} ∪
      ({↑World.slow_descent} ∪ {↑World.engines_run}) := by decide
  rw [e, holds_union, holds_union, reviewed_iff, slow_iff, run_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

public theorem design_iff : Holds m ctx.stmts design.S ↔ FilterDesign m.behavior := by
  unfold_system
  exact ⟨fun ⟨a, o⟩ => ⟨a, o⟩, fun ⟨a, o⟩ => ⟨a, o⟩⟩

public theorem mission_iff : Holds m ctx.stmts endToEnd.R ↔ Requirements m.behavior := by
  unfold_system
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

public theorem naive_iff : Holds m ctx.stmts Naive.endToEnd.W ↔ NaiveW m.behavior := by
  unfold_system
  exact ⟨fun ⟨c, l, s, ls, o, r⟩ =>
      ⟨⟨c, l, (stays_iff (m.behavior · landed)).mpr s, (stays_iff (m.behavior · low)).mpr ls⟩,
        o, r⟩,
    fun ⟨⟨c, l, s, ls⟩, o, r⟩ =>
      ⟨c, l, (stays_iff (m.behavior · landed)).mp s, (stays_iff (m.behavior · low)).mp ls, o, r⟩⟩

public theorem latchDesign_iff : Holds m ctx.stmts Naive.design.S ↔ LatchDesign m.behavior := by
  unfold_system
  exact ⟨fun ⟨a, o, w⟩ => ⟨a, o, w⟩, fun ⟨a, o, w⟩ => ⟨a, o, w⟩⟩

public theorem naive_mission_iff : Holds m ctx.stmts Naive.endToEnd.R ↔ Requirements m.behavior := by
  unfold_system
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

public theorem test_iff : Holds m ctx.stmts {↑Observation.deploy_test} ↔
    ∃ n, m.behavior n deploying = true ∧ m.behavior n sensor = true ∧
      m.behavior n landed = false := by
  unfold_system

end

/-- A lander on the surface stays there. -/
theorem Surface.landed_of_le {t : Trace Sig} (w : Surface t) {k n : Nat}
    (hk : t k landed = true) (h : k ≤ n) : t n landed = true := by
  induction h with
  | refl => exact hk
  | step _ ih => exact w.stays _ ih

/-- **The design that flew gives the requirements, if the sensor reports
contact only at contact.** -/
theorem latchDesign_naive {t : Trace Sig} (w : NaiveW t) (d : LatchDesign t) :
    Requirements t where
  noEarly n hc := by
    by_contra hl
    have : ∀ k ≤ n, ¬t k sensor = true := fun k hk hs =>
      hl (w.surface.landed_of_le (w.onlyContact k hs) hk)
    rw [d.waits n this] at hc
    exact Bool.false_ne_true hc
  after n hl := d.later n ⟨w.surface.contact n hl, w.surface.low n hl⟩

/-- With the reviewed domain knowledge, the filtering design gives the
requirements. -/
theorem filterDesign_reviewed {t : Trace Sig} (w : ReviewedWorld t) (d : FilterDesign t) :
    Requirements t where
  noEarly n hc := by
    obtain ⟨hlow, hs⟩ := d.only n hc
    by_contra hl
    have := w.high n (w.spurious n ⟨hs, by simpa using hl⟩)
    rw [hlow] at this
    exact Bool.noConfusion this
  after n hl := d.later n ⟨w.surface.contact n hl, w.surface.low n hl⟩

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx} {S : Solution ctx.K}
    (h : ∀ m : M, Holds m ctx.stmts (P.W ∪ S.S) → Holds m ctx.stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

/-- The filtering design is adequate. -/
public theorem design_adequate : design.Adequate (B := Trace Sig) endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr
      (filterDesign_reviewed ((world_iff m).mp h.1).reviewed ((design_iff m).mp h.2))

/-- The latching design is adequate with the naive domain knowledge. -/
public theorem Naive.design_adequate : Naive.design.Adequate (B := Trace Sig) Naive.endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (naive_mission_iff m).mpr
      (latchDesign_naive ((naive_iff m).mp h.1) ((latchDesign_iff m).mp h.2))

/-! ## The descent control cannot make the domain knowledge false -/

/-- The classes for the descent control: its environment sees each
phenomenon of the system level. -/
theorem control_sees : ∀ p : Phen, diagram.classOf controlMachine p ∈ envReads := by
  decide

/-- The environment of the descent control controls the lander, the legs and
the radar, and no other phenomenon. -/
theorem control_world : ∀ p : Phen, diagram.classOf controlMachine p ∈ envControls →
    p = landed ∨ p = deploying ∨ p = sensor ∨ p = low := by
  decide

/-- `World.slow_descent` stays true when the world stops. The library has no
theorem for it: the statement reads `period`, which the descent control
controls. After the stop, the radar keeps its value, and that value is "not
40 m" if the legs deploy. -/
theorem slow_frozen : (ctx.stmts ↑World.slow_descent).Frozen endToEnd.envPlayer := by
  intro i t u k ht view still
  have same : ∀ n, n ≤ k → u n = t n := fun n hn => funext fun p => view n hn p (control_sees p)
  have w : SlowDescent t := (slow_iff ⟨i, t⟩).mp fun s hs => by
    obtain rfl := List.mem_singleton.mp hs
    exact ht
  suffices h : SlowDescent u from (slow_iff ⟨i, u⟩).mpr h _ (List.mem_singleton_self _)
  intro n hd j hj
  have at_k : ∀ n, k ≤ n → u n deploying = t k deploying ∧ u n low = t k low := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [same k (le_refl k)]; exact ⟨rfl, rfl⟩
    | succ n hn ih =>
      rw [still n hn deploying (show diagram.classOf controlMachine deploying ∈ envControls by decide),
        still n hn low (show diagram.classOf controlMachine low ∈ envControls by decide)]
      exact ih
  rcases Nat.le_total (n + j) k with hle | hgt
  · rw [same _ hle]
    refine w n (by rw [← same n (by omega)]; exact hd) j fun i hi => ?_
    rw [← same _ (by omega), ← same n (by omega)]
    exact hj i hi
  · rw [(at_k _ hgt).2]
    rcases Nat.le_total k n with hkn | hnk
    · exact w k (by rw [← (at_k n hkn).1]; exact hd) 0 fun i hi => by
        obtain rfl : i = 0 := by omega
        rfl
    · have e : n + (k - n) = k := by omega
      have := w n (by rw [← same n hnk]; exact hd) (k - n) fun i hi => by
        rw [← same _ (by omega), ← same n hnk]
        exact hj i (by omega)
      rwa [e] at this

/-- **Each statement of the domain knowledge stays true when the world
stops.** For each statement but `World.slow_descent`, the library has it from
the form of the formula: `□`, implication and weak until on what the
environment controls, or one condition on the first state. -/
theorem knowledge_frozen : ∀ k ∈ endToEnd.W, (ctx.stmts k).Frozen endToEnd.envPlayer := by
  intro k hk
  rcases k with k | k | k | k | k | k <;> cases k <;>
    first
      | exact absurd hk (by decide)
      | exact slow_frozen
      | exact endToEnd.frozen_of_stops rfl (by stops) (by decide)
      | exact endToEnd.frozen_of_first rfl (fun _ _ _ _ => Iff.rfl) (by decide)

/-- The same, for the naive problem. -/
theorem Naive.knowledge_frozen :
    ∀ k ∈ Naive.endToEnd.W, (ctx.stmts k).Frozen Naive.endToEnd.envPlayer := by
  intro k hk
  rcases k with k | k | k | k | k | k <;> cases k <;>
    first
      | exact absurd hk (by decide)
      | exact Naive.endToEnd.frozen_of_stops rfl (by stops) (by decide)
      | exact Naive.endToEnd.frozen_of_first rfl (fun _ _ _ _ => Iff.rfl) (by decide)

/-- The domain knowledge stays true when the world stops: `u` is `t` to the
instant `k`, and from `k` the lander, the legs and the radar do not change in
`u`. -/
public theorem WorldW.frozen {t u : Trace Sig} {k : Nat} (w : WorldW t) (same : ∀ n, n ≤ k → u n = t n)
    (stop : ∀ n, k ≤ n → u (n + 1) landed = u n landed ∧ u (n + 1) deploying = u n deploying ∧
      u (n + 1) sensor = u n sensor ∧ u (n + 1) low = u n low) : WorldW u :=
  (world_iff ⟨noInformal, u⟩).mp (holds_of_frozen knowledge_frozen noInformal
    ((world_iff ⟨noInformal, t⟩).mpr w) (fun n hn p _ => congrFun (same n hn) p) fun n hn p hp => by
      obtain ⟨a, b, c, d⟩ := stop n hn
      rcases control_world p hp with rfl | rfl | rfl | rfl <;> assumption)

/-- The naive domain knowledge stays true when the world stops. -/
public theorem NaiveW.frozen {t u : Trace Sig} {k : Nat} (w : NaiveW t) (same : ∀ n, n ≤ k → u n = t n)
    (stop : ∀ n, k ≤ n → u (n + 1) landed = u n landed ∧ u (n + 1) deploying = u n deploying ∧
      u (n + 1) sensor = u n sensor ∧ u (n + 1) low = u n low) : NaiveW u :=
  (naive_iff ⟨noInformal, u⟩).mp (holds_of_frozen Naive.knowledge_frozen noInformal
    ((naive_iff ⟨noInformal, t⟩).mpr w) (fun n hn p _ => congrFun (same n hn) p) fun n hn p hp => by
      obtain ⟨a, b, c, d⟩ := stop n hn
      rcases control_world p hp with rfl | rfl | rfl | rfl <;> assumption)

/-- **The claim of the game form about the environment, for the first problem.** The descent
control cannot make the domain knowledge false: from each prefix of a
behavior of the domain knowledge, the lander, the legs and the radar keep it
true if they stop to change. -/
theorem knowledge_receptive (i : Interpretation Sig (Trace Sig)) :
    endToEnd.envPlayer.Receptive (Game.fromInit (endToEnd.knowledge i)) :=
  endToEnd.knowledge_receptive_of_frozen i knowledge_frozen

/-- The same claim, for the naive problem. -/
theorem Naive.knowledge_receptive (i : Interpretation Sig (Trace Sig)) :
    Naive.endToEnd.envPlayer.Receptive (Game.fromInit (Naive.endToEnd.knowledge i)) :=
  Naive.endToEnd.knowledge_receptive_of_frozen i Naive.knowledge_frozen

/-! ## A play in which nothing changes

The game form asks that some play that respects control satisfies the domain
knowledge. In `quiet` the lander is high, the legs are stowed, and nothing
changes. A trace in which nothing changes is a play for each machine. -/

/-- The state before the descent: each phenomenon is false. -/
@[expose] public def quietState : State Sig := fun p =>
  match p with
  | ⟨.body, _⟩ => false
  | ⟨.legs, _⟩ => false
  | ⟨.radar, _⟩ => false
  | ⟨.control, _⟩ => false

/-- The behavior in which nothing changes. -/
@[expose] public def quiet : Trace Sig := fun _ => quietState

theorem quiet_surface : Surface quiet :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- **Some play satisfies the domain knowledge of the system level.** -/
theorem knowledge_play (i : Interpretation Sig (Trace Sig)) :
    endToEnd.envPlayer.HasPlay (endToEnd.knowledge i) :=
  Game.Player.hasPlay_const _ false quietState ((world_iff ⟨i, quiet⟩).mpr
    ⟨⟨quiet_surface, fun _ h => Bool.noConfusion h.1, fun _ _ => rfl⟩,
      fun _ h => Bool.noConfusion h, rfl⟩)

/-- The same, for the naive problem. -/
theorem Naive.knowledge_play (i : Interpretation Sig (Trace Sig)) :
    Naive.endToEnd.envPlayer.HasPlay (Naive.endToEnd.knowledge i) :=
  Game.Player.hasPlay_const _ false quietState ((naive_iff ⟨i, quiet⟩).mpr
    ⟨quiet_surface, fun _ h => Bool.noConfusion h, rfl⟩)

/-! ## The end-to-end problem is not vacuous -/

/-- The lander is on the surface, and the engines run. -/
@[expose] public def landedState : State Sig := fun p =>
  match p with
  | landed => true
  | low => true
  | sensor => true
  | ⟨.legs, .deploying⟩ => false
  | ⟨.control, _⟩ => false

/-- The behavior in which the lander is on the surface and the engines run at
each moment. -/
@[expose] public def onSurface : Trace Sig := fun _ => landedState

public theorem onSurface_surface : Surface onSurface :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

public theorem onSurface_not_requirements : ¬ Requirements onSurface := fun r => by
  obtain ⟨k, hk⟩ := r.after 0 rfl
  exact Bool.noConfusion hk

/-- `W` alone does not give `R`: in `onSurface` the lander is on the surface
and the engines run. -/
public theorem endToEnd_nonVacuous : endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, onSurface⟩,
    (world_iff _).mpr ⟨⟨onSurface_surface, fun _ h => Bool.noConfusion h.2,
      fun _ h => Bool.noConfusion h⟩, fun _ h => Bool.noConfusion h, rfl⟩,
    fun h => onSurface_not_requirements ((mission_iff _).mp h)⟩

/-- The same, for the naive problem. -/
public theorem Naive.endToEnd_nonVacuous : Naive.endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, onSurface⟩, (naive_iff _).mpr ⟨onSurface_surface, fun _ _ => rfl, rfl⟩,
    fun h => onSurface_not_requirements ((naive_mission_iff _).mp h)⟩

/-- **The claim of `refineNarrow` about the goal**: the descent control
cannot make the domain knowledge false, and some play satisfies it. -/
public theorem knowledge_side (i : Interpretation Sig (Trace Sig)) :
    endToEnd.envPlayer.Receptive (Game.fromInit (endToEnd.knowledge i)) ∧
      endToEnd.envPlayer.HasPlay (endToEnd.knowledge i) ∧
      StutterClosed (endToEnd.knowledge i) ∧ StutterClosed (design.traces (Γ := ctx) i) :=
  ⟨knowledge_receptive i, knowledge_play i,
    holds_stutterClosed_formal ctx.stmts _ (fun k _ => stutterClosed k) (by decide) i,
    holds_stutterClosed_formal ctx.stmts _ (fun k _ => stutterClosed k) (by decide) i⟩

public theorem Naive.knowledge_side (i : Interpretation Sig (Trace Sig)) :
    Naive.endToEnd.envPlayer.Receptive (Game.fromInit (Naive.endToEnd.knowledge i)) ∧
      Naive.endToEnd.envPlayer.HasPlay (Naive.endToEnd.knowledge i) ∧
      StutterClosed (Naive.endToEnd.knowledge i) ∧
      StutterClosed (Naive.design.traces (Γ := ctx) i) :=
  ⟨Naive.knowledge_receptive i, Naive.knowledge_play i,
    holds_stutterClosed_formal ctx.stmts _ (fun k _ => stutterClosed k) (by decide) i,
    holds_stutterClosed_formal ctx.stmts _ (fun k _ => stutterClosed k) (by decide) i⟩

end LanderSteps
