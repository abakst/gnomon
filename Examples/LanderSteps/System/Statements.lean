module

public import Examples.LanderSteps.System.Model

/-!
# lander with steps: the statements of the system level in ordinary Lean

A reviewer does not need to read this file.

- `WorldW`, `NaiveW`, `FilterDesign`, `LatchDesign`, `Requirements`: the
  statements in ordinary Lean. A theorem `…_iff` proves that each set of
  statements means its structure.

The proofs of the obligations of the system level use them:
`System/Adequacy.lean`, `System/Consistency.lean` and `System/NonVacuity.lean`.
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

public theorem slow_iff : Holds m ctx.stmts {↑World.slow_descent} ↔ SlowDescent m.behavior := by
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

end LanderSteps
