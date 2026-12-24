import Examples.LanderCalls.Proofs
import Examples.LanderSteps.Model

/-!
# lander with steps: the proofs of the system level

A reviewer does not need to read this file.

- `WorldW`: the domain knowledge in ordinary Lean.
- `design_adequate`: the filtering design is adequate. The proof is that of
  `Examples/LanderCalls`.
- `WorldW.frozen`: the domain knowledge stays true when the lander, the legs
  and the radar stop to change. It gives the side claim of the game form:
  the descent control cannot make the domain knowledge false
  (`knowledge_receptive`).
-/

open DarkCorners

namespace LanderSteps

open Lander (Surface ReviewedWorld Requirements)
open LanderCalls (FilterDesign Landing Mission Design)

abbrev M := Structure Sig (Trace Sig)

/-- The behavior of `Examples/LanderCalls` that a behavior of this level
gives. -/
abbrev calls (t : Trace Sig) : Trace Lander.Sig :=
  Restrict.restrict fromCallsDiagram.hom t

/-! ## The statements in ordinary Lean -/

/-- `World.slow_descent`. -/
def SlowDescent (t : Trace Sig) : Prop :=
  ∀ n, t n deploying = true →
    ∀ k, (∀ j ≤ k, t (n + j) period = t n period) → t (n + k) low = false

/-- The domain knowledge of the system level. -/
structure WorldW (t : Trace Sig) : Prop where
  reviewed : ReviewedWorld (calls t)
  slow : SlowDescent t
  run : t 0 cutoff = false

section
variable (m : M)

/-- Statements of `Examples/LanderCalls` are true in a behavior of this level
exactly when they are true in its restriction. -/
theorem lifted_iff (ks : Finset LanderCalls.K) :
    Holds m stmts (ks.map fromCalls.key) ↔
      Holds (⟨m.interpretation.restrict fromCallsDiagram.hom, calls m.behavior⟩ : LanderCalls.M)
        LanderCalls.stmts ks :=
  fromCalls.holds_lift (m.interpretation.restrict_along _) ks m.behavior

theorem slow_iff : Holds m stmts {↑World.slow_descent} ↔ SlowDescent m.behavior := by
  unfold_ltl [holds_singleton, KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl,
    Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, World.stmt, LanderSteps.stmt, slowDescent]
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

theorem run_iff : Holds m stmts {↑World.engines_run} ↔ m.behavior 0 cutoff = false := by
  unfold_ltl [holds_singleton, KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl,
    Sum.elim_inl, Sum.elim_inr, stmts, Table.sum, World.stmt, LanderSteps.stmt, enginesRun]

theorem world_iff : Holds m stmts endToEnd.W ↔ WorldW m.behavior := by
  have e : ({↑World.slow_descent, ↑World.engines_run} : Finset K) =
      {↑World.slow_descent} ∪ {↑World.engines_run} := by decide
  rw [endToEnd_W, holds_union, e, holds_union, lifted_iff, LanderCalls.reviewedW_iff, slow_iff,
    run_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem design_iff : Holds m stmts design.S ↔ FilterDesign (calls m.behavior) := by
  have e : design.S = LanderCalls.Reviewed.design.S.map fromCalls.key := by decide
  rw [e, lifted_iff, LanderCalls.filterDesign_iff]

theorem mission_iff : Holds m stmts endToEnd.R ↔ Requirements (calls m.behavior) := by
  have e : endToEnd.R =
      ({↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing} : Finset LanderCalls.K).map
        fromCalls.key := by decide
  rw [e, lifted_iff, LanderCalls.mission_iff]

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx} {S : Solution K}
    (h : ∀ m : M, Holds m stmts (P.W ∪ S.S) → Holds m stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

/-- The filtering design is adequate. -/
theorem design_adequate : design.Adequate (B := Trace Sig) endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr
      (LanderCalls.filterDesign_reviewed ((world_iff m).mp h.1).reviewed ((design_iff m).mp h.2))

/-! ## The descent control cannot make the domain knowledge false -/

/-- The domain knowledge stays true when the world stops: `u` is `t` to the
instant `k`, and from `k` the lander, the legs and the radar do not change in
`u`. -/
theorem WorldW.frozen {t u : Trace Sig} {k : Nat} (w : WorldW t) (same : ∀ n, n ≤ k → u n = t n)
    (stop : ∀ n, k ≤ n → u (n + 1) landed = u n landed ∧ u (n + 1) deploying = u n deploying ∧
      u (n + 1) sensor = u n sensor ∧ u (n + 1) low = u n low) : WorldW u := by
  -- After `k`, the world of `u` is the world of `t` at `k`.
  have at_k : ∀ n, k ≤ n → u n landed = t k landed ∧ u n deploying = t k deploying ∧
      u n sensor = t k sensor ∧ u n low = t k low := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [same k (le_refl k)]; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ n hn ih =>
      obtain ⟨a, b, c, d⟩ := stop n hn
      rw [a, b, c, d]
      exact ih
  have world : ∀ n, u n landed = t (min n k) landed ∧ u n deploying = t (min n k) deploying ∧
      u n sensor = t (min n k) sensor ∧ u n low = t (min n k) low := by
    intro n
    rcases Nat.le_total n k with h | h
    · rw [Nat.min_eq_left h, same n h]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [Nat.min_eq_right h]
      exact at_k n h
  have step : ∀ n, min (n + 1) k = min n k + 1 ∨ min (n + 1) k = min n k := by
    intro n
    omega
  refine ⟨⟨⟨fun n h => ?_, fun n h => ?_, fun n h => ?_, fun n h => ?_⟩, fun n h => ?_,
    fun n h => ?_⟩, fun n hd j hj => ?_, by rw [same 0 (Nat.zero_le k)]; exact w.run⟩
  · show u n sensor = true
    rw [(world n).2.2.1]
    exact w.reviewed.surface.contact _ (show t (min n k) landed = true by rw [← (world n).1]; exact h)
  · show u n low = true
    rw [(world n).2.2.2]
    exact w.reviewed.surface.low _ (show t (min n k) landed = true by rw [← (world n).1]; exact h)
  · show u (n + 1) landed = true
    have h' : t (min n k) landed = true := by rw [← (world n).1]; exact h
    rw [(world (n + 1)).1]
    rcases step n with e | e
    · rw [e]
      exact w.reviewed.surface.stays _ h'
    · rw [e]
      exact h'
  · show u (n + 1) low = true
    have h' : t (min n k) low = true := by rw [← (world n).2.2.2]; exact h
    rw [(world (n + 1)).2.2.2]
    rcases step n with e | e
    · rw [e]
      exact w.reviewed.surface.lowStays _ h'
    · rw [e]
      exact h'
  · show u n deploying = true
    rw [(world n).2.1]
    refine w.reviewed.spurious _ ⟨?_, ?_⟩
    · show t (min n k) sensor = true
      rw [← (world n).2.2.1]
      exact h.1
    · show t (min n k) landed = false
      rw [← (world n).1]
      exact h.2
  · show u n low = false
    rw [(world n).2.2.2]
    exact w.reviewed.high _ (show t (min n k) deploying = true by rw [← (world n).2.1]; exact h)
  · rcases Nat.le_total (n + j) k with hle | hgt
    · rw [same _ hle]
      refine w.slow n (by rw [← same n (by omega)]; exact hd) j fun i hi => ?_
      rw [← same _ (by omega), ← same n (by omega)]
      exact hj i hi
    · rw [(at_k _ hgt).2.2.2]
      rcases Nat.le_total k n with hkn | hnk
      · have := w.slow k (by rw [← (at_k n hkn).2.1]; exact hd) 0 fun i hi => by
          obtain rfl : i = 0 := by omega
          rfl
        exact this
      · have e : n + (k - n) = k := by omega
        have := w.slow n (by rw [← same n hnk]; exact hd) (k - n) fun i hi => by
          rw [← same _ (by omega), ← same n hnk]
          exact hj i (by omega)
        rwa [e] at this

/-- The classes for the descent control: its environment sees each
phenomenon of the system level. -/
theorem control_sees : ∀ p : Phen, diagram.classOf controlMachine p ∈ envReads := by
  decide

/-- **The side claim of the game form, for the first problem.** The descent
control cannot make the domain knowledge false: from each prefix of a
behavior of the domain knowledge, the lander, the legs and the radar keep it
true if they stop to change. -/
theorem knowledge_receptive (i : Interpretation Sig (Trace Sig)) :
    endToEnd.envPlayer.Receptive (Game.fromInit (endToEnd.knowledge i)) := by
  refine Game.Player.receptive_fromInit_of_program _ (endToEnd.knowledge_viewClosed i)
    (Game.Program.idle _ false rfl) fun t u k own ht view run => ?_
  have same : ∀ n, n ≤ k → u n = t n := fun n hn => funext fun p => view n hn p (control_sees p)
  have stop := Game.Program.idle_runFrom run
  refine (world_iff ⟨i, u⟩).mpr (((world_iff ⟨i, t⟩).mp ht).frozen same fun n hn => ?_)
  have c : ∀ p : Phen, diagram.classOf controlMachine p ∈ envControls →
      p ∈ endToEnd.envPlayer.controls := fun _ h => h
  exact ⟨stop n hn landed (c _ (by decide)), stop n hn deploying (c _ (by decide)),
    stop n hn sensor (c _ (by decide)), stop n hn low (c _ (by decide))⟩

end LanderSteps
