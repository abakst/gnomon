module

public import Examples.LanderSteps.System.Statements

/-!
# lander with steps: the claims of the game form for the system level

A reviewer does not need to read this file.

- `knowledge_frozen`: each statement of the domain knowledge stays true when
  the lander, the legs and the radar stop to change. The library has this
  from the form of each formula (`DarkCorners/Trace/Stop.lean`), but for
  `World.slow_descent` (`slow_frozen`). It gives the claim of the game form
  about the environment: the descent control cannot make the domain knowledge
  false (`knowledge_receptive`).
- `knowledge_play`: some play satisfies the domain knowledge.
- `knowledge_side`: the claim of `refineNarrow` about the goal.
-/

open DarkCorners Instant

namespace LanderSteps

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
