import DarkCorners.Trace.GameForm

/-!
# Strategies from a program, and "receptive" with liveness

Two tools for a proof about the game of `DarkCorners.Trace.Game`.

1. **A program** (`Game.Program`) is a strategy with a ghost as its memory.
   The ghost is a function of the states before the last state, as the ghost
   of a statement is (`GStep`). The move is a function of the ghost and the
   last state. `Program.RunFrom` says what a fair outcome is, with no play and
   no prefix: each step is a step of the program, or a step that does not
   change what the player controls.

2. **Receptive, for a property that is not a safety property**
   (`Player.receptive_fromInit_of_rescue`). AL93, Proposition 6, is for a
   safety property: the strategy makes the steps of the given play, and then
   does not move. For a property with liveness the strategy must move after
   that. So the proof needs a second strategy, the rescue: from each prefix of
   a trace of the property, it keeps the property true. This is the condition
   of AL93, section 4.3, that the pair of the safety part and the property is
   machine-realizable: each prefix of the safety part has a strategy that
   continues it in the property. Here the condition is asked for one strategy.

Source: M. Abadi and L. Lamport, "Composing Specifications", ACM TOPLAS 15(1),
1993 (AL93).
-/

open Classical

noncomputable section

namespace Game

variable {Sig : Signature} {A : Type}

/-! ## A program -/

/-- A program of the player `X`, with a ghost of type `G`.

- `init` is the ghost at the first state.
- `next g s` is the ghost at the next state, if the ghost is `g` and the state
  is `s`.
- `move g s` is the move in the state `s` with the ghost `g`: the values of
  the phenomena that the player controls, or no move.

The program reads only what the player sees. -/
structure Program (X : Player Sig A) (G : Type) where
  agent : A
  agent_mem : agent ∈ X.agents
  init : G
  next : G → State Sig → G
  move : G → State Sig → Option (State Sig)
  next_sees : ∀ (g : G) (s s' : State Sig), (∀ p ∈ X.sees, s p = s' p) → next g s = next g s'
  move_sees : ∀ (g : G) (s s' : State Sig), (∀ p ∈ X.sees, s p = s' p) →
    X.SameMove ((move g s).map fun m => (agent, m)) ((move g s').map fun m => (agent, m))

namespace Program

variable {X : Player Sig A} {G : Type} (P : Program X G)

/-- The ghost at the last state of a prefix. -/
def ghostAt : Prefix Sig A → G
  | .init _ => P.init
  | .step ρ _ _ => P.next (ghostAt ρ) ρ.last

theorem ghostAt_congr {ρ ρ' : Prefix Sig A} (h : X.SameView ρ ρ') :
    P.ghostAt ρ = P.ghostAt ρ' := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' => rfl
    | step ρ' a' s' => exact False.elim h
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' =>
      show P.next (P.ghostAt ρ) ρ.last = P.next (P.ghostAt ρ') ρ'.last
      rw [ih h.1]
      exact P.next_sees _ _ _ (X.sameView_last h.1)

/-- The strategy of a program. -/
def strategy : Strategy X where
  move := fun ρ => (P.move (P.ghostAt ρ) ρ.last).map fun m => (P.agent, m)
  agent_mem := by
    intro ρ m hm
    obtain ⟨m₀, -, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact P.agent_mem
  sameMove := by
    intro ρ ρ' h
    rw [P.ghostAt_congr h]
    exact P.move_sees _ _ _ (X.sameView_last h)

/-- The ghost at each instant of a trace. -/
def ghost (t : Trace Sig) : Nat → G
  | 0 => P.init
  | n + 1 => P.next (ghost t n) (t n)

theorem ghostAt_take (σ : Play Sig A) (n : Nat) : P.ghostAt (σ.take n) = P.ghost σ.state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show P.next (P.ghostAt (σ.take n)) (σ.take n).last = _
    rw [ih, Play.last_take]
    rfl

/-- Traces that are the same to the instant `k` have the same ghost to the
instant `k + 1`. -/
theorem ghost_congr {t u : Trace Sig} {k : Nat} (h : ∀ n, n ≤ k → u n = t n) :
    ∀ n, n ≤ k + 1 → P.ghost u n = P.ghost t n := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    show P.next _ _ = P.next _ _
    rw [ih (by omega), h n (by omega)]

/-- From the instant `j`, the trace `t` is a fair run of the program. `own`
gives the instants at which the program moves. At each other instant, the
step does not change what the player controls. -/
structure RunFrom (j : Nat) (t : Trace Sig) (own : Nat → Prop) : Prop where
  step : ∀ m, j ≤ m → own m →
    ∃ s, P.move (P.ghost t m) (t m) = some s ∧ t (m + 1) = X.merge (t m) s
  other : ∀ m, j ≤ m → ¬own m → ∀ p ∈ X.controls, t (m + 1) p = t m p
  fair : ∀ n, ∃ m, n ≤ m ∧ (own m ∨ P.move (P.ghost t m) (t m) = none)

/-- A play that respects control, and in which each step of the player from
the instant `j` is the move of the program, is a fair run from `j`. -/
theorem runFrom_of_play {τ : Play Sig A} {j : Nat} (legal : X.Legal τ)
    (outcome : ∀ m, j ≤ m → τ.agent m ∈ X.agents →
      ∃ s, P.strategy.move (τ.take m) = some (τ.agent m, s) ∧
        ∀ p ∈ X.controls, τ.state (m + 1) p = s p)
    (fair : ∀ n, ∃ m, n ≤ m ∧ (τ.agent m ∈ X.agents ∨ P.strategy.move (τ.take m) = none)) :
    P.RunFrom j τ.state (fun m => τ.agent m ∈ X.agents) where
  step := by
    intro m hm ha
    obtain ⟨s, hs, hc⟩ := outcome m hm ha
    obtain ⟨s₀, h₀, he⟩ := Option.map_eq_some_iff.mp hs
    rw [ghostAt_take, Play.last_take] at h₀
    obtain rfl : s₀ = s := (Prod.mk.inj he).2
    refine ⟨s₀, h₀, funext fun p => ?_⟩
    by_cases hp : p ∈ X.controls
    · rw [X.merge_of_mem hp]
      exact hc p hp
    · rw [X.merge_of_not_mem hp]
      exact (legal m).1 ha p hp
  other := fun m _ ha p hp => (legal m).2 ha p hp
  fair := by
    intro n
    obtain ⟨m, hm, h⟩ := fair n
    refine ⟨m, hm, h.imp id fun h' => ?_⟩
    have := Option.map_eq_none_iff.mp h'
    rwa [ghostAt_take, Play.last_take] at this

/-- The trace of a fair outcome of the strategy of a program is a fair run of
the program. -/
theorem runFrom_of_fairOutcome {σ : Play Sig A} (h : σ ∈ P.strategy.fairOutcomes) :
    P.RunFrom 0 σ.state (fun m => σ.agent m ∈ X.agents) :=
  P.runFrom_of_play h.1 (fun m _ ha => h.2.1 m ha) h.2.2

/-- The strategy of a program wins a property, if each fair run of the
program is in the property. -/
theorem wins {Q : Set (Trace Sig)} (h : ∀ t own, P.RunFrom 0 t own → t ∈ Q) :
    P.strategy.Wins Q :=
  fun _ hσ => h _ _ (P.runFrom_of_fairOutcome hσ)

/-- A property is realizable, if each fair run of a program is in it. -/
theorem realizable {e : A} (he : e ∉ X.agents) {Q : Set (Trace Sig)}
    (h : ∀ t own, P.RunFrom 0 t own → t ∈ Q) : X.Realizable Q :=
  (X.realizable_iff he Q).mpr ⟨P.strategy, P.wins h⟩

/-- The program that does not move. -/
def idle (X : Player Sig A) (a : A) (ha : a ∈ X.agents) : Program X Unit where
  agent := a
  agent_mem := ha
  init := ()
  next := fun _ _ => ()
  move := fun _ _ => none
  next_sees := fun _ _ _ _ => rfl
  move_sees := fun _ _ _ _ => trivial

/-- In a run of the program that does not move, no step changes what the
player controls. -/
theorem idle_runFrom {a : A} {ha : a ∈ X.agents} {j : Nat} {t : Trace Sig} {own : Nat → Prop}
    (h : (idle X a ha).RunFrom j t own) :
    ∀ m, j ≤ m → ∀ p ∈ X.controls, t (m + 1) p = t m p := by
  intro m hm p hp
  refine h.other m hm (fun ho => ?_) p hp
  obtain ⟨s, hs, -⟩ := h.step m hm ho
  exact absurd hs nofun

/-! ### One program against another

A trace of two programs that move in turn: the first one at the even
instants, the second one at the odd instants. It gives a model in which the
two sides do what their programs say. -/

section Against
variable {Y : Player Sig A} {H : Type} (Q : Program Y H)

/-- The state after a program moved, or did not move. -/
noncomputable def moved (X : Player Sig A) (s : State Sig) : Option (State Sig) → State Sig
  | some m => X.merge s m
  | none => s

/-- The state and the two ghosts at each instant. -/
noncomputable def againstRun (s₀ : State Sig) : Nat → State Sig × G × H
  | 0 => (s₀, P.init, Q.init)
  | n + 1 =>
    let c := againstRun s₀ n
    (if n % 2 = 0 then moved X c.1 (P.move c.2.1 c.1) else moved Y c.1 (Q.move c.2.2 c.1),
      P.next c.2.1 c.1, Q.next c.2.2 c.1)

/-- The trace of `P` against `Q` from the state `s₀`. -/
noncomputable def against (s₀ : State Sig) : Trace Sig := fun n => (P.againstRun Q s₀ n).1

theorem against_zero (s₀ : State Sig) : P.against Q s₀ 0 = s₀ := rfl

theorem against_ghost_left (s₀ : State Sig) (n : Nat) :
    P.ghost (P.against Q s₀) n = (P.againstRun Q s₀ n).2.1 := by
  induction n with
  | zero => rfl
  | succ n ih => show P.next _ _ = P.next _ _; rw [ih]; rfl

theorem against_ghost_right (s₀ : State Sig) (n : Nat) :
    Q.ghost (P.against Q s₀) n = (P.againstRun Q s₀ n).2.2 := by
  induction n with
  | zero => rfl
  | succ n ih => show Q.next _ _ = Q.next _ _; rw [ih]; rfl

theorem against_succ (s₀ : State Sig) (n : Nat) : P.against Q s₀ (n + 1) =
    if n % 2 = 0 then
      moved X (P.against Q s₀ n) (P.move (P.ghost (P.against Q s₀) n) (P.against Q s₀ n))
    else moved Y (P.against Q s₀ n) (Q.move (Q.ghost (P.against Q s₀) n) (P.against Q s₀ n)) := by
  rw [against_ghost_left, against_ghost_right]
  rfl

theorem moved_of_not_mem {X : Player Sig A} {s : State Sig} {m : Option (State Sig)}
    {p : Sig.Phenomenon} (h : p ∉ X.controls) : moved X s m p = s p := by
  cases m with
  | none => rfl
  | some m => exact X.merge_of_not_mem h

/-- The trace is a fair run of the first program. -/
theorem against_left (hd : ∀ p, p ∈ X.controls → p ∉ Y.controls) (s₀ : State Sig) :
    P.RunFrom 0 (P.against Q s₀) fun m =>
      m % 2 = 0 ∧ P.move (P.ghost (P.against Q s₀) m) (P.against Q s₀ m) ≠ none where
  step m _ own := by
    obtain ⟨even, some⟩ := own
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp some
    exact ⟨s, hs, by rw [against_succ, ite_eq_left even, hs]; rfl⟩
  other m _ own p hp := by
    rw [against_succ]
    by_cases even : m % 2 = 0
    · have : P.move (P.ghost (P.against Q s₀) m) (P.against Q s₀ m) = none := by
        by_contra h
        exact own ⟨even, h⟩
      rw [ite_eq_left even, this]
      rfl
    · rw [ite_eq_right even]
      exact moved_of_not_mem (hd p hp)
  fair n := by
    refine ⟨2 * n, by omega, ?_⟩
    by_cases h : P.move (P.ghost (P.against Q s₀) (2 * n)) (P.against Q s₀ (2 * n)) = none
    · exact Or.inr h
    · exact Or.inl ⟨by omega, h⟩

/-- The trace is a fair run of the second program. -/
theorem against_right (hd : ∀ p, p ∈ X.controls → p ∉ Y.controls) (s₀ : State Sig) :
    Q.RunFrom 0 (P.against Q s₀) fun m =>
      m % 2 = 1 ∧ Q.move (Q.ghost (P.against Q s₀) m) (P.against Q s₀ m) ≠ none where
  step m _ own := by
    obtain ⟨odd, some⟩ := own
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp some
    exact ⟨s, hs, by rw [against_succ, ite_eq_right (by omega), hs]; rfl⟩
  other m _ own p hp := by
    rw [against_succ]
    by_cases even : m % 2 = 0
    · rw [ite_eq_left even]
      exact moved_of_not_mem fun h => hd p h hp
    · have : Q.move (Q.ghost (P.against Q s₀) m) (P.against Q s₀ m) = none := by
        by_contra h
        exact own ⟨by omega, h⟩
      rw [ite_eq_right even, this]
      rfl
  fair n := by
    refine ⟨2 * n + 1, by omega, ?_⟩
    by_cases h : Q.move (Q.ghost (P.against Q s₀) (2 * n + 1)) (P.against Q s₀ (2 * n + 1)) = none
    · exact Or.inr h
    · exact Or.inl ⟨by omega, h⟩

/-- A phenomenon that no program controls has the value of the first
state. -/
theorem against_const (s₀ : State Sig) {p : Sig.Phenomenon} (hX : p ∉ X.controls)
    (hY : p ∉ Y.controls) (n : Nat) : P.against Q s₀ n p = s₀ p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [against_succ]
    split
    · rw [moved_of_not_mem hX, ih]
    · rw [moved_of_not_mem hY, ih]

end Against

end Program

/-! ## Receptive, with a rescue strategy -/

namespace Player

variable (X : Player Sig A)

theorem sameView_take_le {σ τ : Play Sig A} {k m : Nat} (hkm : k ≤ m)
    (h : X.SameView (τ.take m) (σ.take m)) : X.SameView (τ.take k) (σ.take k) := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact h
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih (by omega) h.1
    · obtain rfl : k = m + 1 := by omega
      exact h

/-- The strategy that makes the steps of the player in `σ`, while the view is
the view of `σ`. After that it is the strategy `r`. (AL93, proof of
Proposition 6, with `r` in the place of "no move".) -/
def replayThen (σ : Play Sig A) (r : Strategy X) : Strategy X where
  move := fun ρ =>
    if X.SameView ρ (σ.take ρ.length) then
      if σ.agent ρ.length ∈ X.agents then some (σ.agent ρ.length, σ.state (ρ.length + 1))
      else none
    else r.move ρ
  agent_mem := by
    intro ρ m h
    split_ifs at h with h₁ h₂
    · cases h
      exact h₂
    · exact r.agent_mem h
  sameMove := by
    intro ρ ρ' h
    have hl := X.sameView_length h
    by_cases hc : X.SameView ρ (σ.take ρ.length)
    · have hc' : X.SameView ρ' (σ.take ρ'.length) := by
        rw [← hl]
        exact X.sameView_trans (X.sameView_symm h) hc
      rw [ite_eq_left hc, ite_eq_left hc', hl]
      exact X.sameMove_refl _
    · have hc' : ¬X.SameView ρ' (σ.take ρ'.length) := by
        rw [← hl]
        exact fun h' => hc (X.sameView_trans h h')
      rw [ite_eq_right hc, ite_eq_right hc']
      exact r.sameMove h

/-- **Receptive, with a rescue strategy.** `W` reads only what the player
sees. The strategy `r` keeps `W` true from each prefix of a trace of `W`: a
play that respects control is in `W`, if its view to the instant `k` is the
view of a trace of `W`, and each step of the player from `k` is the move of
`r`, with a fair number of chances. Then `I ⇒ W` is receptive for the player,
where `I` is the set of the first states of `W`.

AL93, section 4.3, has this condition for each prefix of the safety part of
`W`, with a strategy for each prefix. Here one strategy is for each prefix of
a trace of `W`. -/
theorem receptive_fromInit_of_rescue {W : Set (Trace Sig)} (closed : X.ViewClosed W)
    (r : Strategy X)
    (rescue : ∀ (t : Trace Sig) (τ : Play Sig A) (k : Nat), t ∈ W → X.Legal τ →
      (∀ n, n ≤ k → ∀ p ∈ X.sees, τ.state n p = t n p) →
      (∀ m, k ≤ m → τ.agent m ∈ X.agents →
        ∃ s, r.move (τ.take m) = some (τ.agent m, s) ∧
          ∀ p ∈ X.controls, τ.state (m + 1) p = s p) →
      (∀ n, ∃ m, n ≤ m ∧ (τ.agent m ∈ X.agents ∨ r.move (τ.take m) = none)) →
      τ.state ∈ W) :
    X.Receptive (fromInit W) := by
  intro σ hσ hQ
  have move_same : ∀ {ρ : Prefix Sig A}, X.SameView ρ (σ.take ρ.length) →
      (X.replayThen σ r).move ρ =
        if σ.agent ρ.length ∈ X.agents then some (σ.agent ρ.length, σ.state (ρ.length + 1))
        else none := fun h => ite_eq_left h
  have move_other : ∀ {ρ : Prefix Sig A}, ¬X.SameView ρ (σ.take ρ.length) →
      (X.replayThen σ r).move ρ = r.move ρ := fun h => ite_eq_right h
  refine ⟨X.replayThen σ r, ⟨hσ, fun m hm => ?_, fun n => ⟨n, le_refl n, ?_⟩⟩, ?_⟩
  · refine ⟨σ.state (m + 1), ?_, fun _ _ => rfl⟩
    rw [move_same (by rw [Play.length_take]; exact X.sameView_refl _), Play.length_take,
      ite_eq_left hm]
  · by_cases hm : σ.agent n ∈ X.agents
    · exact Or.inl hm
    · right
      rw [move_same (by rw [Play.length_take]; exact X.sameView_refl _), Play.length_take,
        ite_eq_right hm]
  rintro τ ⟨hτ, ho, hf⟩ ⟨t', ht', e₀⟩
  -- From an instant with another view, the strategy is `r`.
  have after : ∀ k, (∀ m, k ≤ m → ¬X.SameView (τ.take m) (σ.take m)) →
      (∀ m, k ≤ m → τ.agent m ∈ X.agents →
        ∃ s, r.move (τ.take m) = some (τ.agent m, s) ∧
          ∀ p ∈ X.controls, τ.state (m + 1) p = s p) ∧
      ∀ n, ∃ m, n ≤ m ∧ (τ.agent m ∈ X.agents ∨ r.move (τ.take m) = none) := by
    intro k hk
    have eq : ∀ m, k ≤ m → (X.replayThen σ r).move (τ.take m) = r.move (τ.take m) :=
      fun m hm => move_other (by rw [Play.length_take]; exact hk m hm)
    refine ⟨fun m hm ha => ?_, fun n => ?_⟩
    · obtain ⟨s, hs, hc⟩ := ho m ha
      exact ⟨s, by rw [← eq m hm]; exact hs, hc⟩
    · obtain ⟨m, hm, h⟩ := hf (max n k)
      exact ⟨m, le_trans (le_max_left _ _) hm,
        h.imp id fun h' => by rw [← eq m (le_trans (le_max_right _ _) hm)]; exact h'⟩
  by_cases v₀ : X.SameView (τ.take 0) (σ.take 0)
  · -- The first states are the same in the view: `σ` is in `W`.
    have hW : σ.state ∈ W := by
      refine hQ ⟨fun n p => if p ∈ X.sees then t' n p else σ.state 0 p,
        closed t' _ (fun n p hp => by rw [ite_eq_left hp]) ht', funext fun p => ?_⟩
      by_cases hp : p ∈ X.sees
      · show (if p ∈ X.sees then t' 0 p else σ.state 0 p) = σ.state 0 p
        rw [ite_eq_left hp, e₀]
        exact v₀ p hp
      · show (if p ∈ X.sees then t' 0 p else σ.state 0 p) = σ.state 0 p
        rw [ite_eq_right hp]
    by_cases all : ∀ k, X.SameView (τ.take k) (σ.take k)
    · refine closed σ.state τ.state (fun n p hp => ?_) hW
      have := X.sameView_last (all n) p hp
      rw [Play.last_take, Play.last_take] at this
      exact this.symm
    · -- The first instant with another view.
      have ex : ∃ k, ¬X.SameView (τ.take k) (σ.take k) := not_forall.mp all
      have hk := Nat.find_spec ex
      have hmin := fun m => Nat.find_min ex (m := m)
      obtain ⟨k, hk'⟩ : ∃ k, Nat.find ex = k + 1 := by
        cases h : Nat.find ex with
        | zero => rw [h] at hk; exact absurd v₀ hk
        | succ k => exact ⟨k, rfl⟩
      rw [hk'] at hk
      have view : X.SameView (τ.take k) (σ.take k) :=
        not_not.mp (hmin k (by omega))
      -- The step `k` is not a step of the player.
      have notX : τ.agent k ∉ X.agents := by
        intro ha
        obtain ⟨s, hs, hc⟩ := ho k ha
        rw [move_same (by rw [Play.length_take]; exact view), Play.length_take] at hs
        split_ifs at hs with hcond
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Option.some.inj hs)
        refine hk ⟨view, ⟨fun _ => hcond, fun _ => ha⟩, fun _ => h₁.symm, fun p hp => ?_⟩
        by_cases hpc : p ∈ X.controls
        · rw [hc p hpc, ← h₂]
        · rw [(hτ k).1 ha p hpc, (hσ k).1 hcond p hpc]
          simpa using X.sameView_last view p hp
      obtain ⟨o, f⟩ := after (k + 1) fun m hm h' => hk (X.sameView_take_le hm h')
      refine rescue σ.state τ k hW hτ (X.sameView_take view) (fun m hm ha => ?_) f
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · exact absurd ha notX
      · exact o m hlt ha
  · -- The first states are not the same in the view: the strategy is `r`.
    obtain ⟨o, f⟩ := after 0 fun m hm h' => v₀ (X.sameView_take_le hm h')
    refine rescue t' τ 0 ht' hτ (fun n hn p _ => ?_) o f
    obtain rfl : n = 0 := by omega
    rw [e₀]

/-- **Receptive, with a rescue program.** As
`receptive_fromInit_of_rescue`, with a program as the rescue strategy, and
with no play: a trace is in `W`, if to the instant `k` it is a trace of `W` in
what the player sees, and from `k` it is a fair run of the program. -/
theorem receptive_fromInit_of_program {W : Set (Trace Sig)} (closed : X.ViewClosed W)
    {G : Type} (P : Program X G)
    (rescue : ∀ (t u : Trace Sig) (k : Nat) (own : Nat → Prop), t ∈ W →
      (∀ n, n ≤ k → ∀ p ∈ X.sees, u n p = t n p) → P.RunFrom k u own → u ∈ W) :
    X.Receptive (fromInit W) :=
  X.receptive_fromInit_of_rescue closed P.strategy fun t τ k ht legal view outcome fair =>
    rescue t τ.state k _ ht view (P.runFrom_of_play legal outcome fair)

end Player

end Game

/-! ## The domain knowledge of a problem reads what the environment sees -/

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Models (Trace S) (F S)]
  [∀ S, DependsOnScope S (Trace S) (F S)] {Γ : Context F}

/-- The domain knowledge of a problem reads only what the environment sees:
this is the scope condition of `W`. -/
theorem Problem.knowledge_viewClosed (P : Problem Γ) (i : Γ.Interp Trace) :
    P.envPlayer.ViewClosed (P.knowledge i) := by
  intro t t' h ht k hk
  refine (Formula.depends i (Γ.stmts k).statement t t' fun n p hp => ?_).mp (ht k hk)
  exact h n p (P.W_scope k hk p hp)

end
