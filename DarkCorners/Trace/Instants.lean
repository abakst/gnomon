module

public import Mathlib.Order.Basic
public import Mathlib.Data.Nat.Find

/-!
# Rules for properties of the instants of a trace

A proof about a trace is often an induction on its instants. These are the
inductions that the examples need again and again, each one time. A property
of an instant is a `Nat → Prop`, or a `Nat → Bool` for a value of a ghost.
Nothing here is about a context or a game.

- `Instant.later`: something true at a later instant is true after some
  number of steps.
- `Instant.stays`, `Instant.stays_iff`: a value that each step keeps stays.
- `Instant.of_prefix`: **the invariant rule from an instant.** A property
  true to the instant `k`, and after each step from `k`, is true at each
  instant. A run of a program from the instant `k` gives the second part.
- `Instant.first_true`, `Instant.rise_after`: the first instant, and the
  first step, at which a value is true.
- `Instant.since`: where a flag comes from.
- `Instant.reach`: **the measure rule.** From each ready instant, the goal
  comes, or a ready instant with a smaller measure comes. Then the goal
  comes.
-/

@[expose] public section

namespace Instant

/-- Something true at a later instant is true after some number of steps. -/
theorem later {P : Nat → Prop} {n x : Nat} (h : n ≤ x) (hx : P x) : ∃ j, P (n + j) := by
  refine ⟨x - n, ?_⟩
  rw [show n + (x - n) = x by omega]
  exact hx

/-- A value that each step keeps is true at each later instant. -/
theorem stays {f : Nat → Bool} (h : ∀ n, f n = true → f (n + 1) = true) {a b : Nat}
    (hab : a ≤ b) (ha : f a = true) : f b = true := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ b _ ih => exact h b ih

/-- A value that stays to the next instant stays at each later instant. -/
theorem stays_iff (f : Nat → Bool) :
    (∀ n, f n = true → f (n + 1) = true) ↔ ∀ n, f n = true → ∀ k, f (n + k) = true :=
  ⟨fun h n hn k => stays h (Nat.le_add_right n k) hn, fun h n hn => h n hn 1⟩

/-- **The invariant rule from an instant.** A property that is true to the
instant `k`, and after each step from `k`, is true at each instant. -/
theorem of_prefix {P : Nat → Prop} {k : Nat} (pre : ∀ n, n ≤ k → P n)
    (step : ∀ m, k ≤ m → P (m + 1)) (n : Nat) : P n := by
  by_cases h : n ≤ k
  · exact pre n h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact step m (by omega)

/-- The first instant from `a` where `f` is true. -/
theorem first_true (f : Nat → Bool) (a k : Nat) (h : f (a + k) = true) :
    ∃ e, a ≤ e ∧ e ≤ a + k ∧ f e = true ∧ ∀ j, a ≤ j → j < e → f j = false := by
  have ex : ∃ k, f (a + k) = true := ⟨k, h⟩
  refine ⟨a + Nat.find ex, Nat.le_add_right _ _, ?_, Nat.find_spec ex, fun j h₁ h₂ => ?_⟩
  · have := Nat.find_min' ex h
    omega
  · have := Nat.find_min ex (m := j - a) (by omega)
    rw [show a + (j - a) = j by omega] at this
    simpa using this

/-- The first step from `a` where `f` becomes true. -/
theorem rise_after (f : Nat → Bool) (a k : Nat) (h₀ : f a = false) (h : f (a + k) = true) :
    ∃ e, a ≤ e ∧ e < a + k ∧ f e = false ∧ f (e + 1) = true ∧
      ∀ j, a ≤ j → j ≤ e → f j = false := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := first_true f a k h
  have lt : a < e := by
    rcases Nat.eq_or_lt_of_le h₁ with rfl | h
    · rw [h₀] at h₃
      exact absurd h₃ (by simp)
    · exact h
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  exact ⟨e, by omega, by omega, h₄ e (by omega) (by omega), h₃, fun j a b => h₄ j a (by omega)⟩

/-- Where a flag comes from. If each step makes the flag true by an event, or
keeps it with no wait, then a flag that is true at an instant comes from an
event before with no wait between, or it was true at the first instant and
no wait is before. -/
theorem since {flag ev wait : Nat → Prop}
    (step : ∀ n, flag (n + 1) → ev n ∨ (flag n ∧ ¬wait n)) : ∀ n, flag n →
      (∃ r, r < n ∧ ev r ∧ ∀ j, r < j → j < n → ¬wait j) ∨ (flag 0 ∧ ∀ j, j < n → ¬wait j) := by
  intro n
  induction n with
  | zero => exact fun h => Or.inr ⟨h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro h
    rcases step n h with e | ⟨f, w⟩
    · exact Or.inl ⟨n, Nat.lt_succ_self n, e, fun j a b => by omega⟩
    · have last : ∀ j, n ≤ j → j < n + 1 → ¬wait j := fun j a b => by
        obtain rfl : j = n := by omega
        exact w
      rcases ih f with ⟨r, hr, e, no⟩ | ⟨z, no⟩
      · exact Or.inl ⟨r, by omega, e, fun j a b =>
          (Nat.lt_or_ge j n).elim (no j a) fun c => last j c b⟩
      · exact Or.inr ⟨z, fun j b => (Nat.lt_or_ge j n).elim (no j) fun c => last j c b⟩

/-- **The measure rule.** From each ready instant, the goal comes at that
instant or later, or a ready instant with a smaller measure comes. Then from
each ready instant the goal comes. -/
theorem reach {ready good : Nat → Prop} (μ : Nat → Nat)
    (step : ∀ m, ready m → (∃ x, m ≤ x ∧ good x) ∨ ∃ x, m ≤ x ∧ ready x ∧ μ x < μ m) :
    ∀ m, ready m → ∃ k, good (m + k) := by
  suffices h : ∀ d m, μ m ≤ d → ready m → ∃ k, good (m + k) from fun m => h _ m (Nat.le_refl _)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hd hr
    rcases step m hr with ⟨x, hx, g⟩ | ⟨x, hx, r, lt⟩
    · exact later hx g
    · obtain ⟨k, hk⟩ := ih (μ x) (by omega) x (Nat.le_refl _) r
      exact later (show m ≤ x + k by omega) hk

end Instant
