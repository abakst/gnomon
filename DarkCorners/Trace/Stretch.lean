import DarkCorners.Trace.Game

/-!
# Stretches of a trace, and closure under stuttering

`StutterClosed P` is the condition of Abadi and Lamport on a property: `P`
does not separate a trace from the same trace with states repeated. The game
form of "consistent" asks for it (`DarkCorners.Trace.GameForm`).
`DarkCorners.Trace.StutterClosed` has the theorems that give it for
statements.

- `Stretch f`: `f` is a map of instants that starts at 0, goes up by 0 or 1
  at each instant, and has no bound.
- `t.stretch f`: the trace `t` with each state repeated as `f` says.
- `StutterClosed P`: a trace and each stretch of it are together in `P` or
  together not in `P`.
-/

open DarkCorners

/-! ## Stretches -/

/-- A map of instants that repeats each instant a finite number of times, at
least one time. -/
structure Stretch (f : Nat → Nat) : Prop where
  zero : f 0 = 0
  step : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1
  unbounded : ∀ n, ∃ m, n ≤ f m

namespace Stretch

variable {f : Nat → Nat}

theorem id : Stretch (fun n => n) :=
  ⟨rfl, fun _ => Or.inr rfl, fun n => ⟨n, Nat.le_refl n⟩⟩

theorem mono (hf : Stretch f) {m n : Nat} (h : m ≤ n) : f m ≤ f n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have := ih (Nat.lt_succ_iff.mp hlt)
      rcases hf.step n with e | e <;> omega
    · rw [Nat.le_antisymm h hge]

/-- Each instant has a first copy. -/
theorem first (hf : Stretch f) (n : Nat) : ∃ m, f m = n ∧ ∀ k, k < m → f k < n := by
  classical
  have ex := hf.unbounded n
  refine ⟨Nat.find ex, ?_, fun k hk => Nat.lt_of_not_ge (Nat.find_min ex hk)⟩
  have hge := Nat.find_spec ex
  rcases hm : Nat.find ex with _ | k
  · rw [hm, hf.zero] at hge
    rw [hf.zero]
    omega
  · rw [hm] at hge
    have hk : ¬ n ≤ f k := Nat.find_min ex (by omega)
    rcases hf.step k with e | e <;> omega

/-- The map from an instant on is a stretch. -/
theorem drop (hf : Stretch f) (n : Nat) : Stretch (fun i => f (n + i) - f n) where
  zero := by simp
  step i := by
    have h₁ := hf.mono (Nat.le_add_right n i)
    rcases hf.step (n + i) with e | e
    · left; show f (n + i + 1) - f n = _; rw [e]
    · right; show f (n + i + 1) - f n = _; rw [e]; omega
  unbounded k := by
    obtain ⟨m, hm⟩ := hf.unbounded (k + f n)
    refine ⟨max m n - n, ?_⟩
    have h₁ := hf.mono (Nat.le_max_left m n)
    have h₂ : n + (max m n - n) = max m n := by omega
    show k ≤ f (n + (max m n - n)) - f n
    rw [h₂]
    omega

theorem drop_add (hf : Stretch f) (n i : Nat) : f n + (f (n + i) - f n) = f (n + i) := by
  have := hf.mono (Nat.le_add_right n i)
  omega

/-- The map for a ghost: the ghost of a copy that is not the first one is
the ghost of the next instant. -/
def lag (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => f m + 1

theorem lag_stretch (hf : Stretch f) : Stretch (lag f) where
  zero := rfl
  step m := by
    cases m with
    | zero => right; show f 0 + 1 = 0 + 1; rw [hf.zero]
    | succ k =>
      show f (k + 1) + 1 = f k + 1 ∨ f (k + 1) + 1 = f k + 1 + 1
      rcases hf.step k with e | e <;> omega
  unbounded n := by
    obtain ⟨m, hm⟩ := hf.unbounded n
    exact ⟨m + 1, Nat.le_succ_of_le hm⟩

end Stretch

section
variable {Sig : Signature} {G : Type}

/-- The trace with each state repeated as `f` says. -/
def Trace.stretch (t : Trace Sig) (f : Nat → Nat) : Trace Sig :=
  fun n => t (f n)

theorem Trace.stretch_drop {f : Nat → Nat} (hf : Stretch f) (t : Trace Sig) (n : Nat) :
    (t.stretch f).drop n = (t.drop (f n)).stretch (fun i => f (n + i) - f n) := by
  funext i
  show t (f (n + i)) = t (f n + (f (n + i) - f n))
  rw [hf.drop_add]

theorem hdrop_stretch {f : Nat → Nat} (hf : Stretch f) (h : Nat → G) (n : Nat) :
    hdrop (fun m => h (f m)) n = fun i => hdrop h (f n) (f (n + i) - f n) := by
  funext i
  show h (f (n + i)) = h (f n + (f (n + i) - f n))
  rw [hf.drop_add]

/-- Two traces are stuttering-equivalent: they are stretches of one
trace. -/
def StutterEquiv (t t' : Trace Sig) : Prop :=
  ∃ (u : Trace Sig) (f g : Nat → Nat), Stretch f ∧ Stretch g ∧ t = u.stretch f ∧ t' = u.stretch g

/-- `P` is closed under stuttering: a trace and each stretch of it are
together in `P` or together not in `P`. -/
def StutterClosed (P : Set (Trace Sig)) : Prop :=
  ∀ (t : Trace Sig) (f : Nat → Nat), Stretch f → (t.stretch f ∈ P ↔ t ∈ P)

/-- `P` is closed under stuttering if and only if it does not separate two
stuttering-equivalent traces. -/
theorem stutterClosed_iff {P : Set (Trace Sig)} :
    StutterClosed P ↔ ∀ t t', StutterEquiv t t' → (t ∈ P ↔ t' ∈ P) := by
  constructor
  · rintro h _ _ ⟨u, f, g, hf, hg, rfl, rfl⟩
    exact (h u f hf).trans (h u g hg).symm
  · intro h t f hf
    exact h _ _ ⟨t, f, fun n => n, hf, Stretch.id, rfl, rfl⟩

namespace StutterClosed

variable {P Q : Set (Trace Sig)}

theorem univ : StutterClosed (Set.univ : Set (Trace Sig)) :=
  fun _ _ _ => Iff.rfl

theorem compl (h : StutterClosed P) : StutterClosed Pᶜ :=
  fun t f hf => not_congr (h t f hf)

theorem inter (h : StutterClosed P) (h' : StutterClosed Q) : StutterClosed (P ∩ Q) :=
  fun t f hf => and_congr (h t f hf) (h' t f hf)

theorem union (h : StutterClosed P) (h' : StutterClosed Q) : StutterClosed (P ∪ Q) :=
  fun t f hf => or_congr (h t f hf) (h' t f hf)

/-- `P ⇒ Q`: the property of part 1 of the game form. -/
theorem imp (h : StutterClosed P) (h' : StutterClosed Q) :
    StutterClosed {t | t ∈ P → t ∈ Q} :=
  fun t f hf => imp_congr (h t f hf) (h' t f hf)

/-- `I ⇒ P`: the property of part 2 of the game form. A stretch does not
change the first state. -/
theorem fromInit (h : StutterClosed P) : StutterClosed (Game.fromInit P) := by
  intro t f hf
  have e : t.stretch f 0 = t 0 := by show t (f 0) = t 0; rw [hf.zero]
  show ((∃ t' ∈ P, t' 0 = t.stretch f 0) → t.stretch f ∈ P) ↔ ((∃ t' ∈ P, t' 0 = t 0) → t ∈ P)
  rw [e]
  exact imp_congr Iff.rfl (h t f hf)

/-- A property "each step satisfies `a`" is closed under stuttering, if a
step that changes nothing satisfies `a`. -/
theorem steps (a : State Sig → State Sig → Prop) (refl : ∀ s, a s s) :
    StutterClosed {t : Trace Sig | ∀ n, a (t n) (t (n + 1))} := by
  intro t f hf
  constructor
  · intro h n
    obtain ⟨m, hm, least⟩ := hf.first (n + 1)
    cases m with
    | zero => rw [hf.zero] at hm; omega
    | succ k =>
      have hk := least k (Nat.lt_succ_self k)
      have e : f k = n := by rcases hf.step k with e | e <;> omega
      have := h k
      change a (t (f k)) (t (f (k + 1))) at this
      rw [e, hm] at this
      exact this
  · intro h n
    show a (t (f n)) (t (f (n + 1)))
    rcases hf.step n with e | e <;> rw [e]
    · exact refl _
    · exact h _

end StutterClosed

/-- A stretch of the restriction is the restriction of the stretch. -/
theorem Trace.restrict_stretch {S S' : Signature} (h : S.Hom S') (t : Trace S') (f : Nat → Nat) :
    (t.stretch f).restrict h = (t.restrict h).stretch f :=
  rfl

/-- The traces whose restriction is in a closed property are a closed
property. -/
theorem StutterClosed.restrict {S S' : Signature} (h : S.Hom S') {P : Set (Trace S)}
    (hP : StutterClosed P) : StutterClosed {t : Trace S' | t.restrict h ∈ P} :=
  fun t f hf => hP (t.restrict h) f hf

/-- The converse, for an injective map of phenomena: each trace is a
restriction. -/
theorem StutterClosed.of_restrict {S S' : Signature} (h : S.Hom S')
    (inj : Function.Injective h.map) {P : Set (Trace S)}
    (hP : StutterClosed {t : Trace S' | t.restrict h ∈ P}) : StutterClosed P := by
  intro t f hf
  obtain ⟨base⟩ := (inferInstance : Nonempty (Trace S'))
  have e : (Trace.extend h inj t base).restrict h = t :=
    Extend.restrict_extend (B := Trace) h inj t base
  have := hP (Trace.extend h inj t base) f hf
  simp only [Set.mem_ofPred_eq, Trace.restrict_stretch, e] at this
  exact this

end
