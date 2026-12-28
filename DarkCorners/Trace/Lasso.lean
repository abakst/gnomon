module

public import DarkCorners.Trace.Temporal

/-!
# A behavior as a list of states

A lasso is a list of states, then a loop of states with no end. It is a
behavior that a person can write and that a tool can find: a model finder
such as Alloy gives a behavior in this form.

A formula is true for a lasso, if a check of a finite number of instants is
true. `Ltl.within N h t φ i` is that check: the meaning of `φ` at the instant
`i`, where each temporal operator looks at `N` instants only. It is equal to
the meaning of `φ` (`Ltl.sat`), if the trace and the history of the ghost
repeat (`Repeats`): `Ltl.sat_iff_within`.

For a lasso:

- `Lasso.satisfies_iff`: a formula with no ghost.
- `Lasso.ghosted_iff`: a statement with a ghost. The history of a ghost on a
  lasso does not always repeat with the loop: a ghost can count. The theorem
  has the condition that the ghost has the same value at the start of the
  loop and after one turn (`per`). For a given lasso, it is one equation
  between two values.

## How to use it

`Ltl.within` is not a decision procedure: an action is a proposition, and
Lean has no general procedure for it. But `Ltl.within` unfolds to
quantifiers with a bound, and Lean decides those, if it decides each action.
The tactic `lasso_check [d₁, d₂, …]` does the steps: it changes the goal
with the two theorems, unfolds the check and the definitions `d₁, d₂, …`
(the formulas and the lasso), and then uses `decide`.

## Limits

- The number of instants that the check reads is `N` to the power of the
  depth of the temporal operators. For `N = 20` and depth 3, it is 8000.
- The check is for a formula. A statement that is not a formula
  (`Temporal` has no syntax) has no check.
- Each action must be decidable for a given state, and the type of a ghost
  must have a decidable equality.
- A behavior that does not repeat is not a lasso. A start of a behavior is
  not sufficient: see "Limits" in `DarkCorners.Alloy`, 5 and 6.
-/

@[expose] public section

section
variable {Sig : Signature} {G : Type}

/-! ## The check of a finite number of instants -/

/-- The meaning of a formula at the instant `i`, where each temporal operator
looks at `N` instants only. -/
def Ltl.within (N : Nat) (h : Nat → G) (t : Trace Sig) : Ltl Sig G → Nat → Prop
  | .action a, i => a.holds (h i) (t i) (t (i + 1))
  | .not φ, i => ¬ Ltl.within N h t φ i
  | .and φ ψ, i => Ltl.within N h t φ i ∧ Ltl.within N h t ψ i
  | .next φ, i => Ltl.within N h t φ (i + 1)
  | .always φ, i => ∀ k, k < N → Ltl.within N h t φ (i + k)
  | .eventually φ, i => ∃ k, k < N ∧ Ltl.within N h t φ (i + k)
  | .weakUntil φ ψ, i =>
    ∀ n, n < N → (∀ k, k ≤ n → ¬ Ltl.within N h t ψ (i + k)) → Ltl.within N h t φ (i + n)

/-- The trace and the history repeat: from the instant `pre`, the state and
the ghost are the same after `p` instants. -/
def Repeats (pre p : Nat) (h : Nat → G) (t : Trace Sig) : Prop :=
  ∀ n, pre ≤ n → h (n + p) = h n ∧ t (n + p) = t n

/-- From `pre`, the trace and the history from an instant are the same after
`p` instants. -/
theorem Repeats.drop {pre p : Nat} {h : Nat → G} {t : Trace Sig} (r : Repeats pre p h t)
    {n : Nat} (hn : pre ≤ n) : hdrop h (n + p) = hdrop h n ∧ t.drop (n + p) = t.drop n := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · rw [hdrop_apply, hdrop_apply, show n + p + i = n + i + p by omega]
    exact (r (n + i) (by omega)).1
  · rw [Trace.drop_apply, Trace.drop_apply, show n + p + i = n + i + p by omega]
    exact (r (n + i) (by omega)).2

/-- Each instant after `i` is the same as one of the first `pre + p` instants
after `i`, and not a later one. -/
theorem Repeats.reduce {pre p : Nat} {h : Nat → G} {t : Trace Sig} (r : Repeats pre p h t)
    (hp : 0 < p) (i n : Nat) :
    ∃ m, m < pre + p ∧ m ≤ n ∧ hdrop h (i + n) = hdrop h (i + m) ∧
      t.drop (i + n) = t.drop (i + m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < pre + p
    · exact ⟨n, hn, Nat.le_refl n, rfl, rfl⟩
    · obtain ⟨m, hm, hmn, eh, et⟩ := ih (n - p) (by omega)
      have d := r.drop (n := i + (n - p)) (by omega)
      rw [show i + (n - p) + p = i + n by omega] at d
      exact ⟨m, hm, by omega, d.1.trans eh, d.2.trans et⟩

theorem hdrop_zero (h : Nat → G) : hdrop h 0 = h :=
  funext fun i => by rw [hdrop_apply, Nat.zero_add]

theorem Trace.drop_zero (t : Trace Sig) : t.drop 0 = t :=
  funext fun i => by rw [Trace.drop_apply, Nat.zero_add]

/-- **The check is the meaning.** If the trace and the history repeat, the
meaning of a formula from the instant `i` is its check at `i`. -/
theorem Ltl.sat_iff_within {pre p : Nat} {h : Nat → G} {t : Trace Sig} (r : Repeats pre p h t)
    (hp : 0 < p) (φ : Ltl Sig G) :
    ∀ i, φ.sat (hdrop h i) (t.drop i) ↔ φ.within (pre + p) h t i := by
  induction φ with
  | action a =>
    intro i
    simp only [Ltl.sat, Ltl.within, hdrop_apply, Trace.drop_apply, Nat.add_zero]
  | not φ ih =>
    intro i
    exact not_congr (ih i)
  | and φ ψ ihφ ihψ =>
    intro i
    exact and_congr (ihφ i) (ihψ i)
  | next φ ih =>
    intro i
    simp only [Ltl.sat, Ltl.within, hdrop_hdrop, Trace.drop_drop]
    exact ih (i + 1)
  | always φ ih =>
    intro i
    simp only [Ltl.sat, Ltl.within, hdrop_hdrop, Trace.drop_drop]
    constructor
    · intro a k _
      exact (ih (i + k)).mp (a k)
    · intro a n
      obtain ⟨m, hm, _, eh, et⟩ := r.reduce hp i n
      rw [eh, et]
      exact (ih (i + m)).mpr (a m hm)
  | eventually φ ih =>
    intro i
    simp only [Ltl.sat, Ltl.within, hdrop_hdrop, Trace.drop_drop]
    constructor
    · rintro ⟨n, a⟩
      obtain ⟨m, hm, _, eh, et⟩ := r.reduce hp i n
      rw [eh, et] at a
      exact ⟨m, hm, (ih (i + m)).mp a⟩
    · rintro ⟨k, _, a⟩
      exact ⟨k, (ih (i + k)).mpr a⟩
  | weakUntil φ ψ ihφ ihψ =>
    intro i
    simp only [Ltl.sat, Ltl.within, hdrop_hdrop, Trace.drop_drop]
    constructor
    · intro a n _ no
      exact (ihφ (i + n)).mp (a n fun k hk s => no k hk ((ihψ (i + k)).mp s))
    · intro a n no
      obtain ⟨m, hm, hmn, eh, et⟩ := r.reduce hp i n
      rw [eh, et]
      exact (ihφ (i + m)).mpr
        (a m hm fun k hk s => no k (by omega) ((ihψ (i + k)).mpr s))

/-! ## Lassos -/

/-! ## A quantifier over the value of an option

An action can say "for each `c`, if the request is `some c`, then …". The
type of `c` can have no end (a character, a number), so Lean cannot decide
the statement from its form. These theorems give a form that Lean
calculates: look at the value of the option. -/

theorem forall_eq_some_iff {α : Type} (o : Option α) (p : α → Prop) [DecidablePred p] :
    (∀ c, o = some c → p c) ↔ o.all (fun c => decide (p c)) = true := by
  cases o <;> simp

theorem forall_some_eq_iff {α : Type} (o : Option α) (p : α → Prop) [DecidablePred p] :
    (∀ c, some c = o → p c) ↔ o.all (fun c => decide (p c)) = true := by
  cases o <;> simp

/-- A list of states, then a loop of states. The loop is `first` and then
`rest`: it has one state or more. -/
structure Lasso (Sig : Signature) where
  pre : List (State Sig)
  first : State Sig
  rest : List (State Sig)

namespace Lasso

variable (l : Lasso Sig)

/-- The number of states of the loop. -/
def period : Nat := l.rest.length + 1

/-- The number of states. -/
def size : Nat := l.pre.length + l.period

/-- The place in the lists of the state at the instant `n`. -/
def place (n : Nat) : Nat :=
  if n < l.pre.length then n else l.pre.length + (n - l.pre.length) % l.period

/-- The behavior. -/
def trace : Trace Sig := fun n => (l.pre ++ l.first :: l.rest).getD (l.place n) l.first

theorem period_pos : 0 < l.period := Nat.succ_pos _

theorem place_period {n : Nat} (hn : l.pre.length ≤ n) : l.place (n + l.period) = l.place n := by
  unfold place
  rw [ite_eq_right_of_eq_false _ _ (by simp; omega), ite_eq_right_of_eq_false _ _ (by simp; omega),
    show n + l.period - l.pre.length = n - l.pre.length + l.period by omega,
    Nat.add_mod_right]

/-- The behavior of a lasso repeats, with a history that repeats. -/
theorem repeats {h : Nat → G} (per : ∀ n, l.pre.length ≤ n → h (n + l.period) = h n) :
    Repeats l.pre.length l.period h l.trace :=
  fun n hn => ⟨per n hn, by unfold trace; rw [l.place_period hn]⟩

/-- **A formula with no ghost is true for a lasso, if its check is true.** -/
theorem satisfies_iff (φ : Ltl Sig) :
    l.trace.satisfies φ ↔ φ.within l.size (fun _ => ()) l.trace 0 := by
  have a := Ltl.sat_iff_within (l.repeats (h := fun _ => ()) fun _ _ => rfl) l.period_pos φ 0
  rwa [hdrop_zero, Trace.drop_zero] at a

/-- The history of a ghost repeats, if the ghost has the same value at the
start of the loop and after one turn. -/
theorem ghist_period (st : GStep Sig G)
    (per : ghist st l.trace l.size = ghist st l.trace l.pre.length) :
    ∀ n, l.pre.length ≤ n → ghist st l.trace (n + l.period) = ghist st l.trace n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact per
  | succ n hn ih =>
    have tr : ∀ m, l.pre.length ≤ m → l.trace (m + l.period) = l.trace m :=
      fun m hm => ((l.repeats (h := fun _ => ()) fun _ _ => rfl) m hm).2
    rw [show n + 1 + l.period = n + l.period + 1 by omega, ghist_succ, ghist_succ, ih,
      tr n hn, show n + l.period + 1 = n + 1 + l.period by omega, tr (n + 1) (by omega)]

/-- **A statement with a ghost is true for a lasso, if its check is true**
and the ghost has the same value at the start of the loop and after one
turn. -/
theorem ghosted_iff (st : GStep Sig G) (body : Ltl Sig G)
    (per : ghist st l.trace l.size = ghist st l.trace l.pre.length) :
    (Temporal.ghosted st body).holds l.trace ↔
      body.within l.size (ghist st l.trace) l.trace 0 := by
  have a := Ltl.sat_iff_within (l.repeats (l.ghist_period st per)) l.period_pos body 0
  rwa [hdrop_zero, Trace.drop_zero] at a

end Lasso

/-! ## A lasso in a signature with more phenomena

A context can have the statements of a different context, with the
phenomena of the first one in place (`Stmt.subst`). Such a statement is true
for a behavior, if the first statement is true for the behavior with the
phenomena of its signature only. For a lasso, that behavior is a lasso
also. -/

/-- The lasso with the phenomena of `S` only. -/
def Lasso.restrict {S S' : Signature} (f : S.Hom S') (l : Lasso S') : Lasso S where
  pre := l.pre.map (·.restrict f)
  first := l.first.restrict f
  rest := l.rest.map (·.restrict f)

theorem Lasso.restrict_trace {S S' : Signature} (f : S.Hom S') (l : Lasso S') :
    Restrict.restrict f l.trace = (l.restrict f).trace := by
  funext n
  show (l.trace n).restrict f = _
  have place : (l.restrict f).place n = l.place n := by
    simp [Lasso.restrict, Lasso.place, Lasso.period]
  simp only [Lasso.trace, place, List.getD_eq_getElem?_getD]
  simp only [Lasso.restrict, ← List.map_cons, ← List.map_append, List.getElem?_map]
  generalize (l.pre ++ l.first :: l.rest)[l.place n]? = x
  cases x <;> rfl

/-- A statement of a different signature, for the behavior of a lasso. -/
theorem Lasso.satisfies_subst {A : Signature → Type} [∀ S, Models (Trace S) (A S)]
    [∀ S, Scope S (A S)] [Subst A Trace] {S S' : Signature} (f : S.Hom S') (a : A S)
    (l : Lasso S') :
    Models.satisfies l.trace (Subst.subst f a) ↔ Models.satisfies (l.restrict f).trace a := by
  rw [Subst.satisfies, Lasso.restrict_trace]

/-! The meaning of a statement in a model, one step at a time. The tactic
`lasso_check` uses these to come to the statement of a different signature
before it reads the formula. -/

theorem Lasso.stmt_satisfies {Sig : Signature} {B A : Type} [Scope Sig A]
    [Models B (Statement Sig A)] (b : B) (s : Stmt Sig A) :
    Models.satisfies b s ↔ satisfies_formula b s.statement :=
  Iff.rfl

theorem Lasso.formal_satisfies {S : Signature} {B A : Type} [Scope S A] [Behavior S B] [Models B A]
    (m : Structure S B) (a : A) :
    Models.satisfies m (Statement.formal a : Statement S A) ↔ Models.satisfies m.behavior a :=
  Iff.rfl

theorem Lasso.informal_satisfies {S : Signature} {B A : Type} [Scope S A] [Behavior S B]
    [Models B A] (m : Structure S B) (i : Informal S) :
    Models.satisfies m (Statement.informal i : Statement S A) ↔
      (m.interpretation i).val m.behavior :=
  Iff.rfl

theorem Ltl.within_or (N : Nat) (h : Nat → G) (t : Trace Sig) (φ ψ : Ltl Sig G) (i : Nat) :
    (Ltl.or φ ψ).within N h t i ↔ φ.within N h t i ∨ ψ.within N h t i := by
  simp only [Ltl.or, Ltl.within]
  tauto

theorem Ltl.within_implies (N : Nat) (h : Nat → G) (t : Trace Sig) (φ ψ : Ltl Sig G) (i : Nat) :
    (Ltl.implies φ ψ).within N h t i ↔ (φ.within N h t i → ψ.within N h t i) := by
  simp only [Ltl.implies, Ltl.within]
  tauto

end
