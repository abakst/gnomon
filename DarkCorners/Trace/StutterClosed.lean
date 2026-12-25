import DarkCorners.Trace.Stutter
import DarkCorners.Trace.GameForm

/-!
# Properties that are closed under stuttering

In the game of `DarkCorners.Trace.Game`, a step of one side does not change
the phenomena of the other side. So for one side, a step of the other side
is a step in which it does nothing: a stuttering step. A statement must not
count these steps. Abadi and Lamport, "Composing Specifications" (1993),
section 2, "Properties": "A property P is a set of behaviors that is closed
under stuttering-equivalence". This file has the condition, and theorems
that give it.

## The condition

- `Stretch f`: `f` is a map of instants that starts at 0, goes up by 0 or 1
  at each instant, and has no bound. `t.stretch f` is the trace `t` with
  each state repeated a finite number of times, at least one time.
- `StutterEquiv t t'`: the two traces are stretches of one trace. In the
  source, two behaviors are equivalent if they are the same after the
  removal of each step that does not change the state. That definition is
  not in this file, and no theorem here connects the two.
- `StutterClosed P`: a trace and each stretch of it are together in `P` or
  together not in `P`. This is the same as: `P` does not separate two
  stuttering-equivalent traces (`stutterClosed_iff`).

## The theorems

1. **No ghost.** A formula with no `○`, in which each action reads one
   state, is closed (`Temporal.ofLtl_stutterClosed`). This is the known
   result about temporal logic with no "next". For invariance under
   stuttering, the source cites Lamport, "What good is temporal logic?",
   Information Processing 83. That paper was not read for this file.

2. **With a ghost.** The ghost at an instant is from the states before that
   instant. So a repeated state can have two values of the ghost: the value
   before the state, and the value after it. The theorem of 1 is not
   sufficient. The update must read one state (`GStep.OneState`), and a
   second update with the same state must change nothing (`GStep.Settles`).
   Then two forms are closed:

   - `□ a`, if the action `a` is true after an update with the same state
     (`Action.Quiet`). Example: "a return needs a pending call". After the
     update, the ghost has the new value of the wire, so no return is seen.
     (`Temporal.ghosted_always_stutterClosed`.)
   - a formula with no `○` in which each action reads only the ghost
     (`Ltl.GhostOnly`). Example: `□◇ (g.waiting = false)`.
     (`Temporal.ghosted_ghostOnly_stutterClosed`.)

3. The condition goes through `∧`, `¬`, `→`, substitution of phenomena, and
   sets of statements (`holds_stutterClosed`). So the two properties of the
   game form are closed, if each formal statement is closed and the reading
   of each informal statement is closed (`Problem.knowledge_stutterClosed`,
   `Solution.traces_stutterClosed`).

## Limits

- The check `Stmt.stutterFree` is syntactic, and no theorem connects it to
  this file. A statement with a ghost can pass that check and not be closed:
  a ghost that counts instants is an example.
- For an informal statement, the condition is about its reading
  (`Interpretation.StutterClosed`). A person must agree that the text does
  not count steps.
- The game form does not ask for the condition. A development states it as
  theorems about its statements.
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

end StutterClosed

/-! ## Formulas with no `○` -/

/-- The action reads one state: it does not read the next state. -/
def Action.OneState (a : Action Sig G) : Prop :=
  ∀ g s s₁ s₂, a.holds g s s₁ ↔ a.holds g s s₂

/-- The formula has no `○`, and each action of it reads one state. -/
def Ltl.NextFree : Ltl Sig G → Prop
  | .action a => a.OneState
  | .not φ => φ.NextFree
  | .and φ ψ => φ.NextFree ∧ ψ.NextFree
  | .next _ => False
  | .always φ => φ.NextFree
  | .eventually φ => φ.NextFree
  | .weakUntil φ ψ => φ.NextFree ∧ ψ.NextFree

/-- A formula with no `○` has the same truth value on a trace and on a
stretch of it, if the history of the ghost is stretched in the same way. -/
theorem Ltl.sat_stretch (φ : Ltl Sig G) (nf : φ.NextFree) :
    ∀ (h : Nat → G) (t : Trace Sig) (f : Nat → Nat), Stretch f →
      (φ.sat (fun n => h (f n)) (t.stretch f) ↔ φ.sat h t) := by
  -- The truth value from instant `n` of the stretch is that from `f n`.
  have key : ∀ {ψ : Ltl Sig G},
      (∀ (h : Nat → G) (t : Trace Sig) (f : Nat → Nat), Stretch f →
        (ψ.sat (fun n => h (f n)) (t.stretch f) ↔ ψ.sat h t)) →
      ∀ (h : Nat → G) (t : Trace Sig) (f : Nat → Nat), Stretch f → ∀ n,
        (ψ.sat (hdrop (fun m => h (f m)) n) ((t.stretch f).drop n) ↔
          ψ.sat (hdrop h (f n)) (t.drop (f n))) := by
    intro ψ ih h t f hf n
    rw [hdrop_stretch hf, Trace.stretch_drop hf]
    exact ih _ _ _ (hf.drop n)
  induction φ with
  | action a =>
    intro h t f hf
    show a.holds (h (f 0)) (t (f 0)) (t (f 1)) ↔ a.holds (h 0) (t 0) (t 1)
    rw [hf.zero]
    exact nf _ _ _ _
  | not φ ih =>
    intro h t f hf
    exact not_congr (ih nf h t f hf)
  | and φ ψ ihφ ihψ =>
    intro h t f hf
    exact and_congr (ihφ nf.1 h t f hf) (ihψ nf.2 h t f hf)
  | next φ _ => exact nf.elim
  | always φ ih =>
    intro h t f hf
    have k := key (ih nf) h t f hf
    constructor
    · intro H n
      obtain ⟨m, rfl, -⟩ := hf.first n
      exact (k m).mp (H m)
    · intro H n
      exact (k n).mpr (H (f n))
  | eventually φ ih =>
    intro h t f hf
    have k := key (ih nf) h t f hf
    constructor
    · rintro ⟨n, H⟩
      exact ⟨f n, (k n).mp H⟩
    · rintro ⟨n, H⟩
      obtain ⟨m, rfl, -⟩ := hf.first n
      exact ⟨m, (k m).mpr H⟩
  | weakUntil φ ψ ihφ ihψ =>
    intro h t f hf
    have kφ := key (ihφ nf.1) h t f hf
    have kψ := key (ihψ nf.2) h t f hf
    constructor
    · intro H n hn
      obtain ⟨m, rfl, -⟩ := hf.first n
      exact (kφ m).mp (H m fun k hk hψ => hn (f k) (hf.mono hk) ((kψ k).mp hψ))
    · intro H n hn
      refine (kφ n).mpr (H (f n) fun j hj hψ => ?_)
      obtain ⟨k, rfl, hk⟩ := hf.first j
      have hkn : k ≤ n := by
        by_contra hc
        have := hk n (Nat.lt_of_not_ge hc)
        omega
      exact hn k hkn ((kψ k).mpr hψ)

/-! ## Ghosts -/

/-- The update of the ghost reads one state. -/
def GStep.OneState (st : GStep Sig G) : Prop :=
  ∀ g s s₁ s₂, st.next g s s₁ = st.next g s s₂

/-- A second update with the same state changes nothing. -/
def GStep.Settles (st : GStep Sig G) : Prop :=
  ∀ g s, st.next (st.next g s s) s s = st.next g s s

/-- The history of the ghost on a stretch: at the first instant it is the
first value, and at each later instant it is the value after the state
before. -/
theorem ghist_stretch {st : GStep Sig G} (one : st.OneState) (settles : st.Settles)
    {f : Nat → Nat} (hf : Stretch f) (t : Trace Sig) (m : Nat) :
    ghist st (t.stretch f) m = ghist st t (Stretch.lag f m) := by
  cases m with
  | zero => rfl
  | succ m =>
    show ghist st (t.stretch f) (m + 1) = ghist st t (f m + 1)
    induction m with
    | zero =>
      rw [ghist_succ, ghist_zero, hf.zero, ghist_succ, ghist_zero]
      show st.next st.init (t (f 0)) _ = _
      rw [hf.zero]
      exact one _ _ _ _
    | succ k ih =>
      rw [ghist_succ, ih]
      show st.next (ghist st t (f k + 1)) (t (f (k + 1))) (t (f (k + 1 + 1))) = _
      rcases hf.step k with e | e
      · rw [e, ghist_succ, one _ _ (t (f k + 1)) (t (f k)), one _ _ (t (f (k + 1 + 1))) (t (f k))]
        exact settles _ _
      · rw [e, ghist_succ (n := f k + 1)]
        exact one _ _ _ _

/-- The action is true after an update with the same state: when nothing
occurs, it says nothing. -/
def Action.Quiet (st : GStep Sig G) (a : Action Sig G) : Prop :=
  ∀ g s s', a.holds (st.next g s s) s s'

/-- The action reads only the ghost. -/
def Action.GhostOnly (a : Action Sig G) : Prop :=
  ∀ g s s' r r', a.holds g s s' ↔ a.holds g r r'

/-- The formula has no `○`, and each action of it reads only the ghost. -/
def Ltl.GhostOnly : Ltl Sig G → Prop
  | .action a => a.GhostOnly
  | .not φ => φ.GhostOnly
  | .and φ ψ => φ.GhostOnly ∧ ψ.GhostOnly
  | .next _ => False
  | .always φ => φ.GhostOnly
  | .eventually φ => φ.GhostOnly
  | .weakUntil φ ψ => φ.GhostOnly ∧ ψ.GhostOnly

theorem Ltl.GhostOnly.nextFree {φ : Ltl Sig G} (go : φ.GhostOnly) : φ.NextFree := by
  induction φ with
  | action a => exact fun g s s₁ s₂ => go g s s₁ s s₂
  | not φ ih => exact ih go
  | and φ ψ ihφ ihψ => exact ⟨ihφ go.1, ihψ go.2⟩
  | next φ _ => exact go
  | always φ ih => exact ih go
  | eventually φ ih => exact ih go
  | weakUntil φ ψ ihφ ihψ => exact ⟨ihφ go.1, ihψ go.2⟩

/-- A formula that reads only the ghost has the same truth value on each
trace, for one history. -/
theorem Ltl.GhostOnly.sat_congr {φ : Ltl Sig G} (go : φ.GhostOnly) :
    ∀ (h : Nat → G) (t t' : Trace Sig), φ.sat h t ↔ φ.sat h t' := by
  induction φ with
  | action a => intro h t t'; exact go _ _ _ _ _
  | not φ ih => intro h t t'; exact not_congr (ih go h t t')
  | and φ ψ ihφ ihψ => intro h t t'; exact and_congr (ihφ go.1 h t t') (ihψ go.2 h t t')
  | next φ _ => exact go.elim
  | always φ ih => intro h t t'; exact forall_congr' fun n => ih go _ _ _
  | eventually φ ih => intro h t t'; exact exists_congr fun n => ih go _ _ _
  | weakUntil φ ψ ihφ ihψ =>
    intro h t t'
    exact forall_congr' fun n =>
      imp_congr (forall_congr' fun k => imp_congr_right fun _ => not_congr (ihψ go.2 _ _ _))
        (ihφ go.1 _ _ _)

theorem Ltl.sat_always_action (a : Action Sig G) (h : Nat → G) (t : Trace Sig) :
    (Ltl.always (.action a)).sat h t ↔ ∀ n, a.holds (h n) (t n) (t (n + 1)) := by
  show (∀ n, a.holds (h (n + 0)) (t (n + 0)) (t (n + 1))) ↔ _
  simp only [Nat.add_zero]

/-! ## Statements about traces -/

/-- The statement is closed under stuttering. -/
def Temporal.StutterClosed (φ : Temporal Sig) : Prop :=
  _root_.StutterClosed {t | φ.holds t}

/-- **No ghost.** A formula with no `○` is closed under stuttering. -/
theorem Temporal.ofLtl_stutterClosed {φ : Ltl Sig} (nf : φ.NextFree) :
    (Temporal.ofLtl φ).StutterClosed :=
  fun t f hf => φ.sat_stretch nf (fun _ => ()) t f hf

/-- **`□ a` with a ghost.** It is closed under stuttering, if the action is
true after an update with the same state. -/
theorem Temporal.ghosted_always_stutterClosed {st : GStep Sig G} {a : Action Sig G}
    (one : st.OneState) (settles : st.Settles) (aOne : a.OneState) (quiet : a.Quiet st) :
    (Temporal.ghosted st (.always (.action a))).StutterClosed := by
  intro t f hf
  show (Ltl.always (.action a)).sat (ghist st (t.stretch f)) (t.stretch f) ↔
    (Ltl.always (.action a)).sat (ghist st t) t
  rw [Ltl.sat_always_action, Ltl.sat_always_action]
  constructor
  · intro H n
    obtain ⟨m, hmn, hm⟩ := hf.first n
    have hl : Stretch.lag f m = n := by
      cases m with
      | zero => rw [← hmn, hf.zero]; rfl
      | succ k =>
        have hk := hm k (Nat.lt_succ_self k)
        show f k + 1 = n
        rcases hf.step k with e | e <;> omega
    have := H m
    rw [ghist_stretch one settles hf, hl] at this
    have this : a.holds (ghist st t n) (t (f m)) (t (f (m + 1))) := this
    rw [hmn] at this
    exact (aOne _ _ _ _).mp this
  · intro H m
    rw [ghist_stretch one settles hf]
    refine (aOne _ _ _ _).mp (?_ : a.holds _ (t (f m)) (t (f m + 1)))
    cases m with
    | zero =>
      show a.holds (ghist st t 0) (t (f 0)) (t (f 0 + 1))
      rw [hf.zero]
      exact H 0
    | succ k =>
      show a.holds (ghist st t (f k + 1)) (t (f (k + 1))) (t (f (k + 1) + 1))
      rcases hf.step k with e | e
      · rw [e, ghist_succ, one _ _ (t (f k + 1)) (t (f k))]
        exact quiet _ _ _
      · rw [e]
        exact H (f k + 1)

/-- **A formula that reads only the ghost.** It is closed under stuttering,
if it has no `○`. -/
theorem Temporal.ghosted_ghostOnly_stutterClosed {st : GStep Sig G} {φ : Ltl Sig G}
    (one : st.OneState) (settles : st.Settles) (go : φ.GhostOnly) :
    (Temporal.ghosted st φ).StutterClosed := by
  intro t f hf
  show φ.sat (ghist st (t.stretch f)) (t.stretch f) ↔ φ.sat (ghist st t) t
  have e : ghist st (t.stretch f) = fun m => ghist st t (Stretch.lag f m) :=
    funext (ghist_stretch one settles hf t)
  rw [e, go.sat_congr _ _ (t.stretch (Stretch.lag f))]
  exact φ.sat_stretch go.nextFree _ t _ (Stretch.lag_stretch hf)

/-- The two parts of a conjunction with one ghost. -/
theorem Temporal.ghosted_and_stutterClosed {st : GStep Sig G} {φ ψ : Ltl Sig G}
    (hφ : (Temporal.ghosted st φ).StutterClosed) (hψ : (Temporal.ghosted st ψ).StutterClosed) :
    (Temporal.ghosted st (.and φ ψ)).StutterClosed :=
  fun t f hf => and_congr (hφ t f hf) (hψ t f hf)

end

/-- Substitution of phenomena keeps the condition. -/
theorem Temporal.StutterClosed.subst {S S' : Signature} {φ : Temporal S} (h : φ.StutterClosed)
    (f : S.Hom S') : (φ.subst f).StutterClosed :=
  fun t g hg => h (t.restrict f) g hg

/-! ## Statements of a context -/

section
variable {Sig : Signature}

/-- Each formal atom of the formula has the property `P`. -/
def Formula.FormalAll {A : Type} (P : A → Prop) : Formula (Statement Sig A) → Prop
  | .atom (.formal f) => P f
  | .atom (.informal _) => True
  | .tt => True
  | .not p => p.FormalAll P
  | .implies p q => p.FormalAll P ∧ q.FormalAll P
  | .and p q => p.FormalAll P ∧ q.FormalAll P
  | .or p q => p.FormalAll P ∧ q.FormalAll P

/-- Each formal part of the statement is closed under stuttering. -/
def Stmt.StutterClosed (s : Stmt Sig (Temporal Sig)) : Prop :=
  s.statement.FormalAll Temporal.StutterClosed

/-- The reading of each informal statement is closed under stuttering. -/
def Interpretation.StutterClosed (i : Interpretation Sig (Trace Sig)) : Prop :=
  ∀ x, _root_.StutterClosed {t | (i x).val t}

theorem Formula.FormalAll.satisfies {i : Interpretation Sig (Trace Sig)}
    (hi : i.StutterClosed) (t : Trace Sig) {f : Nat → Nat} (hf : Stretch f) :
    ∀ φ : Formula (Statement Sig (Temporal Sig)), φ.FormalAll Temporal.StutterClosed →
      (satisfies_formula (⟨i, t.stretch f⟩ : Structure Sig (Trace Sig)) φ ↔
        satisfies_formula (⟨i, t⟩ : Structure Sig (Trace Sig)) φ) := by
  intro φ
  induction φ with
  | atom a =>
    intro hs
    cases a with
    | informal x => exact hi x t f hf
    | formal φ => exact hs t f hf
  | tt => exact fun _ => Iff.rfl
  | not p ih => exact fun hs => not_congr (ih hs)
  | implies p q ihp ihq => exact fun hs => imp_congr (ihp hs.1) (ihq hs.2)
  | and p q ihp ihq => exact fun hs => and_congr (ihp hs.1) (ihq hs.2)
  | or p q ihp ihq => exact fun hs => or_congr (ihp hs.1) (ihq hs.2)

/-- The traces that satisfy the statement are closed under stuttering. -/
theorem Stmt.StutterClosed.satisfies {s : Stmt Sig (Temporal Sig)} (hs : s.StutterClosed)
    {i : Interpretation Sig (Trace Sig)} (hi : i.StutterClosed) :
    _root_.StutterClosed {t | Models.satisfies (⟨i, t⟩ : Structure Sig (Trace Sig)) s} :=
  fun t _ hf => Formula.FormalAll.satisfies hi t hf s.statement hs

/-- The traces that satisfy each statement of a set are closed under
stuttering. -/
theorem holds_stutterClosed {K : Type} (stmts : Table K (Stmt Sig (Temporal Sig)))
    (ks : Finset K) (h : ∀ k ∈ ks, (stmts k).StutterClosed)
    {i : Interpretation Sig (Trace Sig)} (hi : i.StutterClosed) :
    _root_.StutterClosed {t | Holds (⟨i, t⟩ : Structure Sig (Trace Sig)) stmts ks} :=
  fun t f hf => forall_congr' fun k => forall_congr' fun hk => (h k hk).satisfies hi t f hf

end

theorem Formula.FormalAll.subst {S S' : Signature} (f : S.Hom S') :
    ∀ φ : Formula (Statement S (Temporal S)), φ.FormalAll Temporal.StutterClosed →
      (φ.map (Statement.subst (A := Temporal) f)).FormalAll Temporal.StutterClosed := by
  intro φ
  induction φ with
  | atom a =>
    intro h
    cases a with
    | informal x => trivial
    | formal φ => exact Temporal.StutterClosed.subst h f
  | tt => exact fun _ => trivial
  | not p ih => exact fun h => ih h
  | implies p q ihp ihq => exact fun h => ⟨ihp h.1, ihq h.2⟩
  | and p q ihp ihq => exact fun h => ⟨ihp h.1, ihq h.2⟩
  | or p q ihp ihq => exact fun h => ⟨ihp h.1, ihq h.2⟩

/-- Substitution of phenomena keeps the condition. -/
theorem Stmt.StutterClosed.subst {S S' : Signature} {s : Stmt S (Temporal S)}
    (h : s.StutterClosed) (f : S.Hom S') : (Stmt.subst (F := Temporal) f s).StutterClosed :=
  Formula.FormalAll.subst f s.statement h

/-! ## The two properties of the game form -/

section
variable {Γ : Context Temporal}

/-- The domain knowledge of a problem is closed under stuttering. -/
theorem Problem.knowledge_stutterClosed (P : Problem Γ) {i : Γ.Interp Trace}
    (h : ∀ k ∈ P.W, (Γ.stmts k).StutterClosed) (hi : Interpretation.StutterClosed i) :
    StutterClosed (P.knowledge i) :=
  holds_stutterClosed Γ.stmts P.W h hi

/-- A specification is closed under stuttering. -/
theorem Solution.traces_stutterClosed (Sol : Solution Γ.K) {i : Γ.Interp Trace}
    (h : ∀ k ∈ Sol.S, (Γ.stmts k).StutterClosed) (hi : Interpretation.StutterClosed i) :
    StutterClosed (Sol.traces (Γ := Γ) i) :=
  holds_stutterClosed Γ.stmts Sol.S h hi

/-- **The two properties of the game form are closed under stuttering**, if
each statement of the context is. -/
theorem Solution.game_stutterClosed (P : Problem Γ) (Sol : Solution Γ.K) {i : Γ.Interp Trace}
    (h : ∀ k, (Γ.stmts k).StutterClosed) (hi : Interpretation.StutterClosed i) :
    StutterClosed {t | t ∈ P.knowledge i → t ∈ Sol.traces (Γ := Γ) i} ∧
      StutterClosed (Game.fromInit (P.knowledge i)) :=
  ⟨(P.knowledge_stutterClosed (fun k _ => h k) hi).imp
      (Sol.traces_stutterClosed (fun k _ => h k) hi),
    (P.knowledge_stutterClosed (fun k _ => h k) hi).fromInit⟩

end

/-- Proves `Ltl.NextFree φ` or `Ltl.GhostOnly φ` for a formula with no `○`
whose actions are made with `atom%`. -/
macro "next_free" : tactic =>
  `(tactic| repeat' (first
    | exact fun _ _ _ _ => Iff.rfl
    | exact fun _ _ _ _ _ => Iff.rfl
    | refine ⟨?_, ?_⟩))
