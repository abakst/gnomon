module

public import DarkCorners.Core
public import Mathlib.Data.Fintype.Inv

/-!
# Traces and LTL

A trace is an infinite sequence of states. A state gives a value to each
phenomenon.

An LTL formula is made from actions. An action is a relation between one
state and the next state. The data reasoning is in the actions. The
temporal operators are applied to formulas only.

An action can also read a *ghost*: a value that is not in the trace, but that
the trace determines. A ghost has a type `G`, and a formula that reads it is an
`Ltl Sig G`. The meaning of such a formula is given beside a history: the value
of the ghost at each instant (`Ltl.sat`). With no ghost, `G` is `Unit`: `Ltl Sig`
is `Ltl Sig Unit`, and `Trace.satisfies` is its meaning.
`DarkCorners.Trace.Temporal` makes the history from the trace.

This file gives the trace instance of `Behavior`, and the instance of
`Formalism` for LTL formulas.
-/

@[expose] public section

section
variable {Sig : Signature} {G : Type}

/-- A state gives a value to each phenomenon. -/
abbrev State (Sig : Signature) := (p : Sig.Phenomenon) → Sig.denotation p

/-- A trace is an infinite sequence of states -/
def Trace (Sig : Signature) := Nat → State Sig

/-- There is a trace: each phenomenon has a value. -/
instance : Nonempty (Trace Sig) :=
  ⟨fun _ _ => Classical.choice inferInstance⟩

/-- The trace from instant `n`. -/
def Trace.drop (t : Trace Sig) (n : Nat) : Trace Sig :=
  fun i => t (n + i)

/-- Two traces agree on `X`: at each instant, each phenomenon in `X` has the
same value in the two traces. -/
def Trace.agree (X : PhenSet Sig) (t t' : Trace Sig) : Prop :=
  ∀ n, ∀ p ∈ X, t n p = t' n p

/-- State `i` of `t.drop n` is state `n + i` of `t`. -/
theorem Trace.drop_apply (t : Trace Sig) (n i : Nat) : t.drop n i = t (n + i) :=
  rfl

theorem Trace.drop_drop (t : Trace Sig) (n k : Nat) : (t.drop n).drop k = t.drop (n + k) := by
  funext i
  simp only [Trace.drop, Nat.add_assoc]

lemma Trace.agree_drop {X : PhenSet Sig} {t t' : Trace Sig} (h : Trace.agree X t t') (n : Nat) :
    Trace.agree X (t.drop n) (t'.drop n) :=
  fun i p hp => h (n + i) p hp

lemma Trace.agree_mono {X Y : PhenSet Sig} {t t' : Trace Sig} (hXY : X ⊆ Y)
    (h : Trace.agree Y t t') : Trace.agree X t t' :=
  fun n p hp => h n p (hXY hp)

instance : Behavior Sig (Trace Sig) where
  nonempty := inferInstance
  agree := Trace.agree
  equiv _ := {
    refl := fun _ _ _ _ => rfl
    symm := fun h n p hp => (h n p hp).symm
    trans := fun h₁ h₂ n p hp => (h₁ n p hp).trans (h₂ n p hp) }
  agree_mono := Trace.agree_mono
  agree_union := fun h₁ h₂ n p hp => (Finset.mem_union.mp hp).elim (h₁ n p) (h₂ n p)

/-! ## Actions -/

/-- An action is a relation between a state and the next state. It can also
read a ghost of type `G`: its value at the first of the two states.

- `scope` is the set of phenomena that the action reads. The ghost is not a
  phenomenon, and it is in no scope.
- `depends` is the proof that the action reads only those phenomena.
- `term` is the action as data, for reports and tools (`DarkCorners.IR`).
  It takes the function that gives the name of each phenomenon.
  Nothing proves that the term and `holds` have the same meaning.

Use `action%` or `atom%` (`DarkCorners.Trace.Elab`) to make an action. They
calculate `scope`, `depends` and `term`. -/
structure Action (Sig : Signature) (G : Type := Unit) where
  holds : G → State Sig → State Sig → Prop
  scope : PhenSet Sig
  depends : ∀ (g : G) (s₁ s₁' s₂ s₂' : State Sig),
    (∀ p ∈ scope, s₁ p = s₂ p) → (∀ p ∈ scope, s₁' p = s₂' p) →
    (holds g s₁ s₁' ↔ holds g s₂ s₂')
  term : (Sig.Phenomenon → String) → DarkCorners.IR

/-! ## LTL -/

/-- LTL formulas. The atoms are actions, which can read a ghost of
type `G`. -/
inductive Ltl (Sig : Signature) (G : Type := Unit) where
  | action (a : Action Sig G)
  | not (φ : Ltl Sig G)
  | and (φ ψ : Ltl Sig G)
  | next (φ : Ltl Sig G)
  | always (φ : Ltl Sig G)
  | eventually (φ : Ltl Sig G)
  /-- `φ W ψ` (weak until): `φ` holds at each instant before the first instant
  at which `ψ` holds; if `ψ` never holds, `φ` holds at each instant. -/
  | weakUntil (φ ψ : Ltl Sig G)

def Ltl.scope (l : Ltl Sig G) : PhenSet Sig :=
  match l with
  | .action a => a.scope
  | .not φ => φ.scope
  | .and φ ψ => φ.scope ∪ ψ.scope
  | .next φ => φ.scope
  | .always φ => φ.scope
  | .eventually φ => φ.scope
  | .weakUntil φ ψ => φ.scope ∪ ψ.scope

instance : Scope Sig (Ltl Sig G) where
  scope := Ltl.scope

/-- `φ` or `ψ`. -/
def Ltl.or (φ ψ : Ltl Sig G) : Ltl Sig G :=
  .not (.and (.not φ) (.not ψ))

/-- If `φ`, then `ψ`. -/
def Ltl.implies (φ ψ : Ltl Sig G) : Ltl Sig G :=
  .not (.and φ (.not ψ))

/-- `□ φ`: `φ` holds at each instant from now. -/
prefix:40 "□ " => Ltl.always
/-- `◇ φ`: `φ` holds at some instant from now. -/
prefix:40 "◇ " => Ltl.eventually
/-- `○ φ`: `φ` holds at the next instant. -/
prefix:40 "○ " => Ltl.next

/-- A formula as a term. `Ltl.or` and `Ltl.implies` are found again from
their definitions. -/
def Ltl.term (name : Sig.Phenomenon → String) : Ltl Sig G → DarkCorners.IR
  | .action a => a.term name
  | .not (.and (.not φ) (.not ψ)) => .app "or" [φ.term name, ψ.term name]
  | .not (.and φ (.not ψ)) => .app "=>" [φ.term name, ψ.term name]
  | .not φ => .app "not" [φ.term name]
  | .and φ ψ => .app "and" [φ.term name, ψ.term name]
  | .next φ => .app "next" [φ.term name]
  | .always φ => .app "always" [φ.term name]
  | .eventually φ => .app "eventually" [φ.term name]
  | .weakUntil φ ψ => .app "unless" [φ.term name, ψ.term name]

/-- A history from instant `n`, as `Trace.drop`. -/
def hdrop (h : Nat → G) (n : Nat) : Nat → G :=
  fun i => h (n + i)

theorem hdrop_apply (h : Nat → G) (n i : Nat) : hdrop h n i = h (n + i) :=
  rfl

theorem hdrop_hdrop (h : Nat → G) (n k : Nat) : hdrop (hdrop h n) k = hdrop h (n + k) := by
  funext i
  simp only [hdrop, Nat.add_assoc]

/-- `φ.sat h t`: the trace `t` is a model of the formula `φ`, if `h` gives the
value of the ghost at each instant. The history moves with the trace. -/
def Ltl.sat : (Nat → G) → Trace Sig → Ltl Sig G → Prop
  | h, t, .action a => a.holds (h 0) (t 0) (t 1)
  | h, t, .not φ => ¬ Ltl.sat h t φ
  | h, t, .and φ ψ => Ltl.sat h t φ ∧ Ltl.sat h t ψ
  | h, t, .next φ => Ltl.sat (hdrop h 1) (t.drop 1) φ
  | h, t, .always φ => ∀ n, Ltl.sat (hdrop h n) (t.drop n) φ
  | h, t, .eventually φ => ∃ n, Ltl.sat (hdrop h n) (t.drop n) φ
  | h, t, .weakUntil φ ψ =>
    ∀ n, (∀ k ≤ n, ¬ Ltl.sat (hdrop h k) (t.drop k) ψ) → Ltl.sat (hdrop h n) (t.drop n) φ

/-- `t.satisfies φ`: the trace `t` is a model of the formula `φ`, which reads
no ghost. -/
def Trace.satisfies (t : Trace Sig) (φ : Ltl Sig) : Prop :=
  φ.sat (fun _ => ()) t

/-- With one history, a formula has the same truth value on two traces that
agree on its scope. -/
theorem Ltl.sat_depends (φ : Ltl Sig G) :
    ∀ (h : Nat → G) (t t' : Trace Sig), Trace.agree φ.scope t t' → (φ.sat h t ↔ φ.sat h t') := by
  induction φ with
  | action a =>
    intro h t t' ag
    exact a.depends (h 0) (t 0) (t 1) (t' 0) (t' 1) (ag 0) (ag 1)
  | not φ ih =>
    intro h t t' ag
    exact not_congr (ih h t t' ag)
  | and φ ψ ihφ ihψ =>
    intro h t t' ag
    exact and_congr
      (ihφ h t t' (Trace.agree_mono Finset.subset_union_left ag))
      (ihψ h t t' (Trace.agree_mono Finset.subset_union_right ag))
  | next φ ih =>
    intro h t t' ag
    exact ih _ _ _ (Trace.agree_drop ag 1)
  | always φ ih =>
    intro h t t' ag
    exact forall_congr' fun n => ih _ _ _ (Trace.agree_drop ag n)
  | eventually φ ih =>
    intro h t t' ag
    exact exists_congr fun n => ih _ _ _ (Trace.agree_drop ag n)
  | weakUntil φ ψ ihφ ihψ =>
    intro h t t' ag
    have hφ := Trace.agree_mono Finset.subset_union_left ag
    have hψ := Trace.agree_mono Finset.subset_union_right ag
    exact forall_congr' fun n =>
      imp_congr
        (forall_congr' fun k => imp_congr_right fun _ =>
          not_congr (ihψ _ _ _ (Trace.agree_drop hψ k)))
        (ihφ _ _ _ (Trace.agree_drop hφ n))

/-- A formula has the same truth value on two traces that agree on its scope. -/
theorem Ltl.depends (φ : Ltl Sig) (t t' : Trace Sig) (h : Trace.agree φ.scope t t') :
    t.satisfies φ ↔ t'.satisfies φ :=
  φ.sat_depends _ t t' h

instance : Models (Trace Sig) (Ltl Sig) where
  satisfies := Trace.satisfies

instance : DependsOnScope Sig (Trace Sig) (Ltl Sig) := ⟨fun φ => Ltl.depends φ⟩

/-! ## Substitution of phenomena -/

section
variable {S S' : Signature}

/-- The state over `S` that reads each phenomenon at its image. -/
def State.restrict (f : S.Hom S') (s : State S') : State S :=
  fun p => cast (f.denotation p) (s (f.map p))

/-- The trace over `S` that reads each phenomenon at its image. -/
def Trace.restrict (f : S.Hom S') (t : Trace S') : Trace S :=
  fun n => (t n).restrict f

theorem Trace.restrict_drop (f : S.Hom S') (t : Trace S') (n : Nat) :
    (t.drop n).restrict f = (t.restrict f).drop n :=
  rfl

instance : Restrict Trace where
  restrict := Trace.restrict
  agree := by
    intro S S' f X t t'
    constructor
    · intro h n p hp
      exact congrArg (cast (f.denotation p)) (h n _ (Finset.mem_image_of_mem _ hp))
    · intro h n q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact (cast_inj (f.denotation p)).mp (h n p hp)

/-- The state over `S'` that has the values of `s` at the images, and the
values of `base` at the other phenomena. Lean can calculate it: it looks for
the phenomenon with a given image in the finite type of phenomena. -/
def State.extend (f : S.Hom S') (hf : Function.Injective f.map) (s : State S)
    (base : State S') : State S' :=
  fun q =>
    if h : ∃ p, f.map p = q then
      have h' : ∃! p, f.map p = q := h.elim fun p hp => ⟨p, hp, fun _ hp' => hf (hp'.trans hp.symm)⟩
      cast ((f.denotation _).symm.trans (congrArg S'.denotation (Fintype.choose_spec _ h')))
        (s (Fintype.choose (fun p => f.map p = q) h'))
    else base q

/-- At an image, the extension has the value of `s`. -/
theorem State.extend_image (f : S.Hom S') (hf : Function.Injective f.map) (s : State S)
    (base : State S') (p : S.Phenomenon) :
    s.extend f hf base (f.map p) = cast (f.denotation p).symm (s p) := by
  have h : ∃ p', f.map p' = f.map p := ⟨p, rfl⟩
  simp only [State.extend, dite_eq_left h]
  exact eq_of_heq ((cast_heq _ _).trans
    ((congr_arg_heq s (hf (Fintype.choose_spec (fun p' => f.map p' = f.map p) _))).trans
      (cast_heq _ _).symm))

/-- Outside the image, the extension has the value of `base`. -/
theorem State.extend_fresh (f : S.Hom S') (hf : Function.Injective f.map) (s : State S) (base : State S') (q : S'.Phenomenon)
    (hq : q ∉ Finset.univ.image f.map) : s.extend f hf base q = base q := by
  have h : ¬ ∃ p, f.map p = q := fun ⟨p, hp⟩ => hq (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩)
  simp only [State.extend, dite_eq_right h]

/-- The trace over `S'` that has the values of `t` at the images, and the
values of `base` at the other phenomena. -/
def Trace.extend (f : S.Hom S') (hf : Function.Injective f.map) (t : Trace S)
    (base : Trace S') : Trace S' :=
  fun n => (t n).extend f hf (base n)

instance : Extend Trace where
  extend := Trace.extend
  restrict_extend := by
    intro S S' f hf t base
    funext n p
    simp [Restrict.restrict, Trace.restrict, Trace.extend, State.restrict,
      State.extend_image f hf]
  agree_base := by
    intro S S' f hf t base n q hq
    exact State.extend_fresh f hf (t n) (base n) q (Finset.mem_sdiff.mp hq).2

/-- An action after substitution. It reads the images of the phenomena, and
its term has the names of the images. -/
def Action.subst (f : S.Hom S') (a : Action S G) : Action S' G where
  holds := fun g s s' => a.holds g (s.restrict f) (s'.restrict f)
  scope := a.scope.image f.map
  depends := fun _ _ _ _ _ h h' =>
    a.depends _ _ _ _ _
      (fun p hp => congrArg (cast (f.denotation p)) (h _ (Finset.mem_image_of_mem _ hp)))
      (fun p hp => congrArg (cast (f.denotation p)) (h' _ (Finset.mem_image_of_mem _ hp)))
  term := fun name => a.term (name ∘ f.map)

/-- A formula after substitution. -/
def Ltl.subst (f : S.Hom S') : Ltl S G -> Ltl S' G
  | .action a => .action (a.subst f)
  | .not φ => .not (φ.subst f)
  | .and φ ψ => .and (φ.subst f) (ψ.subst f)
  | .next φ => .next (φ.subst f)
  | .always φ => .always (φ.subst f)
  | .eventually φ => .eventually (φ.subst f)
  | .weakUntil φ ψ => .weakUntil (φ.subst f) (ψ.subst f)

theorem Ltl.subst_scope (f : S.Hom S') (φ : Ltl S G) :
    (φ.subst f).scope = φ.scope.image f.map := by
  induction φ with
  | action a => rfl
  | not φ ih | next φ ih | always φ ih | eventually φ ih => exact ih
  | and φ ψ ihφ ihψ | weakUntil φ ψ ihφ ihψ =>
    simp only [Ltl.subst, Ltl.scope, Finset.image_union, ihφ, ihψ]

theorem Ltl.subst_sat (f : S.Hom S') (φ : Ltl S G) :
    ∀ (h : Nat → G) (t : Trace S'), (φ.subst f).sat h t ↔ φ.sat h (t.restrict f) := by
  induction φ with
  | action a => intro h t; exact Iff.rfl
  | not φ ih => intro h t; exact not_congr (ih h t)
  | and φ ψ ihφ ihψ => intro h t; exact and_congr (ihφ h t) (ihψ h t)
  | next φ ih => intro h t; exact ih _ _
  | always φ ih => intro h t; exact forall_congr' fun n => ih _ _
  | eventually φ ih => intro h t; exact exists_congr fun n => ih _ _
  | weakUntil φ ψ ihφ ihψ =>
    intro h t
    exact forall_congr' fun n =>
      imp_congr (forall_congr' fun k => imp_congr_right fun _ => not_congr (ihψ _ _)) (ihφ _ _)

theorem Ltl.subst_satisfies (f : S.Hom S') (φ : Ltl S) (t : Trace S') :
    t.satisfies (φ.subst f) ↔ (t.restrict f).satisfies φ :=
  φ.subst_sat f _ t

instance : Subst Ltl Trace where
  subst := Ltl.subst
  scope := Ltl.subst_scope
  satisfies := fun f φ t => Ltl.subst_satisfies f φ t

end

/-! ## Unfolding lemmas

Each lemma says what it means for a trace to satisfy one form of formula.
The tactic `unfold_ltl` (`DarkCorners.Trace.Tactic`) uses them. -/

variable (t : Trace Sig) (φ ψ : Ltl Sig)

theorem Trace.satisfies_action (a : Action Sig) :
    t.satisfies (.action a) ↔ a.holds () (t 0) (t 1) :=
  Iff.rfl

theorem Trace.satisfies_not : t.satisfies (.not φ) ↔ ¬ t.satisfies φ :=
  Iff.rfl

theorem Trace.satisfies_and : t.satisfies (.and φ ψ) ↔ t.satisfies φ ∧ t.satisfies ψ :=
  Iff.rfl

theorem Trace.satisfies_or : t.satisfies (.or φ ψ) ↔ t.satisfies φ ∨ t.satisfies ψ := by
  simp only [Ltl.or, Trace.satisfies, Ltl.sat]
  tauto

theorem Trace.satisfies_implies :
    t.satisfies (.implies φ ψ) ↔ (t.satisfies φ → t.satisfies ψ) := by
  simp only [Ltl.implies, Trace.satisfies, Ltl.sat]
  tauto

theorem Trace.satisfies_next : t.satisfies (.next φ) ↔ (t.drop 1).satisfies φ :=
  Iff.rfl

theorem Trace.satisfies_always : t.satisfies (.always φ) ↔ ∀ n, (t.drop n).satisfies φ :=
  Iff.rfl

theorem Trace.satisfies_eventually :
    t.satisfies (.eventually φ) ↔ ∃ n, (t.drop n).satisfies φ :=
  Iff.rfl

theorem Trace.satisfies_weakUntil :
    t.satisfies (.weakUntil φ ψ) ↔
      ∀ n, (∀ k ≤ n, ¬ (t.drop k).satisfies ψ) → (t.drop n).satisfies φ :=
  Iff.rfl

/-- For LTL, the `satisfies` of the formalism is `Trace.satisfies`. -/
theorem Ltl.formalism_satisfies : Models.satisfies t φ ↔ t.satisfies φ :=
  Iff.rfl

/-! The same lemmas for a formula that reads a ghost with the history `h`. -/

section
variable (h : Nat → G) (φ ψ : Ltl Sig G)

theorem Ltl.sat_action (a : Action Sig G) :
    (Ltl.action a).sat h t ↔ a.holds (h 0) (t 0) (t 1) :=
  Iff.rfl

theorem Ltl.sat_not : (Ltl.not φ).sat h t ↔ ¬ φ.sat h t :=
  Iff.rfl

theorem Ltl.sat_and : (Ltl.and φ ψ).sat h t ↔ φ.sat h t ∧ ψ.sat h t :=
  Iff.rfl

theorem Ltl.sat_or : (Ltl.or φ ψ).sat h t ↔ φ.sat h t ∨ ψ.sat h t := by
  simp only [Ltl.or, Ltl.sat]
  tauto

theorem Ltl.sat_implies : (Ltl.implies φ ψ).sat h t ↔ (φ.sat h t → ψ.sat h t) := by
  simp only [Ltl.implies, Ltl.sat]
  tauto

theorem Ltl.sat_next : (Ltl.next φ).sat h t ↔ φ.sat (hdrop h 1) (t.drop 1) :=
  Iff.rfl

theorem Ltl.sat_always : (Ltl.always φ).sat h t ↔ ∀ n, φ.sat (hdrop h n) (t.drop n) :=
  Iff.rfl

theorem Ltl.sat_eventually :
    (Ltl.eventually φ).sat h t ↔ ∃ n, φ.sat (hdrop h n) (t.drop n) :=
  Iff.rfl

theorem Ltl.sat_weakUntil :
    (Ltl.weakUntil φ ψ).sat h t ↔
      ∀ n, (∀ k ≤ n, ¬ ψ.sat (hdrop h k) (t.drop k)) → φ.sat (hdrop h n) (t.drop n) :=
  Iff.rfl

end

end
