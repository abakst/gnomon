import DarkCorners.Core

/-!
# Traces and LTL

A trace is an infinite sequence of states. A state gives a value to each
phenomenon.

An LTL formula is made from actions. An action is a relation between one
state and the next state. The data reasoning is in the actions. The
temporal operators are applied to formulas only.

This file gives the trace instance of `Behavior`, and the instance of
`Formalism` for LTL formulas.
-/

section
variable {Sig : Signature}

/-- A state gives a value to each phenomenon. -/
abbrev State (Sig : Signature) := (p : Sig.Phenomenon) → Sig.denotation p

/-- A trace is an infinite sequence of states -/
def Trace (Sig : Signature) := Nat → State Sig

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
  agree := Trace.agree
  equiv _ := {
    refl := fun _ _ _ _ => rfl
    symm := fun h n p hp => (h n p hp).symm
    trans := fun h₁ h₂ n p hp => (h₁ n p hp).trans (h₂ n p hp) }
  agree_mono := Trace.agree_mono

/-! ## Actions -/

/-- An action is a relation between a state and the next state.

- `scope` is the set of phenomena that the action reads.
- `depends` is the proof that the action reads only those phenomena.
- `term` is the action as data, for reports and tools (`DarkCorners.IR`).
  Nothing proves that the term and `holds` have the same meaning.

Use `action%` or `atom%` (`DarkCorners.Trace.Elab`) to make an action. They
calculate `scope`, `depends` and `term`. -/
structure Action (Sig : Signature) where
  holds : State Sig → State Sig → Prop
  scope : PhenSet Sig
  depends : ∀ s₁ s₁' s₂ s₂' : State Sig,
    (∀ p ∈ scope, s₁ p = s₂ p) → (∀ p ∈ scope, s₁' p = s₂' p) →
    (holds s₁ s₁' ↔ holds s₂ s₂')
  term : DarkCorners.IR

/-! ## LTL -/

/-- LTL formulas. The atoms are actions. -/
inductive Ltl (Sig : Signature) where
  | action (a : Action Sig)
  | not (φ : Ltl Sig)
  | and (φ ψ : Ltl Sig)
  | next (φ : Ltl Sig)
  | always (φ : Ltl Sig)
  | eventually (φ : Ltl Sig)
  /-- `φ W ψ` (weak until): `φ` holds at each instant before the first instant
  at which `ψ` holds; if `ψ` never holds, `φ` holds at each instant. -/
  | weakUntil (φ ψ : Ltl Sig)

def Ltl.scope (l : Ltl Sig): PhenSet Sig :=
  match l with
  | .action a => a.scope
  | .not φ => φ.scope
  | .and φ ψ => φ.scope ∪ ψ.scope
  | .next φ => φ.scope
  | .always φ => φ.scope
  | .eventually φ => φ.scope
  | .weakUntil φ ψ => φ.scope ∪ ψ.scope

instance : Scope Sig (Ltl Sig) where
  scope := Ltl.scope

/-- `φ` or `ψ`. -/
def Ltl.or (φ ψ : Ltl Sig) : Ltl Sig :=
  .not (.and (.not φ) (.not ψ))

/-- If `φ`, then `ψ`. -/
def Ltl.implies (φ ψ : Ltl Sig) : Ltl Sig :=
  .not (.and φ (.not ψ))

/-- `t.satisfies φ`: the trace `t` is a model of the formula `φ`. -/
def Trace.satisfies : Trace Sig → Ltl Sig → Prop
  | t, .action a => a.holds (t 0) (t 1)
  | t, .not φ => ¬ t.satisfies φ
  | t, .and φ ψ => t.satisfies φ ∧ t.satisfies ψ
  | t, .next φ => (t.drop 1).satisfies φ
  | t, .always φ => ∀ n, (t.drop n).satisfies φ
  | t, .eventually φ => ∃ n, (t.drop n).satisfies φ
  | t, .weakUntil φ ψ => ∀ n, (∀ k ≤ n, ¬ (t.drop k).satisfies ψ) → (t.drop n).satisfies φ

/-- A formula has the same truth value on two traces that agree on its scope. -/
theorem Ltl.depends (φ : Ltl Sig) :
    ∀ t t' : Trace Sig, Trace.agree φ.scope t t' → (t.satisfies φ ↔ t'.satisfies φ) := by
  induction φ with
  | action a =>
    intro t t' h
    exact a.depends (t 0) (t 1) (t' 0) (t' 1) (h 0) (h 1)
  | not φ ih =>
    intro t t' h
    exact not_congr (ih t t' h)
  | and φ ψ ihφ ihψ =>
    intro t t' h
    exact and_congr
      (ihφ t t' (Trace.agree_mono Finset.subset_union_left h))
      (ihψ t t' (Trace.agree_mono Finset.subset_union_right h))
  | next φ ih =>
    intro t t' h
    exact ih _ _ (Trace.agree_drop h 1)
  | always φ ih =>
    intro t t' h
    exact forall_congr' fun n => ih _ _ (Trace.agree_drop h n)
  | eventually φ ih =>
    intro t t' h
    exact exists_congr fun n => ih _ _ (Trace.agree_drop h n)
  | weakUntil φ ψ ihφ ihψ =>
    intro t t' h
    have hφ := Trace.agree_mono Finset.subset_union_left h
    have hψ := Trace.agree_mono Finset.subset_union_right h
    exact forall_congr' fun n =>
      imp_congr
        (forall_congr' fun k => imp_congr_right fun _ =>
          not_congr (ihψ _ _ (Trace.agree_drop hψ k)))
        (ihφ _ _ (Trace.agree_drop hφ n))

instance : Models (Trace Sig) (Ltl Sig) where
  satisfies := Trace.satisfies

instance : DependsOnScope Sig (Trace Sig) (Ltl Sig) := ⟨fun φ => Ltl.depends φ⟩

/-! ## Unfolding lemmas

Each lemma says what it means for a trace to satisfy one form of formula.
The tactic `unfold_ltl` (`DarkCorners.Trace.Tactic`) uses them. -/

variable (t : Trace Sig) (φ ψ : Ltl Sig)

theorem Trace.satisfies_action (a : Action Sig) :
    t.satisfies (.action a) ↔ a.holds (t 0) (t 1) :=
  Iff.rfl

theorem Trace.satisfies_not : t.satisfies (.not φ) ↔ ¬ t.satisfies φ :=
  Iff.rfl

theorem Trace.satisfies_and : t.satisfies (.and φ ψ) ↔ t.satisfies φ ∧ t.satisfies ψ :=
  Iff.rfl

theorem Trace.satisfies_or : t.satisfies (.or φ ψ) ↔ t.satisfies φ ∨ t.satisfies ψ := by
  simp only [Ltl.or, Trace.satisfies]
  tauto

theorem Trace.satisfies_implies :
    t.satisfies (.implies φ ψ) ↔ (t.satisfies φ → t.satisfies ψ) := by
  simp only [Ltl.implies, Trace.satisfies]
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

end
