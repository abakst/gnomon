import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic

/-! # Syntax: signatures, phenomena, scopes, statements and formulas. -/

structure Designation where
  description: String

structure Signature where
  Phenomenon : Type
  phenomenonName : Phenomenon -> String
  denotation : Phenomenon -> Type
  designation : Phenomenon -> Designation
  [phen_fin : Fintype Phenomenon]
  [phen_deceq : DecidableEq Phenomenon]
  /-- Each phenomenon has at least one possible value. Lean finds the proof:
  from the instances, or for each phenomenon of an enumeration in turn. -/
  denotation_nonempty : ∀ p, Nonempty (denotation p) := by
    first | infer_instance | (intro p; cases p <;> infer_instance)

attribute [instance] Signature.phen_fin Signature.phen_deceq Signature.denotation_nonempty

/-- The signature of a domain that controls no phenomenon. -/
abbrev Signature.empty : Signature where
  Phenomenon := Empty
  phenomenonName := nofun
  denotation := Empty.elim
  designation := nofun
  denotation_nonempty := nofun

abbrev PhenSet (Sig : Signature) := Finset Sig.Phenomenon

/-- A map from the phenomena of `S` to the phenomena of `S'`. A phenomenon and
its image have the same type of values. -/
structure Signature.Hom (S S' : Signature) where
  map : S.Phenomenon -> S'.Phenomenon
  denotation : ∀ p, S'.denotation (map p) = S.denotation p

structure Informal Sig where
  name : String
  designation : Designation
  scope : PhenSet Sig

class Scope (Sig : Signature) (A : Type) where
  scope : A -> PhenSet Sig

instance [Scope S A] : Scope S (List A) where
  scope := List.foldr (fun a s => Scope.scope a ∪ s) {}

/-- The scope of two lists together is the union of their scopes. -/
theorem Scope.scope_append {X : Type} [Scope Sig X] (l₁ l₂ : List X) :
    (Scope.scope (l₁ ++ l₂) : PhenSet Sig) = Scope.scope l₁ ∪ Scope.scope l₂ := by
  induction l₁ with
  | nil => simp [Scope.scope]
  | cons a l ih =>
    simp only [Scope.scope, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Finset.union_assoc]

/-- A part of a list has a part of its scope. -/
theorem Scope.scope_filter {X : Type} [Scope Sig X] (l : List X) (f : X → Bool) :
    (Scope.scope (l.filter f) : PhenSet Sig) ⊆ Scope.scope l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : f a
    · simp only [List.filter_cons_of_pos h, Scope.scope, List.foldr_cons] at ih ⊢
      exact Finset.union_subset_union_right ih
    · simp only [List.filter_cons_of_neg h, Scope.scope, List.foldr_cons] at ih ⊢
      exact ih.trans Finset.subset_union_right

inductive Statement Sig A where
  | informal (i : Informal Sig)
  | formal (f : A)

inductive Formula (A : Type) where
  | atom (a : A)
  | tt
  | not (p: Formula A)
  | implies (a b : Formula A)
  | and (a b : Formula A)
  | or (a b : Formula A)

/-- Change each atom of a formula. -/
def Formula.map (g : A -> A') : Formula A -> Formula A'
  | .atom a => .atom (g a)
  | .tt => .tt
  | .not p => .not (p.map g)
  | .implies p q => .implies (p.map g) (q.map g)
  | .and p q => .and (p.map g) (q.map g)
  | .or p q => .or (p.map g) (q.map g)

def Formula.conj (Φ : List (Formula A)): Formula A :=
  match Φ with
  | [] => tt
  | [φ] => φ
  | φ :: Φ' => List.foldl .and φ Φ'


def Statement.scope (S : Signature) (A : Type) [Scope S A] (s : Statement S A) :=
  match s with
  | .informal i => i.scope
  | .formal f => Scope.scope f

instance {S : Signature} {A: Type} [Scope S A] : Scope S (Statement S A) where
  scope := Statement.scope S A

def Formula.scope (S : Signature) {A : Type} [Scope S A] (f : Formula A) : PhenSet S :=
  match f with
  | .tt => ∅
  | .atom a => Scope.scope a
  | .not p => (p.scope S)
  | .implies p q => (p.scope S) ∪ (q.scope S)
  | .and p q => (p.scope S) ∪ (q.scope S)
  | .or p q => (p.scope S) ∪ (q.scope S)

instance {S : Signature} {A : Type} [Scope S A] : Scope S (Formula A) where
  scope := Formula.scope S
