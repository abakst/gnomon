import DarkCorners.Core.Syntax

/-! # Semantics: behaviors, formalisms, structures, satisfaction and entailment. -/

class Behavior (Sig : Signature) (Bx : Type) where
  agree : PhenSet Sig -> Bx -> Bx -> Prop
  equiv : ∀ X, Equivalence (agree X)
  agree_mono : X ⊆ Y -> agree Y m m' -> agree X m m'

def Depends Sig Bx [Behavior Sig Bx] (X : PhenSet Sig) (P : Bx -> Prop) :=
  ∀ b₁ b₂, Behavior.agree X b₁ b₂ -> (P b₁ <-> P b₂)

class Models (B : outParam Type) (A : Type) where
  satisfies : B -> A -> Prop

instance { A : Type } : Models A (A -> Prop) where
  satisfies := fun a p => p a

-- The interpretation of an informal statement is a set of behaviors that depend only on its scope
def Interpretation S B [Behavior S B] :=
  (i : Informal S) -> { p // Depends S B (i.scope) p }

def satisfies_formula [Models B A] (b : B) (f : Formula A):  Prop :=
  match f with
  | .tt => True
  | .atom a => Models.satisfies b a
  | .not f => ¬ satisfies_formula b f
  | .implies p q => satisfies_formula b p -> satisfies_formula b q
  | .and p q => satisfies_formula b p ∧ satisfies_formula b q
  | .or p q => satisfies_formula b p ∨ satisfies_formula b q

instance {B A : Type} [Models B A]: Models B (Formula A) where
  satisfies := satisfies_formula

structure Structure S B [Behavior S B] where
  interpretation : Interpretation S B
  behavior : B

instance {S : Signature} {B A : Type} [Scope S A] [Behavior S B] [Models B A] : Models (Structure S B) (Statement S A) where
  satisfies := fun struct stmt =>
    match stmt with
    | .informal i => (struct.interpretation i).val struct.behavior
    | .formal f => Models.satisfies struct.behavior f

section variable {S : Signature} {A : Type} (B : Type) [Behavior S B] [Scope S A] [Models B A]

def Entails (ps : List A) (q : A): Prop :=
  ∀ (b : B), List.Forall (Models.satisfies b) ps -> Models.satisfies b q

/-- `ps ⊢[B] q`: the formulas `ps` entail `q` over behaviors of type `B`. -/
notation:25 ps:26 " ⊢[" B "] " q:26 => Entails B ps q

def Valid (a : A) := [] ⊢[B] a

/-- Cut: if `Γ₁` with `M` gives `r`, and `Γ₂` gives each formula of `M`, then
`Γ₁` with `Γ₂` gives `r`. -/
theorem Entails.cut {Γ₁ Γ₂ M : List A} {r : A}
    (h₁ : Γ₁ ++ M ⊢[B] r) (h₂ : ∀ m ∈ M, Γ₂ ⊢[B] m) : Γ₁ ++ Γ₂ ⊢[B] r := by
  intro m hm
  rw [List.forall_iff_forall_mem] at hm
  apply h₁ m
  rw [List.forall_iff_forall_mem]
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hm x (List.mem_append_left _ h)
  · exact h₂ x h m (List.forall_iff_forall_mem.mpr fun y hy => hm y (List.mem_append_right _ hy))
