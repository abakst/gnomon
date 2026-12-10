import Mathlib.Data.Fintype.Basic
import DarkCorners.Core
import DarkCorners.Problems.Justification

section variable (Sig : Signature) (A : Type) [Scope Sig A]

/-- A statement with its name and its text in natural language. A statement
is the same in each problem that contains it. -/
structure Stmt where
  name : String
  text : String
  statement : Formula (Statement Sig A)

instance : Scope Sig (Stmt Sig A) where
  scope := fun s => Scope.scope s.statement

instance {B : Type} [Models B (Statement Sig A)] : Models B (Stmt Sig A) where
  satisfies := fun b s => Models.satisfies b s.statement

inductive Class where
  | eh   -- the environment controls it; hidden from the machine
  | ev   -- the environment controls it; the machine sees it
  | sv   -- the machine controls it; the environment sees it
  | sh   -- the machine controls it; hidden from the environment
  deriving DecidableEq

instance : Fintype Class :=
  ⟨ {.eh, .ev, .sh, .sv}, by intro c; cases c <;> decide ⟩

def envControls: Finset Class := { .eh, .ev }
def envReads: Finset Class := { .eh, .ev, .sv }
def machineControls: Finset Class := { .sh, .sv }
def machineReads: Finset Class := { .ev, .sh, .sv }

structure Problem where
  W : List (Stmt Sig A)
  R : List (Stmt Sig A)
  S : List (Stmt Sig A)

  phenomenonClass : Sig.Phenomenon -> Class
  W_scope :
    forall (p : Sig.Phenomenon),
      p ∈ Scope.scope W -> phenomenonClass p ∈ envReads
  R_scope :
    forall (p : Sig.Phenomenon),
      p ∈ Scope.scope R -> phenomenonClass p ∈ envReads
  S_scope :
    forall (p : Sig.Phenomenon),
      p ∈ Scope.scope S -> phenomenonClass p ∈ envReads ∩ machineReads

def Structure.satisfies_problem [Behavior Sig B] [Models B A] (m : Structure Sig B) (P : Problem Sig A): Prop :=
  List.Forall (Models.satisfies m) (P.W ++ P.S) -> List.Forall (Models.satisfies m) P.R

instance [Behavior Sig B] [Models B A] : Models (Structure Sig B) (Problem Sig A) where
  satisfies := Structure.satisfies_problem Sig A
section variable {B : Type} [Behavior Sig B] [Models B A]

local notation:25 ps:26 " ⊢ " q:26 => Entails (Structure Sig B) ps q

def Problem.Adequate (P : Problem Sig A): Prop :=
  ∀ r ∈ P.R, P.W ++ P.S ⊢ r

/-- W and S can be true together. -/
def Problem.Consistent (P : Problem Sig A) : Prop :=
  ∃ m : Structure Sig B, List.Forall (Models.satisfies m) (P.W ++ P.S)

/-- W alone does not give R: the machine has something to do. -/
def Problem.NonVacuous (P : Problem Sig A) : Prop :=
  ∃ m : Structure Sig B, List.Forall (Models.satisfies m) P.W ∧ ¬ List.Forall (Models.satisfies m) P.R

def Problem.Subproblem (P P' : Problem Sig A) :=
    ∀ p,
      (P.phenomenonClass p ∈ envControls -> P'.phenomenonClass p ∈ envControls)
    ∧ (P.phenomenonClass p ∈ envReads -> P'.phenomenonClass p ∈ envReads)
    ∧ (P'.phenomenonClass p ∈ machineReads -> P.phenomenonClass p ∈ machineReads)

/-- The end-to-end problem of a cut on the specification of `H`:

    H.W, Δ ⊢ H.R        L.W, L.S ⊢ Δ        (Δ = H.S = L.R)
    ──────────────────────────────────────────
              H.W ++ L.W, L.S ⊢ H.R

It is stated at the boundary of the lower problem, because its specification
is the specification of the lower machine. The scope proofs need only that
what the environment reads at `H`, it still reads at `L`. -/
def Problem.cut (H L : Problem Sig A) (inward : Problem.Subproblem Sig A H L) : Problem Sig A where
  W := H.W ++ L.W
  R := H.R
  S := L.S
  phenomenonClass := L.phenomenonClass
  W_scope := by
    intro p hp
    rw [Scope.scope_append] at hp
    rcases Finset.mem_union.mp hp with h | h
    · exact ((inward p).2.1 (H.W_scope p h))
    · exact L.W_scope p h
  R_scope := by
    intro p hp
    exact ((inward p).2.1 (H.R_scope p hp))
  S_scope := L.S_scope

inductive Development (J : Justification (Problem Sig A)) : Problem Sig A -> Type where
  | claim
    (P : Problem Sig A)
    (nonvacuous : P.NonVacuous)
    (consistent : P.Consistent)
    -- M,   P |- S
    (adequate : J P) : Development J P
  | expand
    (P₁ P₂ : Problem Sig A)
    -- P₁.W, Δ ⊢ P₁.R
    -- P₂.W, P₂.S ⊢ Δ
    (Cut : P₁.S = P₂.R)
    (subproblem : Problem.Subproblem Sig A P₁ P₂)
    (D₁ : Development J P₁)
    (D₂ : Development J P₂): Development J (Problem.cut Sig A P₁ P₂ subproblem)

/-- The statements that the evidence of a development trusts. With proofs in
Lean only, the list is empty. -/
def Development.trusted {J : Justification (Problem Sig A)} {P : Problem Sig A}
    [Justifies (B := Structure Sig B) (Stmt Sig A) J] (d : Development Sig A J P) :
    List (Stmt Sig A) :=
  match d with
  | Development.claim _ _ _ adequate =>
    Justifies.trusted (B := Structure Sig B) (T := Stmt Sig A) adequate
  | Development.expand _ _ _ _ d₁ d₂ => d₁.trusted ++ d₂.trusted
