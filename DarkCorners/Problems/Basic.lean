import Mathlib.Data.Fintype.Basic
import DarkCorners.Core
import DarkCorners.Problems.Justification

section variable (Sig : Signature) (A : Type) [Scope Sig A]

variable (J : Justification (Statement Sig A))

/-- A statement with its name and its text in natural language. A statement
is the same in each problem that contains it. -/
structure Stmt where
  name : String
  text : String
  statement : Formula (Statement Sig A)

/-- An entry of W, S or R: a statement, and the reason that it is in this
problem. -/
structure Entry where
  stmt : Stmt Sig A
  justification : J stmt.statement

instance : Scope Sig (Stmt Sig A) where
  scope := fun s => Scope.scope s.statement

instance : Scope Sig (Entry Sig A J) where
  scope := fun e => Scope.scope e.stmt

instance {B : Type} [Models B (Statement Sig A)] : Models B (Stmt Sig A) where
  satisfies := fun b s => Models.satisfies b s.statement

instance {B : Type} [Models B (Statement Sig A)] : Models B (Entry Sig A J) where
  satisfies := fun b e => Models.satisfies b e.stmt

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
  W : List (Entry Sig A J)
  R : List (Entry Sig A J)
  S : List (Entry Sig A J)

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
section variable {B : Type} [Behavior Sig B] [Models B A]

local notation:25 ps:26 " ⊢ " q:26 => Entails (Structure Sig B) ps q

def Problem.Adequate (P : Problem Sig A J): Prop :=
  ∀ r ∈ P.R, P.W ++ P.S ⊢ r

/-- W and S can be true together. -/
def Problem.Consistent (P : Problem Sig A J) : Prop :=
  ∃ m : Structure Sig B, List.Forall (Models.satisfies m) (P.W ++ P.S)

/-- W alone does not give R: the machine has something to do. -/
def Problem.NonVacuous (P : Problem Sig A J) : Prop :=
  ∃ m : Structure Sig B, List.Forall (Models.satisfies m) P.W ∧ ¬ List.Forall (Models.satisfies m) P.R

def Problem.Subproblem (P P' : Problem Sig A J) :=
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
def Problem.cut (H L : Problem Sig A J) (inward : Problem.Subproblem Sig A J H L) : Problem Sig A J where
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

inductive Development : Problem Sig A J -> Type where
  | claim
    (P : Problem Sig A J)
    (nonvacuous : P.NonVacuous)
    (consistent : P.Consistent)
    (adequate : Problem.Adequate Sig A J P) : Development P
  | expand
    (P₁ P₂ : Problem Sig A J)
    -- P₁.W, Δ ⊢ P₁.R
    -- P₂.W, P₂.S ⊢ Δ
    (Cut : P₁.S.map (·.stmt) = P₂.R.map (·.stmt))
    (subproblem : Problem.Subproblem Sig A J P₁ P₂)
    (D₁ : Development P₁)
    (D₂ : Development P₂): Development (Problem.cut Sig A J P₁ P₂ subproblem)
