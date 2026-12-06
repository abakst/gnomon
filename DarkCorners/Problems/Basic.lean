import Mathlib.Data.Fintype.Basic
import DarkCorners.Core

section variable (Sig : Signature) (A : Type)
section variable [Scope Sig A]

/-- A statement with its name and its text in natural language. A statement
is the same in each problem that contains it. -/
structure Stmt where
  name : String
  text : String
  statement : Statement Sig A

/-- An entry of W, S or R: a statement, and the reason that it is in this
problem. -/
structure Entry where
  stmt : Stmt Sig A
  justification : String

instance : Scope Sig (Stmt Sig A) where
  scope := fun s => Scope.scope s.statement

instance : Scope Sig (Entry Sig A) where
  scope := fun e => Scope.scope e.stmt

instance {B : Type} [Models B (Statement Sig A)] : Models B (Stmt Sig A) where
  satisfies := fun b s => Models.satisfies b s.statement

instance {B : Type} [Models B (Statement Sig A)] : Models B (Entry Sig A) where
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
  W : List (Entry Sig A)
  R : List (Entry Sig A)
  S : List (Entry Sig A)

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
end
section variable {B : Type} [Behavior Sig B] [Scope Sig A] [Models B A]

local notation:25 ps:26 " ⊢ " q:26 => Entails (Structure Sig B) ps q

def Problem.Adequate (P : Problem Sig A) :=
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

    H.W, H.S ⊢ H.R        L.W, L.S ⊢ L.R        (H.S and L.R: the same statements)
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

inductive Development : Problem Sig A -> Type where
  | claim
    (P : Problem Sig A)
    (nonvacuous : P.NonVacuous)
    (consistent : P.Consistent)
    (adequate : Problem.Adequate Sig A P) : Development P
  | expand
    (HigherP LowerP : Problem Sig A)
    (Cut : HigherP.S.map (·.stmt) = LowerP.R.map (·.stmt))
    (subproblem : Problem.Subproblem Sig A HigherP LowerP)
    (D₁ : Development HigherP)
    (D₂ : Development LowerP): Development (Problem.cut Sig A HigherP LowerP subproblem)
