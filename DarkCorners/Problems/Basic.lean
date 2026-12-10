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
  /-- The name of the problem, for reports. -/
  name : String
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

/-! From here on, the signature and the formalism are implicit: a problem, a
statement or a development gives them. -/
variable {Sig} {A}

def Structure.satisfies_problem [Behavior Sig B] [Models B A] (m : Structure Sig B) (P : Problem Sig A): Prop :=
  List.Forall (Models.satisfies m) (P.W ++ P.S) -> List.Forall (Models.satisfies m) P.R

instance [Behavior Sig B] [Models B A] : Models (Structure Sig B) (Problem Sig A) where
  satisfies := Structure.satisfies_problem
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

def Problem.envControlled (P : Problem Sig A) : PhenSet Sig :=
  Finset.univ.filter (fun p => P.phenomenonClass p ∈ envControls)

/-- The phenomena that the environment controls and the machine sees. -/
def Problem.envVisible (P : Problem Sig A) : PhenSet Sig :=
  Finset.univ.filter (fun p => P.phenomenonClass p = .ev)

/-- All phenomena but those that the environment controls and hides. -/
def Problem.notEnvHidden (P : Problem Sig A) : PhenSet Sig :=
  Finset.univ.filter (fun p => P.phenomenonClass p ≠ .eh)

/-- The machine can satisfy `S`: for the visible behavior of the environment
in `b`, some behavior of the machine satisfies `S`. -/
def Problem.SpecFeasibleAt (P : Problem Sig A) (i : Interpretation Sig B) (b : B) : Prop :=
  ∃ b', Behavior.agree P.envVisible b b'
      ∧ List.Forall (Models.satisfies (⟨ i, b' ⟩ : Structure Sig B)) P.S

/-- The machine cannot make `W` false: for each behavior of the machine that
satisfies `S` with the visible behavior of the environment in `b`, the hidden
part of the environment can satisfy `W`. -/
def Problem.EnvFeasibleAt (P : Problem Sig A) (i : Interpretation Sig B) (b : B) : Prop :=
  ∀ b', Behavior.agree P.envVisible b b' ->
    List.Forall (Models.satisfies (⟨ i, b' ⟩ : Structure Sig B)) P.S ->
      ∃ b'', Behavior.agree P.notEnvHidden b' b''
           ∧ List.Forall (Models.satisfies (⟨ i, b'' ⟩ : Structure Sig B)) P.W

/-- Relative consistency of the reference model (Gunter, Gunter, Jackson,
Zave), at one interpretation of the informal statements:

    ∀ e_v. (∃ e_h s. W) ⇒ (∃ s. S) ∧ (∀ s. S ⇒ ∃ e_h. W)

The visible behavior of the environment stays. The hidden part of the
environment is selected again, because it can react to the machine. -/
def Problem.RealizableAt (P : Problem Sig A) (i : Interpretation Sig B) : Prop :=
  ∀ b : B,
    List.Forall (Models.satisfies (⟨ i, b ⟩ : Structure Sig B)) P.W ->
      P.SpecFeasibleAt i b ∧ P.EnvFeasibleAt i b

variable (Sig) (A) in
/-- The claim that a problem is realizable. It is true or false at an
interpretation of the informal statements. -/
structure RealizabilityClaim where
  problem : Problem Sig A

instance : Models (Interpretation Sig B) (RealizabilityClaim Sig A) where
  satisfies := fun i c => c.problem.RealizableAt i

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
def Problem.cut (name : String) (H L : Problem Sig A) (inward : H.Subproblem L) :
    Problem Sig A where
  name := name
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

variable (B) in
/-- A development of a problem, over behaviors of the type `B`. -/
inductive Development (Jₚ : Justification (Problem Sig A)) (Jᵣ : Justification (RealizabilityClaim Sig A)) : Problem Sig A -> Type where
  | claim
    (P : Problem Sig A)
    (nonvacuous : P.NonVacuous (B := B))
    (consistent : P.Consistent (B := B))
    (realizable : Jᵣ ⟨P⟩)
    (adequate : Jₚ P) : Development Jₚ Jᵣ P
  | expand
    (name : String)
    (P₁ P₂ : Problem Sig A)
    -- P₁.W, Δ ⊢ P₁.R
    -- P₂.W, P₂.S ⊢ Δ
    (Cut : P₁.S = P₂.R)
    (subproblem : P₁.Subproblem P₂)
    (D₁ : Development Jₚ Jᵣ P₁)
    (D₂ : Development Jₚ Jᵣ P₂): Development Jₚ Jᵣ (Problem.cut name P₁ P₂ subproblem)

section
variable {Jₚ : Justification (Problem Sig A)} {Jᵣ : Justification (RealizabilityClaim Sig A)}

/-- The problems at the leaves of a development: those that have a claim. -/
def Development.leaves {P : Problem Sig A} (d : Development B Jₚ Jᵣ P) : List (Problem Sig A) :=
  match d with
  | Development.claim P _ _ _ _ => [P]
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.leaves ++ d₂.leaves

/-- The statements that the evidence for adequacy trusts. With proofs in Lean
only, the list is empty. -/
def Development.trusted {P : Problem Sig A} [Justifies (B := Structure Sig B) (Stmt Sig A) Jₚ]
    (d : Development B Jₚ Jᵣ P) : List (Stmt Sig A) :=
  match d with
  | Development.claim _ _ _ _ adequate =>
    Justifies.trusted (B := Structure Sig B) (T := Stmt Sig A) adequate
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trusted ++ d₂.trusted

/-- The realizability claims that the evidence for realizability trusts. With
proofs in Lean only, the list is empty. -/
def Development.trustedRealizable {P : Problem Sig A}
    [Justifies (B := Interpretation Sig B) (RealizabilityClaim Sig A) Jᵣ]
    (d : Development B Jₚ Jᵣ P) : List (RealizabilityClaim Sig A) :=
  match d with
  | Development.claim _ _ _ realizable _ =>
    Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim Sig A) realizable
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trustedRealizable ++ d₂.trustedRealizable

end
