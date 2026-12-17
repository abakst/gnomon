import DarkCorners.Core
import DarkCorners.Problems.Basic

/-!
# Developments

A development is a tree. A leaf is a problem with a solution and evidence. An
inner node is a cut of two developments.
-/

open DarkCorners

section
variable {Sig : Signature} {A : Type} [Scope Sig A] {K : Type} [DecidableEq K]
variable {stmts : Table K (Stmt Sig A)}
variable {B : Type} [Behavior Sig B] [Models B A]

variable (B) in
/-- A development, over behaviors of the type `B`. It has two problems:

- `top`: the problem at which the development starts;
- `result`: the problem that the development proves.

`result` refines `top` (`Development.refines`): the same requirements, with
the specification of the lowest level and the domain knowledge of all
levels. -/
inductive Development {stmts : Table K (Stmt Sig A)}
    (Jₚ : Justification (AdequacyClaim stmts))
    (Jᵣ : Justification (RealizabilityClaim stmts)) :
    (top result : Problem stmts) -> Solution K -> Type where
  /-- A problem with evidence. -/
  | claim
    (P : Problem stmts)
    (S : Solution K)
    (scope : S.ScopeOK P)
    (nonvacuous : P.NonVacuous (B := B))
    (realizable : Jᵣ ⟨P, S⟩)
    (adequate : Jₚ ⟨P, S⟩) : Development Jₚ Jᵣ P P S
  /-- A cut. The development starts where its higher part starts. The start
  of the lower part, `top₂`, is an intermediate problem. -/
  | expand
    {top top₂ : Problem stmts}
    (name : String)
    (P₁ P₂ : Problem stmts)
    {S₁ S₂ : Solution K}
    -- P₁.W, S₁ ⊢ P₁.R
    -- P₂.W, S₂ ⊢ S₁
    (Cut : S₁.S = P₂.R)
    (subproblem : P₁.Subproblem P₂)
    (D₁ : Development Jₚ Jᵣ top P₁ S₁)
    (D₂ : Development Jₚ Jᵣ top₂ P₂ S₂) :
    Development Jₚ Jᵣ top (Problem.cut name P₁ P₂ subproblem) S₂

section
variable {Jₚ : Justification (AdequacyClaim stmts)} {Jᵣ : Justification (RealizabilityClaim stmts)}

/-- The problems at the leaves of a development: those that have a claim. -/
def Development.leaves {top P : Problem stmts} {S : Solution K} (d : Development B Jₚ  Jᵣ top P S) : List (Problem stmts) :=
  match d with
  | Development.claim P _ _ _ _ _ => [P]
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.leaves ++ d₂.leaves

/-- The leaves of a development, each with its solution. -/
def Development.leafClaims {top P : Problem stmts} {S : Solution K}
    (d : Development B Jₚ Jᵣ top P S) : List (RealizabilityClaim stmts) :=
  match d with
  | Development.claim P S _ _ _ _ => [⟨P, S⟩]
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.leafClaims ++ d₂.leafClaims

/-- The items of the type `T` that the evidence for adequacy trusts. With
proofs in Lean only, the set is empty. -/
def Development.trusted (T : Type) [DecidableEq T] [Models (Structure Sig B) T]
    [Justifies (B := Structure Sig B) T Jₚ] {top P : Problem stmts} {S : Solution K}
    (d : Development B Jₚ Jᵣ top P S) : Finset T :=
  match d with
  | Development.claim _ _ _ _ _ adequate =>
    Justifies.trusted (B := Structure Sig B) (T := T) adequate
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trusted T ∪ d₂.trusted T

/-- The realizability claims that the evidence for realizability trusts. With
proofs in Lean only, the set is empty. -/
def Development.trustedRealizable {top P : Problem stmts} {S : Solution K}
    [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]
    (d : Development B Jₚ Jᵣ top P S) : Finset (RealizabilityClaim stmts) :=
  match d with
  | Development.claim _ _ _ _ realizable _ =>
    Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim stmts) realizable
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trustedRealizable ∪ d₂.trustedRealizable

end

end
