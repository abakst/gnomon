import DarkCorners.Evidence.Implementation

/-!
# Completed developments

A `CompletedDevelopment` is the one object that has all that a person needs
for a review of a development, and all that the person gets for it:

- `development`: `W, S ⊢ R`, the tree of claims from `top` to `result`;
- `implementations`: `M, P ⊢ S`, for parts of the specification of `result`;
- `consistent`: a behavior that shows that the end-to-end claim is not empty.

It has no copy of a set that its parts give. These are definitions:

| A person must accept | Definition |
|---|---|
| the domain knowledge | `result.W` |
| the platform statements | `platform` |
| the part of `S` that no implementation gives | `unimplemented` |
| the items that the evidence for adequacy trusts | `development.trusted T` |
| the realizability claims that the evidence trusts | `development.trustedRealizable` |
| the result of the tool of each implementation | `toolResults` |

The theorems are the results:

| Theorem | What it says |
|---|---|
| `refines` | the result has the requirements of the start, its domain knowledge and more, and a boundary that is the same or inside |
| `sound` | in each behavior that satisfies the trusted items, the tool results and the platform: `W` and the part of `S` that is not implemented give `R` |
| `levels_realizable` | at each interpretation that satisfies the trusted realizability claims, each level is realizable |
| `spec_feasible` | at such an interpretation, the machine of the result can satisfy its specification |

Two cases are at the ends. With no implementation, all of `S` stays a
hypothesis, and `sound` is the claim of the development. With
implementations for all of `S`, no statement of `S` is a hypothesis.

A theorem that is not a result of the development, such as a counterexample
for a different design, is not in the structure.
-/

open DarkCorners

section
variable {Sig : Signature} {A : Type} {K : Type} [DecidableEq K]
variable [Scope Sig A]
variable {stmts : Table K (Stmt Sig A)}

/-- A development from `top` to `result`, and the implementations of the
specification of `result`. -/
structure CompletedDevelopment (B : Type) [Behavior Sig B] [Models B A]
    (T : Type) [DecidableEq T] [Models (Structure Sig B) T]
    (Jₚ : Justification (AdequacyClaim stmts)) [Justifies (B := Structure Sig B) T Jₚ]
    (Jᵣ : Justification (RealizabilityClaim stmts))
    [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]
    (C : Type) [Certificate K C]
    (top result : Problem stmts) (solution : Solution K) where
  /-- `W, S ⊢ R`, from `top` down to `result`. -/
  development : Development B Jₚ Jᵣ top result solution
  /-- `M, P ⊢ S`, each for a part of the specification of `result`. -/
  implementations : List (Implementation stmts C)
  /-- The end-to-end claim is not empty: a behavior satisfies what the
  development trusts, the result of each tool, the domain knowledge, the
  platform, and the part of the specification that is not implemented. -/
  consistent : ∃ m : Structure Sig B,
    (∀ t ∈ development.trusted T, Models.satisfies m t) ∧
      (∀ I ∈ implementations, Models.satisfies m I.result) ∧
        Holds m stmts (result.W ∪ (Implementation.platforms implementations ∪
          (solution.S \ Implementation.specifications implementations)))

namespace CompletedDevelopment

variable {B : Type} [Behavior Sig B] [Models B A]
variable {T : Type} [DecidableEq T] [Models (Structure Sig B) T]
variable {Jₚ : Justification (AdequacyClaim stmts)} [Justifies (B := Structure Sig B) T Jₚ]
variable {Jᵣ : Justification (RealizabilityClaim stmts)}
variable [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]
variable {C : Type} [Certificate K C]
variable {top result : Problem stmts} {solution : Solution K}

/-- The platform statements: what the tools assumed about what the programs
run on. -/
def platform (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution) : Finset K :=
  Implementation.platforms X.implementations

/-- The statements of the specification that an implementation gives. -/
def implemented (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution) : Finset K :=
  Implementation.specifications X.implementations

/-- The statements of the specification that no implementation gives. They
stay a hypothesis of the end-to-end claim. -/
def unimplemented (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution) : Finset K :=
  solution.S \ X.implemented

/-- The results of the tools that the implementations trust. -/
def toolResults (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution) :
    List (ToolResult stmts C) :=
  X.implementations.map Implementation.result

/-- The result refines the start: the same requirements, the domain knowledge
of the start and more, and a boundary that is the same or inside. -/
theorem refines (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution) : result.Refines top :=
  X.development.refines

/-- **The end-to-end claim.** In each behavior that satisfies what the
development trusts, the result of each tool and the platform: the domain
knowledge and the part of the specification that is not implemented give the
requirements. -/
theorem sound (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution) (m : Structure Sig B)
    (trust : ∀ t ∈ X.development.trusted T, Models.satisfies m t)
    (tools : ∀ I ∈ X.implementations, Models.satisfies m I.result)
    (hM : Holds m stmts X.platform)
    (hW : Holds m stmts (result.W ∪ X.unimplemented)) :
    Holds m stmts result.R := by
  rw [holds_union] at hW
  have given : Holds m stmts X.implemented := Implementation.give X.implementations m tools hM
  have hS : Holds m stmts solution.S := fun k hk => by
    by_cases h : k ∈ X.implemented
    · exact given k h
    · exact hW.2 k (Finset.mem_sdiff.mpr ⟨hk, h⟩)
  exact X.development.sound T m trust ((holds_union _ _ _ _).mpr ⟨hW.1, hS⟩)

/-- At each interpretation that satisfies the trusted realizability claims,
each level of the development is realizable. -/
theorem levels_realizable (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution)
    (i : Interpretation Sig B)
    (trust : ∀ c ∈ X.development.trustedRealizable, Models.satisfies i c) :
    ∀ c ∈ X.development.leafClaims, c.solution.RealizableAt c.problem i :=
  X.development.leaves_realizable i trust

/-- At each interpretation that satisfies the trusted realizability claims:
for each behavior that satisfies `W` of the result, the machine can satisfy
its specification with the same visible behavior of the environment. -/
theorem spec_feasible (X : CompletedDevelopment B T Jₚ Jᵣ C top result solution)
    (i : Interpretation Sig B)
    (trust : ∀ c ∈ X.development.trustedRealizable, Models.satisfies i c)
    (b : B) (hW : Holds (⟨i, b⟩ : Structure Sig B) stmts result.W) :
    solution.SpecFeasibleAt result i b :=
  X.development.spec_feasible i trust b hW

end CompletedDevelopment

end
