import DarkCorners.Evidence.Implementation

/-!
# Completed developments

A `CompletedDevelopment` has all that a person needs for a review:

- `development`: the tree of problems and rules for `result`;
- `solutions`: a solution for each open problem of the tree;
- `evidence`: evidence for each obligation;
- `implementations`: `M, P ⊢ S`, for parts of the specifications of the open
  problems;
- `platformScope`: the platform statements `M` and the statements that the
  rules introduce do not read what the environment hides;
- `consistent`: a behavior that shows that the end-to-end claim is not empty.

A person must accept these sets. They are definitions:

| A person must accept | Definition |
|---|---|
| the domain knowledge | `result.W` |
| what the rules say about parts of the machine | `introduced` |
| the platform statements | `platform` |
| the part of the specifications that no implementation gives | `unimplemented` |
| the items that the evidence trusts | `trusted` |
| the result of the tool of each implementation | `toolResults` |

The theorems are the results:

| Theorem | What it says |
|---|---|
| `solves` | at each interpretation at which the trusted items are true, the solution solves the result |
| `sound` | in each behavior at such an interpretation that satisfies the tool results and the platform: `W`, the introduced statements and the part of the specifications that is not implemented give `R` |

The trusted items are true or false at an interpretation. `consistent` is
about one behavior, so it does not speak about them.
-/

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] {Γ : Context F}

/-- A development of `result` with its solutions, its evidence, and the
implementations of its specification. `T` is the type of the items that the
evidence trusts. -/
structure CompletedDevelopment (B : Signature → Type) [∀ S, Behavior S (B S)] [∀ S, Models (B S) (F S)]
    (T : Type) [DecidableEq T] [Models (Interpretation Γ.signature (B Γ.signature)) T]
    (J : Justification (Claim Γ)) [Justifies (B := Interpretation Γ.signature (B Γ.signature)) T J]
    (C : Type → Type) [Certificate C]
    (result : Problem Γ) where
  /-- The tree of problems and rules. -/
  development : Development B result
  /-- A solution for each open problem. -/
  solutions : development.Solutions
  /-- Each solution is in the scope of its problem. -/
  scope : development.ScopeOK solutions := by decide
  /-- Evidence for each obligation. -/
  evidence : development.Evidence J solutions
  /-- `M, P ⊢ S`, each for a part of the specifications of the open
  problems. -/
  implementations : List (Implementation Γ C)
  /-- Each platform statement, and each statement that a rule introduces, is
  about the machine side: it reads no phenomenon that the environment
  controls and hides. It can read a phenomenon that the machine hides. Lean
  can decide it. -/
  platformScope : ∀ k ∈ Implementation.platforms implementations ∪ development.introduced,
      ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
        result.phenomenonClass p ∈ machineReads := by decide
  /-- The end-to-end claim is not empty: a behavior satisfies the result of
  each tool, the domain knowledge, the introduced statements, the platform,
  and the part of the specifications that is not implemented. -/
  consistent : ∃ m : Structure Γ.signature (B Γ.signature),
    (∀ I ∈ implementations, Models.satisfies m I.result) ∧
      Holds m Γ.stmts ((result.W ∪ development.introduced) ∪
        (Implementation.platforms implementations ∪
          (development.specification solutions \
            Implementation.specifications implementations)))

namespace CompletedDevelopment

variable {B : Signature → Type} [∀ S, Behavior S (B S)] [∀ S, Models (B S) (F S)]
variable {T : Type} [DecidableEq T] [Models (Interpretation Γ.signature (B Γ.signature)) T]
variable {J : Justification (Claim Γ)} [Justifies (B := Interpretation Γ.signature (B Γ.signature)) T J]
variable {C : Type → Type} [Certificate C]
variable {result : Problem Γ}

/-- The solution of `result`. -/
def solution (X : CompletedDevelopment B T J C result) : Solution Γ.K :=
  X.development.solution X.solutions

/-- The items that the evidence trusts. -/
def trusted (X : CompletedDevelopment B T J C result) : Finset T :=
  X.development.trusted T X.solutions X.evidence

/-- The platform statements: what the tools assumed about what the programs
run on. -/
def platform (X : CompletedDevelopment B T J C result) : Finset Γ.K :=
  Implementation.platforms X.implementations

/-- The statements of the specification that an implementation gives. -/
def implemented (X : CompletedDevelopment B T J C result) : Finset Γ.K :=
  Implementation.specifications X.implementations

/-- The specifications of the open problems. The programs implement these.
With no rule that changes the machine, they are the solution of `result`. -/
def specification (X : CompletedDevelopment B T J C result) : Finset Γ.K :=
  X.development.specification X.solutions

/-- The statements that the rules introduce: what is known about the parts of
the machine that a rule moved to the environment. -/
def introduced (X : CompletedDevelopment B T J C result) : Finset Γ.K :=
  X.development.introduced

/-- The statements of the specifications that no implementation gives. They
stay a hypothesis of the end-to-end claim. -/
def unimplemented (X : CompletedDevelopment B T J C result) : Finset Γ.K :=
  X.specification \ X.implemented

/-- The results of the tools that the implementations trust. -/
def toolResults (X : CompletedDevelopment B T J C result) : List (ToolResult Γ C) :=
  X.implementations.map Implementation.result

/-- At each interpretation at which the trusted items are true, the solution
solves the result. -/
theorem solves (X : CompletedDevelopment B T J C result) (i : Interpretation Γ.signature (B Γ.signature))
    (trust : ∀ t ∈ X.trusted, Models.satisfies i t) :
    X.solution.SolvesAt result i :=
  X.development.solves X.solutions X.scope i
    (X.development.holds_of_evidence T X.solutions X.evidence i trust)

/-- **The end-to-end claim.** At an interpretation at which the trusted items
are true, in each behavior that satisfies the result of each tool and the
platform: the domain knowledge, the introduced statements and the part of the
specifications that is not implemented give the requirements. -/
theorem sound (X : CompletedDevelopment B T J C result) (m : Structure Γ.signature (B Γ.signature))
    (trust : ∀ t ∈ X.trusted, Models.satisfies m.interpretation t)
    (tools : ∀ I ∈ X.implementations, Models.satisfies m I.result)
    (hM : Holds m Γ.stmts X.platform)
    (hW : Holds m Γ.stmts ((result.W ∪ X.introduced) ∪ X.unimplemented)) :
    Holds m Γ.stmts result.R := by
  rw [holds_union] at hW
  have given : Holds m Γ.stmts X.implemented := Implementation.give X.implementations m tools hM
  have below : Holds m Γ.stmts X.specification := fun k hk => by
    by_cases h : k ∈ X.implemented
    · exact given k h
    · exact hW.2 k (Finset.mem_sdiff.mpr ⟨hk, h⟩)
  have hS : Holds m Γ.stmts X.solution.S :=
    X.development.refines X.solutions X.scope m.interpretation
      (X.development.holds_of_evidence T X.solutions X.evidence m.interpretation trust)
      m.behavior hW.1 below
  exact fun r hr => (X.solves m.interpretation trust).2.1 r hr m.behavior
    ((holds_union _ _ _ _).mpr ⟨hW.1.mono Finset.subset_union_left, hS⟩)

end CompletedDevelopment

end
