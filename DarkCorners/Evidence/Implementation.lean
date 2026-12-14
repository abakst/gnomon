import DarkCorners.Evidence.Certificate
import DarkCorners.Problems.Soundness

/-!
# Implementations

The reference model of Gunter, Gunter, Jackson and Zave has two obligations:

    W, S ⊢ R        the specification is sufficient
    M, P ⊢ S        the program `P` on the platform `M` implements it

A `Development` is about the first one. An `Implementation` is the second
one. It is not a level of a development:

- The program is an object, not a statement. It is not in `S`.
- The platform `M` is what the tool assumed about what the program runs on.
  It is not domain knowledge about the environment of the system, so it is
  not in `W`.
- The evidence is the result of a tool.

An `ImplementedDevelopment` connects the two: a development from `top` to
`result`, and an implementation of `result.S`. Its theorem `sound` does not
have `S` as a hypothesis.

This module is a prototype. It does not have the conditions on the program
that are the counterpart of realizability (the program returns; the program
cannot make a platform statement false), and the reports do not know it.
-/

open DarkCorners

section
variable {Sig : Signature} {A B C K : Type} [DecidableEq K] [Scope Sig A] [Behavior Sig B]
variable [Models B A] [Certificate K C]

/-- `M, P ⊢ S`: a program, a platform, and a certificate of a tool. The tool
assumed statements of the platform only, and it proved each statement of the
specification `S`. Lean can decide the two conditions. -/
structure Implementation (stmts : Table K (Stmt Sig A)) (C : Type) [Certificate K C]
    (S : Finset K) where
  /-- The program `P`: where a person finds it. -/
  program : String
  /-- The platform `M`: what the program runs on, as the tool assumed it. -/
  platform : Finset K
  certificate : C
  complete : Certificate.complete certificate = true
  assumed : Certificate.assumed certificate ⊆ platform
  proved : S ⊆ Certificate.proved certificate

variable {stmts : Table K (Stmt Sig A)} {S : Finset K}

/-- The item that an implementation trusts: the result of the tool. -/
def Implementation.result (I : Implementation stmts C S) : ToolResult stmts C :=
  ⟨I.certificate⟩

omit [DecidableEq K] in
/-- In each behavior in which the result of the tool and the platform
statements are true, the specification is true. -/
theorem Implementation.gives (I : Implementation stmts C S) (m : Structure Sig B)
    (tool : Models.satisfies m I.result) (hM : Holds m stmts I.platform) :
    Holds m stmts S := by
  have result : I.result.holdsIn m := tool
  exact (result I.complete (hM.mono I.assumed)).mono I.proved

end

section
variable {Sig : Signature} {A K : Type} [DecidableEq K] [Scope Sig A]
variable {stmts : Table K (Stmt Sig A)}

/-- A development from `top` to `result`, and an implementation of the
specification of `result`. -/
structure ImplementedDevelopment (B : Type) [Behavior Sig B] [Models B A]
    (T : Type) [DecidableEq T] [Models (Structure Sig B) T]
    (Jₚ : Justification (Problem stmts)) [Justifies (B := Structure Sig B) T Jₚ]
    (Jᵣ : Justification (RealizabilityClaim stmts))
    (C : Type) [Certificate K C]
    (top result : Problem stmts) where
  /-- `W, S ⊢ R`, from `top` down to `result`. -/
  development : Development B Jₚ Jᵣ top result
  /-- `M, P ⊢ S`, for the specification of `result`. -/
  implementation : Implementation stmts C result.S
  /-- The end-to-end claim is not empty: a behavior satisfies what the
  development trusts, the result of the tool, the domain knowledge and the
  platform. -/
  consistent : ∃ m : Structure Sig B,
    (∀ t ∈ development.trusted T, Models.satisfies m t) ∧
      Models.satisfies m implementation.result ∧
        Holds m stmts (result.W ∪ implementation.platform)

variable {B : Type} [Behavior Sig B] [Models B A]
variable {T : Type} [DecidableEq T] [Models (Structure Sig B) T]
variable {Jₚ : Justification (Problem stmts)} [Justifies (B := Structure Sig B) T Jₚ]
variable {Jᵣ : Justification (RealizabilityClaim stmts)}
variable {C : Type} [Certificate K C]
variable {top result : Problem stmts}

/-- **The end-to-end claim.** In each behavior that satisfies what the
development trusts, the result of the tool and the platform: the domain
knowledge gives the requirements. The specification is not a hypothesis. -/
theorem ImplementedDevelopment.sound (X : ImplementedDevelopment B T Jₚ Jᵣ C top result)
    (m : Structure Sig B)
    (trust : ∀ t ∈ X.development.trusted T, Models.satisfies m t)
    (tool : Models.satisfies m X.implementation.result)
    (hM : Holds m stmts X.implementation.platform)
    (hW : Holds m stmts result.W) :
    Holds m stmts result.R :=
  X.development.sound T m trust
    ((holds_union _ _ _ _).mpr ⟨hW, X.implementation.gives m tool hM⟩)

/-- The requirements are those of `top`. -/
theorem ImplementedDevelopment.requirements
    (X : ImplementedDevelopment B T Jₚ Jᵣ C top result) : result.R = top.R :=
  X.development.refines.requirements

end
