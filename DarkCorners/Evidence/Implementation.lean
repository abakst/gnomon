import DarkCorners.Evidence.Certificate
import DarkCorners.Problems.Soundness

/-!
# Implementations

The reference model of Gunter, Gunter, Jackson and Zave has two obligations:

    W, S ⊢ R        the specification is sufficient
    M, P ⊢ S        the program `P` on the platform `M` implements it

A `Development` is about the first one. An `Implementation` is the second
one, for a part of a specification. It is not a level of a development:

- The program is an object, not a statement. It is not in `S`.
- The platform `M` is what the tool assumed about what the program runs on.
  It is not domain knowledge about the environment of the system, so it is
  not in `W`.
- The evidence is the result of a tool.

`DarkCorners.Evidence.Completed` connects a development and the
implementations of its specification.

An implementation does not have the conditions on the program that are the
counterpart of realizability: the program returns, and the program cannot
make a platform statement false.
-/

open DarkCorners

section
variable {ctx : ContextDiagram} {A B K : Type} {C : Type → Type} [DecidableEq K] [Scope ctx.signature A] [Behavior ctx.signature B]
variable [Models B A] [Certificate C]

/-- `M, P ⊢ S`: a program, a platform, and a certificate of a tool. The tool
assumed statements of the platform only, and it proved each statement of
`specification`. Lean can decide the two conditions. -/
structure Implementation (stmts : Table K (Stmt ctx.signature A)) (C : Type → Type) [Certificate C] where
  /-- The program `P`: where a person finds it. -/
  program : String
  /-- The statements of a specification that the program implements. -/
  specification : Finset K
  /-- The platform `M`: what the program runs on, as the tool assumed it. -/
  platform : Finset K
  certificate : C K
  complete : Certificate.complete certificate = true
  assumed : Certificate.assumed certificate ⊆ platform
  proved : specification ⊆ Certificate.proved certificate

variable {stmts : Table K (Stmt ctx.signature A)}

/-- The item that an implementation trusts: the result of the tool. -/
def Implementation.result (I : Implementation stmts C) : ToolResult stmts C :=
  ⟨I.certificate⟩

/-- In each behavior in which the result of the tool and the platform
statements are true, the statements that the program implements are true. -/
theorem Implementation.gives (I : Implementation stmts C) (m : Structure ctx.signature B)
    (tool : Models.satisfies m I.result) (hM : Holds m stmts I.platform) :
    Holds m stmts I.specification := by
  have result : I.result.holdsIn m := tool
  exact (result I.complete (hM.mono I.assumed)).mono I.proved

/-! ## Several implementations

A specification can have more than one program: each implementation is for a
part of it. -/

/-- The statements that the implementations of a list implement. -/
def Implementation.specifications (Is : List (Implementation stmts C)) : Finset K :=
  Is.foldr (fun I s => I.specification ∪ s) ∅

/-- The platform statements of the implementations of a list. -/
def Implementation.platforms (Is : List (Implementation stmts C)) : Finset K :=
  Is.foldr (fun I s => I.platform ∪ s) ∅

/-- In each behavior in which the result of each tool and the platform
statements are true, the statements that the implementations implement are
true. -/
theorem Implementation.give (Is : List (Implementation stmts C)) (m : Structure ctx.signature B)
    (tools : ∀ I ∈ Is, Models.satisfies m I.result)
    (hM : Holds m stmts (Implementation.platforms Is)) :
    Holds m stmts (Implementation.specifications Is) := by
  induction Is with
  | nil => exact (holds_empty m stmts).mpr trivial
  | cons I Is ih =>
    have hM' : Holds m stmts (I.platform ∪ Implementation.platforms Is) := hM
    rw [holds_union] at hM'
    change Holds m stmts (I.specification ∪ Implementation.specifications Is)
    rw [holds_union]
    exact ⟨I.gives m (tools I (List.mem_cons_self ..)) hM'.1,
      ih (fun J hJ => tools J (List.mem_cons_of_mem _ hJ)) hM'.2⟩

end
