module

public import DarkCorners.Evidence.Certificate
public import DarkCorners.Problems.Soundness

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
counterpart of relative consistency: the program returns, and the program cannot
make a platform statement false.
-/

@[expose] public section

open DarkCorners

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)]
variable [∀ S, Models (B S) (F S)] {Γ : Context F} {C : Type → Type} [Certificate C]

/-- **The specification as the tool read it.** A tool does not read the
statements of `specification`: it reads a text in its own language, for
example a header with contracts. A report shows this text with the program.

- `file`: where a person finds the text.
- `text`: the text.
- `origin`: how the text was made: a printer made it from a value of Lean, or
  a person wrote it.
- `proved`: what Lean proved about the text. A function that makes a
  `ToolReading` from a value of Lean gives these lines, and it takes the
  proofs as arguments. For a text that a person wrote, the list is empty.
- `fileCheck`: what checks that the file has the text, if `text` is not read
  from the file.

That the text says the statements of `specification` is not in this record.
It is a platform statement of the implementation, or the reading of a
certificate. -/
structure ToolReading where
  file : String
  text : String
  origin : String
  proved : List String := []
  fileCheck : String := ""

/-- `M, P ⊢ S`: a program, a platform, and a certificate of a tool. The tool
assumed statements of the platform only, and it proved each statement of
`specification`. Lean can decide the two conditions. -/
structure Implementation (Γ : Context F) (C : Type → Type) [Certificate C] where
  /-- The program `P`: where a person finds it. -/
  program : String
  /-- The statements of a specification that the program implements. -/
  specification : List Γ.K
  /-- The platform `M`: what the program runs on, as the tool assumed it. -/
  platform : List Γ.K
  certificate : C Γ.K
  /-- The specification as the tool read it, if the implementation has such
  a text. -/
  reading : Option ToolReading := none
  complete : Certificate.complete certificate = true
  assumed : Certificate.assumed certificate ⊆ platform
  proved : specification ⊆ Certificate.proved certificate

/-- The item that an implementation trusts: the result of the tool. -/
def Implementation.result (I : Implementation Γ C) : ToolResult Γ C :=
  ⟨I.certificate⟩

/-- In each behavior in which the result of the tool and the platform
statements are true, the statements that the program implements are true. -/
theorem Implementation.gives (I : Implementation Γ C) (m : Structure Γ.signature (B Γ.signature))
    (tool : Models.satisfies m I.result) (hM : Holds m Γ.stmts I.platform) :
    Holds m Γ.stmts I.specification := by
  have result : I.result.holdsIn m := tool
  exact (result I.complete (hM.mono I.assumed)).mono I.proved

/-- The tool proved only statements that it assumed: the result is true in
each behavior, and nothing is trusted. This is the case for an
implementation with no tool, in which the platform gives each statement. -/
def Implementation.NoTool (I : Implementation Γ C) : Prop :=
  Certificate.proved I.certificate ⊆ Certificate.assumed I.certificate

instance (I : Implementation Γ C) : Decidable I.NoTool := by
  unfold Implementation.NoTool
  infer_instance

theorem Implementation.NoTool.result {I : Implementation Γ C} (h : I.NoTool)
    (m : Structure Γ.signature (B Γ.signature)) : Models.satisfies m I.result :=
  fun _ assumed => assumed.mono h

/-! ## Several implementations

A specification can have more than one program: each implementation is for a
part of it. -/

/-- The statements that the implementations of a list implement. -/
def Implementation.specifications (Is : List (Implementation Γ C)) : List Γ.K :=
  Is.foldr (fun I s => I.specification ∪ s) ∅

/-- The platform statements of the implementations of a list. -/
def Implementation.platforms (Is : List (Implementation Γ C)) : List Γ.K :=
  Is.foldr (fun I s => I.platform ∪ s) ∅

/-- In each behavior in which the result of each tool and the platform
statements are true, the statements that the implementations implement are
true. -/
theorem Implementation.give (Is : List (Implementation Γ C)) (m : Structure Γ.signature (B Γ.signature))
    (tools : ∀ I ∈ Is, Models.satisfies m I.result)
    (hM : Holds m Γ.stmts (Implementation.platforms Is)) :
    Holds m Γ.stmts (Implementation.specifications Is) := by
  induction Is with
  | nil => exact (holds_empty m Γ.stmts).mpr trivial
  | cons I Is ih =>
    have hM' : Holds m Γ.stmts (I.platform ∪ Implementation.platforms Is) := hM
    rw [holds_union] at hM'
    change Holds m Γ.stmts (I.specification ∪ Implementation.specifications Is)
    rw [holds_union]
    exact ⟨I.gives m (tools I (List.mem_cons_self ..)) hM'.1,
      ih (fun J hJ => tools J (List.mem_cons_of_mem _ hJ)) hM'.2⟩

end
