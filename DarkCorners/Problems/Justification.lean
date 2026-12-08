import DarkCorners.Core

def Justification (A : Type) := Formula A -> Type

variable {Sig : Signature} {A B : Type} [Scope Sig A] [Behavior Sig B] [Models B A]

class Justifies (J : Justification A) where
  trusted : { φ : Formula A } -> J φ -> Formula A
  sound : { φ : Formula A } -> (j : J φ) -> [trusted j] ⊢[B] φ

instance {J₁ J₂ : Justification A} [Justifies J₁] [Justifies J₂]: Justifies (fun φ => J₁ φ ⊕ J₂ φ) where
  trusted := fun j =>
    match j with
    | .inl j₁ => Justifies.trusted (B := B) j₁
    | .inr j₂ => Justifies.trusted (B := B) j₂

  sound := fun j =>
    match j with
    | .inl j₁ => Justifies.sound (B := B) j₁
    | .inr j₂ => Justifies.sound (B := B) j₂
