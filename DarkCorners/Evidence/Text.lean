module

public import DarkCorners.Problems.Justification

@[expose] public section

/-- Evidence that is only a text. It trusts the claim itself. -/
def ByText {A : Type} (_ : A) : Type := String

instance {B A : Type} [DecidableEq A] [Models B A] : Justifies (B := B) A (ByText (A := A)) where
  trusted := fun {φ} _ => {φ}
  sound := by
    intro φ txt b hyp
    exact hyp φ (Keys.mem_singleton_self φ)
