import DarkCorners.Problems.Justification

/-- Evidence that is only a text. It trusts the claim itself. -/
def ByText {A : Type} (_ : A) : Type := String

instance {B A : Type} [DecidableEq A] [Models B A] : Justifies (B := B) A (ByText (A := A)) where
  trusted := fun {φ} _ => {φ}
  sound := by
    intro φ txt b hyp
    exact hyp φ (Finset.mem_singleton_self φ)

instance {B A : Type} [DecidableEq A] [Models B A] :
    JustifiesListed (B := B) A (ByText (A := A)) where
  list := fun {φ} _ => [φ]
  toFinset := fun _ => rfl
