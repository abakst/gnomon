import DarkCorners.Problems.Justification

def ByText {A : Type} (_ : Formula A) : Type := String

instance [Models B A]: Justifies (B := B) (A := A) ByText where
  trusted := fun {φ} _ => φ
  sound := by intros φ txt bx hyp ; exact hyp
