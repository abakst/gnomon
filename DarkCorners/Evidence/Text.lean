import DarkCorners.Problems.Justification

/-- Evidence that is only a text. It trusts the claim itself. -/
def ByText {A : Type} (_ : A) : Type := String

instance {B A : Type} [Models B A] : Justifies (B := B) A (ByText (A := A)) where
  trusted := fun {φ} _ => [φ]
  sound := by
    intro φ txt b hyp
    exact (List.forall_iff_forall_mem.mp hyp) φ (List.mem_singleton.mpr rfl)
