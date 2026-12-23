import DarkCorners.Core
import DarkCorners.Problems

open DarkCorners

structure ByProof (B : Type) {X : Type} [Models B X] (x : X) : Type where
  valid : ∀ b : B, Models.satisfies b x

instance {B X T : Type} [DecidableEq T] [Models B X] [Models B T] :
    Justifies (B := B) T (ByProof B (X := X)) where
  trusted := fun _ => ∅
  sound := fun j b _ => j.valid b

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] {Γ : Context F}
variable {B : Type} [Behavior Γ.signature B] [Models B (F Γ.signature)]

/-- A proof of adequacy at each interpretation, as evidence. -/
def ByProof.ofAdequate {P : Problem Γ} {S : Solution Γ.K} (h : S.Adequate (B := B) P) :
    ByProof (Interpretation Γ.signature B) (Claim.adequate P S) where
  valid := h

end
