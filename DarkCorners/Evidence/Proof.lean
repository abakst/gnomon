import DarkCorners.Core
import DarkCorners.Problems

open DarkCorners

structure ByProof (B : Type) {X : Type} [Models B X] (x : X) : Type where
  valid : ∀ b : B, Models.satisfies b x

instance {B X T : Type} [DecidableEq T] [Models B X] [Models B T] :
    Justifies (B := B) T (ByProof B (X := X)) where
  trusted := fun _ => ∅
  sound := fun j b _ => j.valid b

instance {B X T : Type} [DecidableEq T] [Models B X] [Models B T] :
    JustifiesListed (B := B) T (ByProof B (X := X)) where
  list := fun _ => []
  toFinset := fun _ => rfl

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] {N : ConsistencyNotion F B} {Γ : Context F}

/-- A proof of adequacy at each interpretation, as evidence. -/
def ByProof.ofAdequate {P : Problem Γ} {S : Solution Γ.K}
    (h : S.Adequate (B := B Γ.signature) P) :
    ByProof (Γ.Interp B) (Claim.adequate (N := N) P S) where
  valid := h

end
