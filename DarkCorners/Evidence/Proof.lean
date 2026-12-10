import DarkCorners.Core
import DarkCorners.Problems

structure ByProof (B : Type) {X : Type} [Models B X] (x : X) : Type where
  valid : ∀ b : B, Models.satisfies b x

instance {B X T : Type} [Models B X] [Models B T] : Justifies (B := B) T (ByProof B (X := X)) where
  trusted := fun _ => []
  sound := fun j b _ => j.valid b

section variable {Sig : Signature} {A B : Type} [Scope Sig A] [Behavior Sig B] [Models B A]

def ByProof.ofAdequate {P : Problem Sig A} (h : P.Adequate (B := B)) :
    ByProof (Structure Sig B) P where
  valid := fun m hyps => List.forall_iff_forall_mem.mpr fun r hr => h r hr m hyps

end
