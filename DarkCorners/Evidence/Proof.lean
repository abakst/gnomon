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
variable {Sig : Signature} {A B K : Type} [DecidableEq K] [Scope Sig A] [Behavior Sig B]
variable [Models B A] {stmts : Table K (Stmt Sig A)}

def ByProof.ofAdequate {P : Problem stmts} {S : Solution K} (h : S.Adequate (B := B) P) :
    ByProof (Structure Sig B) (⟨P, S⟩ : AdequacyClaim stmts) where
  valid := fun m hyps r hr => h m.interpretation r hr m.behavior hyps

end
