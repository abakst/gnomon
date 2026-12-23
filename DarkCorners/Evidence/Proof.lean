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
variable {ctx : ContextDiagram} {A B K : Type} [DecidableEq K] [Scope ctx.signature A] [Behavior ctx.signature B]
variable [Models B A] {stmts : Table K (Stmt ctx.signature A)}

/-- A proof of adequacy at each interpretation, as evidence. -/
def ByProof.ofAdequate {P : Problem ctx stmts} {S : Solution K} (h : S.Adequate (B := B) P) :
    ByProof (Interpretation ctx.signature B) (Claim.adequate P S) where
  valid := h

end
