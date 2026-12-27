module

public import DarkCorners.Core
public import DarkCorners.Problems

@[expose] public section

open DarkCorners

structure ByProof (B : Type) {X : Type} [Models B X] (x : X) : Type where
  valid : ∀ b : B, Models.satisfies b x

instance {B X T : Type} [DecidableEq T] [Models B X] [Models B T] :
    Justifies (B := B) T (ByProof B (X := X)) where
  trusted := fun _ => ∅
  sound := fun j b _ => j.valid b

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] {Γ : Context F}

/-- A proof of adequacy at each interpretation, as evidence. -/
def ByProof.ofAdequate {P : Problem Γ} {S : Solution Γ.K}
    (h : S.Adequate (B := B Γ.signature) P) :
    ByProof (Γ.Interp B) (Claim.adequate (B := B) P S) where
  valid := fun i => (Claim.satisfies_adequate i P S).mpr (h i)

/-- A proof of relative consistency at each interpretation, as evidence. -/
def ByProof.ofRelativelyConsistent {P : Problem Γ} {S : Solution Γ.K}
    (h : ∀ i : Γ.Interp B, S.RelativelyConsistentAt P i) :
    ByProof (Γ.Interp B) (Claim.consistent (.relative B) P S) where
  valid := fun i => (ConsistencyNotion.relative_checkAt P S i).mpr (h i)

/-- A proof that the machine cannot make `W` false, as evidence. -/
def ByProof.ofEnvFeasible {P : Problem Γ} {S : Solution Γ.K}
    (h : ∀ (i : Γ.Interp B) (b : B Γ.signature),
      Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.EnvFeasibleAt P i b) :
    ByProof (Γ.Interp B) (Claim.envFeasible (B := B) P S) where
  valid := fun i => (Claim.satisfies_envFeasible i P S).mpr (h i)

end
