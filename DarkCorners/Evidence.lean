import DarkCorners.Evidence.Text
import DarkCorners.Evidence.Proof
import DarkCorners.Evidence.Certificate
import DarkCorners.Evidence.Implementation
import DarkCorners.Evidence.Completed
import DarkCorners.Evidence.Refinement

open DarkCorners in
/-- Evidence from a text or from a certificate. The two sources trust items of
two types: a text trusts the claim itself, and a certificate trusts the
result of the tool. The evidence trusts items of the sum of the two types. -/
example {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
    [∀ S, Models (B S) (F S)] [Subst F B] (N : ConsistencyNotion F B) (Γ : Context F)
    {C : Type → Type} [Certificate C] [DecidableEq (C Γ.K)] :
    Justifies (B := Interpretation Γ.signature (B Γ.signature))
      (Claim N Γ ⊕ InEachBehavior (ToolResult Γ C))
      (fun c : Claim N Γ => ByText c ⊕ ByCertificate C c) :=
  inferInstance
