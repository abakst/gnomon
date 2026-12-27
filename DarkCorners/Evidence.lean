module

public import DarkCorners.Evidence.Text
public import DarkCorners.Evidence.Proof
public import DarkCorners.Evidence.Certificate
public import DarkCorners.Evidence.Implementation
public import DarkCorners.Evidence.Completed

@[expose] public section

open DarkCorners in
/-- Evidence from a text or from a certificate. The two sources trust items of
two types: a text trusts the claim itself, and a certificate trusts the
result of the tool. The evidence trusts items of the sum of the two types. -/
example {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
    [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] (Γ : Context F)
    {C : Type → Type} [Certificate C] [DecidableEq (C Γ.K)] :
    Justifies (B := Interpretation Γ.signature (B Γ.signature))
      (Claim B Γ ⊕ InEachBehavior (ToolResult Γ C))
      (fun c : Claim B Γ => ByText c ⊕ ByCertificate C c) :=
  inferInstance
