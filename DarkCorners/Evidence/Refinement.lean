import DarkCorners.Evidence.Certificate
import DarkCorners.Evidence.Proof
import DarkCorners.Evidence.Text
import DarkCorners.Problems.Refinement

/-! # Evidence along a refinement

Evidence for a claim over `Γ₀` gives evidence for the lifted claim over `Γ₁`.

Evidence that trusts something trusts the same item after the lift: the same
statements, at their lifted keys. It does not trust the item of the upper
level, because all trusted items of a development are in one context. This
adds no trust: if the upper item is true at an interpretation, the lifted item
is true at each lower interpretation that agrees with it
(`Claim.satisfies_lift`, `ToolResult.lift_satisfies`). -/

open DarkCorners

section
variable {F B : Signature -> Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)

/-! ## The result of a tool -/

variable {C : Type → Type} [Certificate C]

/-- The result of a tool about the same statements, at their lifted keys. -/
def ToolResult.lift (r : ToolResult Γ₀ C) : ToolResult Γ₁ C :=
  ⟨Certificate.map ρ.key r.certificate⟩

/-- The lifted result says of a behavior what the result says of its
restriction. -/
theorem ToolResult.lift_holdsIn {i₀ : Interpretation Γ₀.signature (B Γ₀.signature)}
    {i₁ : Interpretation Γ₁.signature (B Γ₁.signature)}
    (along : Interpretation.Along ρ.hom i₀ i₁) (r : ToolResult Γ₀ C) (b : B Γ₁.signature) :
    (r.lift ρ).holdsIn (⟨i₁, b⟩ : Structure Γ₁.signature (B Γ₁.signature)) ↔
      r.holdsIn (⟨i₀, Restrict.restrict ρ.hom b⟩ : Structure Γ₀.signature (B Γ₀.signature)) := by
  unfold ToolResult.holdsIn ToolResult.lift
  rw [Certificate.complete_map, Certificate.assumed_map, Certificate.proved_map]
  exact imp_congr Iff.rfl (imp_congr (ρ.holds_lift along _ b) (ρ.holds_lift along _ b))

/-- If the result of a tool is true in each upper behavior, the lifted result
is true in each lower behavior. -/
theorem ToolResult.lift_satisfies {i₀ : Interpretation Γ₀.signature (B Γ₀.signature)}
    {i₁ : Interpretation Γ₁.signature (B Γ₁.signature)}
    (along : Interpretation.Along ρ.hom i₀ i₁) {r : ToolResult Γ₀ C}
    (h : Models.satisfies i₀ (InEachBehavior.mk r)) :
    Models.satisfies i₁ (InEachBehavior.mk (r.lift ρ)) :=
  fun b => (r.lift_holdsIn ρ along b).mpr (h _)

variable [Vocabulary F B]

/-! ## Proof -/

/-- A proof of a claim gives a proof of the lifted claim. It trusts nothing. -/
def ByProof.lift [Extend B] {c : Claim B Γ₀}
    (j : ByProof (Interpretation Γ₀.signature (B Γ₀.signature)) c) :
    ByProof (Interpretation Γ₁.signature (B Γ₁.signature)) (c.lift ρ) where
  valid := fun i => Claim.satisfies_lift ρ (i.restrict_along ρ.hom) (j.valid _)

/-! ## Text -/

/-- A text for a claim, such as a signed review, as a text for the lifted
claim. The text does not change. The evidence trusts the lifted claim: the
person who signed the claim about the upper problem signed the same statements
at their lifted keys. -/
def ByText.lift {c : Claim B Γ₀} (j : ByText c) : ByText (c.lift ρ) :=
  j

/-! ## Certificate -/

/-- A certificate for a claim, as a certificate for the lifted claim. The
evidence trusts the lifted result of the tool. -/
def ByCertificate.lift {c : Claim B Γ₀} (j : ByCertificate C c) :
    ByCertificate C (c.lift ρ) where
  certificate := Certificate.map ρ.key j.certificate
  complete := (Certificate.complete_map _ _).trans j.complete
  specification := j.specification.map ρ.key
  adequacy := by
    show ρ.liftSentence c.sentence = _
    rw [j.adequacy]
    rfl
  assumed := by
    rw [Claim.lift_problem, Certificate.assumed_map]
    exact List.map_subset _ j.assumed
  proved := by
    rw [Claim.lift_problem, Certificate.proved_map]
    exact List.map_subset _ j.proved

end
