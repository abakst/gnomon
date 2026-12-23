import DarkCorners.Evidence.Certificate
import DarkCorners.Evidence.Proof
import DarkCorners.Evidence.Text
import DarkCorners.Problems.Refinement

/-! # Evidence along a refinement

Evidence for a claim over `C₀` gives evidence for the lifted claim over `C₁`.

Evidence that trusts something trusts the same item after the lift: the same
statements, at their lifted keys. It does not trust the item of the upper
level, because all trusted items of a development are over one table. This
adds no trust: if the upper item is true at an interpretation, the lifted item
is true at each lower interpretation that agrees with it
(`Claim.satisfies_lift`, `ToolResult.lift_satisfies`). -/

open DarkCorners

section
variable {F B : Signature -> Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable {C₀ C₁ : ContextDiagram} {K₀ K₁ : Type} [KeyIn K₀ K₁] [DecidableEq K₀] [DecidableEq K₁]
variable (ρ : ContextDiagram.Refinement C₀ C₁)
variable {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
variable (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))) [ρ.Lifts stmts₀ stmts₁]

/-! ## Proof -/

/-- A proof of a claim gives a proof of the lifted claim. It trusts nothing. -/
def ByProof.lift [Extend B] {c : Claim stmts₀}
    (j : ByProof (Interpretation C₀.signature (B C₀.signature)) c) :
    ByProof (Interpretation C₁.signature (B C₁.signature)) (c.lift ρ stmts₁) where
  valid := fun i => Claim.satisfies_lift ρ (i.restrict_along ρ.hom) (j.valid _)

/-! ## Text -/

omit [DecidableEq K₀] [DecidableEq K₁] in
/-- A text for a claim, such as a signed review, as a text for the lifted
claim. The text does not change. The evidence trusts the lifted claim: the
person who signed the claim about the upper problem signed the same statements
at their lifted keys. -/
def ByText.lift {c : Claim stmts₀} (j : ByText c) : ByText (c.lift ρ stmts₁) :=
  j

/-! ## Certificate -/

variable {C : Type → Type} [Certificate C]

omit [DecidableEq K₀] [DecidableEq K₁] in
/-- The result of a tool about the same statements, at their lifted keys. -/
def ToolResult.lift (r : ToolResult stmts₀ C) : ToolResult stmts₁ C :=
  ⟨Certificate.map KeyIn.emb r.certificate⟩

/-- The lifted result says of a behavior what the result says of its
restriction. -/
theorem ToolResult.lift_holdsIn {i₀ : Interpretation C₀.signature (B C₀.signature)}
    {i₁ : Interpretation C₁.signature (B C₁.signature)}
    (along : Interpretation.Along ρ.hom i₀ i₁) (r : ToolResult stmts₀ C) (b : B C₁.signature) :
    (r.lift stmts₁).holdsIn (⟨i₁, b⟩ : Structure C₁.signature (B C₁.signature)) ↔
      r.holdsIn (⟨i₀, Restrict.restrict ρ.hom b⟩ : Structure C₀.signature (B C₀.signature)) := by
  unfold ToolResult.holdsIn ToolResult.lift
  rw [Certificate.complete_map, Certificate.assumed_map, Certificate.proved_map]
  exact imp_congr Iff.rfl (imp_congr (ρ.holds_lift along _ b) (ρ.holds_lift along _ b))

/-- If the result of a tool is true in each upper behavior, the lifted result
is true in each lower behavior. -/
theorem ToolResult.lift_satisfies {i₀ : Interpretation C₀.signature (B C₀.signature)}
    {i₁ : Interpretation C₁.signature (B C₁.signature)}
    (along : Interpretation.Along ρ.hom i₀ i₁) {r : ToolResult stmts₀ C}
    (h : Models.satisfies i₀ (InEachBehavior.mk r)) :
    Models.satisfies i₁ (InEachBehavior.mk (r.lift stmts₁)) :=
  fun b => (r.lift_holdsIn ρ stmts₁ along b).mpr (h _)

/-- A certificate for a claim, as a certificate for the lifted claim. The
evidence trusts the lifted result of the tool. -/
def ByCertificate.lift {c : Claim stmts₀} (j : ByCertificate C c) :
    ByCertificate C (c.lift ρ stmts₁) where
  certificate := Certificate.map KeyIn.emb j.certificate
  complete := (Certificate.complete_map _ _).trans j.complete
  adequacy := by rw [j.adequacy]; rfl
  assumed := by
    rw [Claim.lift_problem, Certificate.assumed_map]
    exact Finset.map_subset_map.mpr j.assumed
  proved := by
    rw [Claim.lift_problem, Certificate.proved_map]
    exact Finset.map_subset_map.mpr j.proved

end
