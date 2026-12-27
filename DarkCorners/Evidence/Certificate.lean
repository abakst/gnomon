module

public import DarkCorners.Core
public import DarkCorners.Problems

@[expose] public section

open DarkCorners

/-- A certificate of a tool. It names the statements that the tool assumed and
the statements that it proved by their keys in the table of the development.
So a tool cannot speak about a statement that the development does not
declare.

`C K` is the type of the certificates over the keys `K`. The keys of a
certificate can be replaced along an embedding (`map`). It is then about the
statements at the new keys. -/
class Certificate (C : Type → Type) where
  assumed : {K : Type} → [DecidableEq K] → C K → List K
  proved : {K : Type} → [DecidableEq K] → C K → List K
  complete : {K : Type} → C K → Bool
  describe : {K : Type} → C K → String
  map : {K K' : Type} → (K ↪ K') → C K → C K'
  /-- The new keys of the assumed statements are assumed. -/
  assumed_map : ∀ {K K' : Type} [DecidableEq K] [DecidableEq K'] (e : K ↪ K') (c : C K),
    assumed (map e c) = (assumed c).map e
  /-- The new keys of the proved statements are proved. -/
  proved_map : ∀ {K K' : Type} [DecidableEq K] [DecidableEq K'] (e : K ↪ K') (c : C K),
    proved (map e c) = (proved c).map e
  complete_map : ∀ {K K' : Type} (e : K ↪ K') (c : C K), complete (map e c) = complete c

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B]
variable {Γ : Context F} {C : Type → Type} [Certificate C]

/-- The result of a tool, with the context that gives its meaning. This is the
item that evidence from a certificate trusts. Two results of the same
certificate are the same item. -/
structure ToolResult (Γ : Context F) (C : Type → Type) where
  certificate : C Γ.K

/-- Lean can decide if two results are the same. -/
instance [DecidableEq (C Γ.K)] : DecidableEq (ToolResult Γ C) :=
  fun r₁ r₂ => decidable_of_iff (r₁.certificate = r₂.certificate)
    ⟨fun h => by cases r₁; cases r₂; simp_all, fun h => h ▸ rfl⟩

/-- What the result of a tool says about a behavior: if the certificate is
complete, the statements that the tool assumed give the statements that it
proved. A certificate that is not complete says nothing. -/
def ToolResult.holdsIn (r : ToolResult Γ C) (m : Structure Γ.signature (B Γ.signature)) : Prop :=
  Certificate.complete r.certificate = true →
    Holds m Γ.stmts (Certificate.assumed r.certificate) →
      Holds m Γ.stmts (Certificate.proved r.certificate)

instance : Models (Structure Γ.signature (B Γ.signature)) (ToolResult Γ C) where
  satisfies := fun m r => r.holdsIn m

/-- An item that is true in each behavior at an interpretation. A tool makes
a claim about each run of a program, so the result of a tool is trusted in
this form. -/
structure InEachBehavior (T : Type) where
  item : T
  deriving DecidableEq

instance {T : Type} [Models (Structure Γ.signature (B Γ.signature)) T] :
    Models (Interpretation Γ.signature (B Γ.signature)) (InEachBehavior T) where
  satisfies := fun i t => ∀ b : B Γ.signature, Models.satisfies (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) t.item

/-- Evidence from a tool. It is evidence only for a claim whose sentence is
the adequacy of a specification for its problem. The
problem agrees with the certificate: `W` has each statement that the tool
assumed, and the tool proved each statement of `R`. Lean can decide the two
conditions. -/
structure ByCertificate (C : Type → Type) [Certificate C] (c : Claim B Γ) where
  certificate : C Γ.K
  complete : Certificate.complete certificate = true
  /-- The specification that the tool proved adequate. -/
  specification : List Γ.K
  adequacy : c.sentence = Judgment.adequate c.problem ⟨c.problem.name, specification⟩
  assumed : Certificate.assumed certificate ⊆ c.problem.W
  proved : c.problem.R ⊆ Certificate.proved certificate

/-- The evidence trusts only the result of the tool. -/
def ByCertificate.trusted {c : Claim B Γ} (j : ByCertificate C c) :
    List (InEachBehavior (ToolResult Γ C)) :=
  {⟨⟨j.certificate⟩⟩}

theorem Certificate.sound
  {c : Claim B Γ}
  (j : ByCertificate C c)
  (i : Interpretation Γ.signature (B Γ.signature))
  (hyp : ∀ t ∈ j.trusted, Models.satisfies i t):
  ------------------------
  Models.satisfies i c := by
  show Γ.holds i c.sentence
  rw [j.adequacy]
  refine (Judgment.holds_adequate i c.problem ⟨c.problem.name, j.specification⟩).mpr ?_
  intro r hr b hWS
  have result : (⟨j.certificate⟩ : ToolResult Γ C).holdsIn ⟨i, b⟩ :=
    hyp ⟨⟨j.certificate⟩⟩ (Keys.mem_singleton_self _) b
  have proved := result j.complete
    (hWS.mono (List.Subset.trans j.assumed Keys.subset_union_left))
  exact proved r (j.proved hr)

instance [DecidableEq (C Γ.K)] : Justifies (B := Interpretation Γ.signature (B Γ.signature))
    (InEachBehavior (ToolResult Γ C)) (ByCertificate (B := B) (Γ := Γ) C) where
  trusted := ByCertificate.trusted
  sound := Certificate.sound

end
