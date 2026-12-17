import DarkCorners.Core
import DarkCorners.Problems

open DarkCorners

/-- A certificate of a tool. It names the statements that the tool assumed and
the statements that it proved by their keys in the table of the development.
So a tool cannot speak about a statement that the development does not
declare. -/
class Certificate (K : outParam Type) (C : Type) where
  assumed : C → Finset K
  proved : C → Finset K
  complete : C → Bool
  describe : C → String

section
variable {ctx : Context} {A B C K : Type} [DecidableEq K] [Scope ctx.signature A] [Behavior ctx.signature B]
variable [Models B A] [Certificate K C]

/-- The result of a tool, with the table that gives its meaning. This is the
item that evidence from a certificate trusts. Two results of the same
certificate are the same item. -/
structure ToolResult (stmts : Table K (Stmt ctx.signature A)) (C : Type) where
  certificate : C

variable {stmts : Table K (Stmt ctx.signature A)}

/-- Lean can decide if two results are the same. -/
instance [DecidableEq C] : DecidableEq (ToolResult stmts C) :=
  fun r₁ r₂ => decidable_of_iff (r₁.certificate = r₂.certificate)
    ⟨fun h => by cases r₁; cases r₂; simp_all, fun h => h ▸ rfl⟩

/-- What the result of a tool says about a behavior: if the certificate is
complete, the statements that the tool assumed give the statements that it
proved. A certificate that is not complete says nothing. -/
def ToolResult.holdsIn (r : ToolResult stmts C) (m : Structure ctx.signature B) : Prop :=
  Certificate.complete r.certificate = true →
    Holds m stmts (Certificate.assumed r.certificate) →
      Holds m stmts (Certificate.proved r.certificate)

instance : Models (Structure ctx.signature B) (ToolResult stmts C) where
  satisfies := fun m r => r.holdsIn m

/-- An item that is true in each behavior at an interpretation. A tool makes
a claim about each run of a program, so the result of a tool is trusted in
this form. -/
structure InEachBehavior (T : Type) where
  item : T
  deriving DecidableEq

instance {T : Type} [Models (Structure ctx.signature B) T] :
    Models (Interpretation ctx.signature B) (InEachBehavior T) where
  satisfies := fun i t => ∀ b : B, Models.satisfies (⟨i, b⟩ : Structure ctx.signature B) t.item

/-- Evidence from a tool. It is evidence for a claim of adequacy only. The
problem agrees with the certificate: `W` has each statement that the tool
assumed, and the tool proved each statement of `R`. Lean can decide the two
conditions. -/
structure ByCertificate (C : Type) [Certificate K C] (c : Claim stmts) where
  certificate : C
  complete : Certificate.complete certificate = true
  adequacy : c = .adequate c.problem c.solution
  assumed : Certificate.assumed certificate ⊆ c.problem.W
  proved : c.problem.R ⊆ Certificate.proved certificate

/-- The evidence trusts only the result of the tool. -/
def ByCertificate.trusted {c : Claim stmts} (j : ByCertificate C c) :
    Finset (InEachBehavior (ToolResult stmts C)) :=
  {⟨⟨j.certificate⟩⟩}

theorem Certificate.sound
  {c : Claim stmts}
  (j : ByCertificate C c)
  (i : Interpretation ctx.signature B)
  (hyp : ∀ t ∈ j.trusted, Models.satisfies i t):
  ------------------------
  Models.satisfies i c := by
  rw [j.adequacy]
  intro r hr b hWS
  have result : (⟨j.certificate⟩ : ToolResult stmts C).holdsIn ⟨i, b⟩ :=
    hyp ⟨⟨j.certificate⟩⟩ (Finset.mem_singleton_self _) b
  have proved := result j.complete
    (hWS.mono (j.assumed.trans Finset.subset_union_left))
  exact proved r (j.proved hr)

instance [DecidableEq C] : Justifies (B := Interpretation ctx.signature B)
    (InEachBehavior (ToolResult stmts C)) (ByCertificate (stmts := stmts) C) where
  trusted := ByCertificate.trusted
  sound := Certificate.sound

end
