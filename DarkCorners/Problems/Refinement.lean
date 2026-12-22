import DarkCorners.Problems.Basic

/-! # Problems along a refinement

A refinement `ρ : Refinement C₀ C₁` maps the phenomena of the coarse context
`C₀` to the phenomena of the fine context `C₁` (`ρ.hom`). A statement over
`C₀` gives a statement over `C₁` by substitution (`Stmt.subst`). -/

open DarkCorners

section
variable {F B : Signature -> Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable {C₀ C₁ : Context} {K₀ K₁ : Type} [KeyIn K₀ K₁]

/-- The lower table `stmts₁` has each statement of the upper table `stmts₀`,
after substitution along `ρ`, at the lifted key. -/
class Refinement.Lifts (ρ : Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))) : Prop where
  get : ∀ k : K₀, stmts₁ (KeyIn.lift k) = (stmts₀ k).subst ρ.hom

/-- A lower table that has the substituted upper table as a part. -/
instance Refinement.Lifts.ofSub (ρ : Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature)))
    [Table.Sub (Stmt.subst ρ.hom ∘ stmts₀) stmts₁] : ρ.Lifts stmts₀ stmts₁ where
  get := Table.Sub.get (t₁ := Stmt.subst ρ.hom ∘ stmts₀)

-- The usual lower table: the substituted upper table, and new statements.
example {K : Type} (ρ : Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (new : Table K (Stmt C₁.signature (F C₁.signature))) :
    ρ.Lifts (K₁ := K₀ ⊕ K) stmts₀ ((Stmt.subst ρ.hom ∘ stmts₀) ⊕ₜ new) :=
  ⟨fun _ => rfl⟩

example {K : Type} (ρ : Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (new : Table K (Stmt C₁.signature (F C₁.signature))) :
    ρ.Lifts (K₁ := K₀ ⊕ K) stmts₀ ((Stmt.subst ρ.hom ∘ stmts₀) ⊕ₜ new) :=
  inferInstance

/-- The scope condition of a set of keys moves along the refinement: if each
phenomenon of each upper statement has a class in `cls` for the machine `M`,
then each phenomenon of each lifted statement has a class in `cls` for the
fibre of `M`. -/
theorem Refinement.scope_lift (ρ : Refinement C₀ C₁)
    {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
    {stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))} [hl : ρ.Lifts stmts₀ stmts₁]
    {ks : Finset K₀} {M : Finset C₀.Dom} {cls : Finset Class}
    (h : ∀ k ∈ ks, ∀ p ∈ (Scope.scope (stmts₀ k) : PhenSet C₀.signature), C₀.classOf M p ∈ cls) :
    ∀ k ∈ ks.lift K₁, ∀ p ∈ (Scope.scope (stmts₁ k) : PhenSet C₁.signature),
      C₁.classOf (ρ.fiber M) p ∈ cls := by
  intro k hk p hp
  obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_map.mp hk
  change p ∈ (Scope.scope (stmts₁ (KeyIn.lift k₀)) : PhenSet C₁.signature) at hp
  rw [hl.get k₀, Stmt.subst_scope] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
  rw [classOf_eq]
  exact h k₀ hk₀ p₀ hp₀

/-- A problem over `C₀`, as a problem over `C₁`. The machine is the fibre of
the machine: each domain of `C₁` whose parent is in the machine. `W` and `R`
are the lifted keys. -/
def Problem.lift (ρ : Refinement C₀ C₁)
    {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
    (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))) [ρ.Lifts stmts₀ stmts₁]
    (P : Problem C₀ stmts₀) : Problem C₁ stmts₁ where
  name := P.name
  machine := ρ.fiber P.machine
  W := P.W.lift K₁
  R := P.R.lift K₁
  W_scope := ρ.scope_lift P.W_scope
  R_scope := ρ.scope_lift P.R_scope

/-- A solution with keys in `K₀`, as a solution with keys in `K₁`. -/
def Solution.lift (K₁ : Type) [KeyIn K₀ K₁] (Sol : Solution K₀) : Solution K₁ where
  name := Sol.name
  S := Sol.S.lift K₁

/-- The lifted solution is in the scope of the lifted problem. -/
theorem Solution.ScopeOK.lift (ρ : Refinement C₀ C₁)
    {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
    (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))) [ρ.Lifts stmts₀ stmts₁]
    {P : Problem C₀ stmts₀} {Sol : Solution K₀} (h : Sol.ScopeOK P) :
    (Sol.lift K₁).ScopeOK (P.lift ρ stmts₁) :=
  ρ.scope_lift h

-- Lean finds `Lifts` for the usual lower table.
example {K : Type} (ρ : Refinement C₀ C₁)
    {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
    (new : Table K (Stmt C₁.signature (F C₁.signature))) (P : Problem C₀ stmts₀) :
    Problem C₁ ((Stmt.subst ρ.hom ∘ stmts₀) ⊕ₜ new) :=
  P.lift ρ _

end
