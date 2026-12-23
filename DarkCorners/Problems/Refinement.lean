import DarkCorners.Problems.Basic
import DarkCorners.Problems.Rule

/-! # Problems along a refinement

A refinement `ρ : ContextDiagram.Refinement C₀ C₁` maps the phenomena of the coarse context
`C₀` to the phenomena of the fine context `C₁` (`ρ.hom`). A statement over
`C₀` gives a statement over `C₁` by substitution (`Stmt.subst`). -/

open DarkCorners

section
variable {F B : Signature -> Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable {C₀ C₁ : ContextDiagram} {K₀ K₁ : Type} [KeyIn K₀ K₁]

/-- The lower table `stmts₁` has each statement of the upper table `stmts₀`,
after substitution along `ρ`, at the lifted key. -/
class ContextDiagram.Refinement.Lifts (ρ : ContextDiagram.Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))) : Prop where
  get : ∀ k : K₀, stmts₁ (KeyIn.lift k) = (stmts₀ k).subst ρ.hom

/-- A lower table that has the substituted upper table as a part. -/
instance ContextDiagram.Refinement.Lifts.ofSub (ρ : ContextDiagram.Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature)))
    [Table.Sub (Stmt.subst ρ.hom ∘ stmts₀) stmts₁] : ρ.Lifts stmts₀ stmts₁ where
  get := Table.Sub.get (t₁ := Stmt.subst ρ.hom ∘ stmts₀)

-- The usual lower table: the substituted upper table, and new statements.
example {K : Type} (ρ : ContextDiagram.Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (new : Table K (Stmt C₁.signature (F C₁.signature))) :
    ρ.Lifts (K₁ := K₀ ⊕ K) stmts₀ ((Stmt.subst ρ.hom ∘ stmts₀) ⊕ₜ new) :=
  ⟨fun _ => rfl⟩

example {K : Type} (ρ : ContextDiagram.Refinement C₀ C₁)
    (stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature)))
    (new : Table K (Stmt C₁.signature (F C₁.signature))) :
    ρ.Lifts (K₁ := K₀ ⊕ K) stmts₀ ((Stmt.subst ρ.hom ∘ stmts₀) ⊕ₜ new) :=
  inferInstance

/-- The scope condition of a set of keys moves along the refinement: if each
phenomenon of each upper statement has a class in `cls` for the machine `M`,
then each phenomenon of each lifted statement has a class in `cls` for the
fibre of `M`. -/
theorem ContextDiagram.Refinement.scope_lift (ρ : ContextDiagram.Refinement C₀ C₁)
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
def Problem.lift (ρ : ContextDiagram.Refinement C₀ C₁)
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
theorem Solution.ScopeOK.lift (ρ : ContextDiagram.Refinement C₀ C₁)
    {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
    (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))) [ρ.Lifts stmts₀ stmts₁]
    {P : Problem C₀ stmts₀} {Sol : Solution K₀} (h : Sol.ScopeOK P) :
    (Sol.lift K₁).ScopeOK (P.lift ρ stmts₁) :=
  ρ.scope_lift h

-- Lean finds `Lifts` for the usual lower table.
example {K : Type} (ρ : ContextDiagram.Refinement C₀ C₁)
    {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
    (new : Table K (Stmt C₁.signature (F C₁.signature))) (P : Problem C₀ stmts₀) :
    Problem C₁ ((Stmt.subst ρ.hom ∘ stmts₀) ⊕ₜ new) :=
  P.lift ρ _

/-! ## Transport of claims

Each claim about a problem and a solution over `C₀` gives the same claim about
their lifts over `C₁`. The interpretations `i₀` and `i₁` must agree along
`ρ.hom`. `i₁.restrict ρ.hom` is such an `i₀` for each `i₁`. -/

section Transport
variable (ρ : ContextDiagram.Refinement C₀ C₁)
variable {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}
variable {stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))} [hl : ρ.Lifts stmts₀ stmts₁]
variable {i₀ : Interpretation C₀.signature (B C₀.signature)}
variable {i₁ : Interpretation C₁.signature (B C₁.signature)}
variable {P : Problem C₀ stmts₀} {Sol : Solution K₀}

include hl in
/-- A lifted statement is true of `b` exactly when the upper statement is true
of the restriction of `b`. -/
theorem ContextDiagram.Refinement.satisfies_lift (along : Interpretation.Along ρ.hom i₀ i₁) (k : K₀)
    (b : B C₁.signature) :
    Models.satisfies (⟨i₁, b⟩ : Structure C₁.signature (B C₁.signature)) (stmts₁ (KeyIn.lift k)) ↔
      Models.satisfies (⟨i₀, Restrict.restrict ρ.hom b⟩ : Structure C₀.signature (B C₀.signature))
        (stmts₀ k) := by
  rw [hl.get k]
  exact Formula.subst_satisfies ρ.hom along (stmts₀ k).statement b

include hl in
/-- The lifted statements are true of `b` exactly when the upper statements
are true of the restriction of `b`. -/
theorem ContextDiagram.Refinement.holds_lift (along : Interpretation.Along ρ.hom i₀ i₁) (ks : Finset K₀)
    (b : B C₁.signature) :
    Holds (⟨i₁, b⟩ : Structure C₁.signature (B C₁.signature)) stmts₁ (ks.lift K₁) ↔
      Holds (⟨i₀, Restrict.restrict ρ.hom b⟩ : Structure C₀.signature (B C₀.signature))
        stmts₀ ks := by
  constructor
  · intro h k hk
    exact (ρ.satisfies_lift along k b).mp (h _ ((Finset.mem_lift ks k).mpr hk))
  · intro h k hk
    obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_map.mp hk
    exact (ρ.satisfies_lift along k₀ b).mpr (h k₀ hk₀)

/-- Adequate at the upper level gives adequate at the lower level. -/
theorem Solution.AdequateAt.lift [DecidableEq K₀] [DecidableEq K₁]
    (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : Sol.AdequateAt P i₀) : (Sol.lift K₁).AdequateAt (P.lift ρ stmts₁) i₁ := by
  intro r hr b hb
  obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
  refine (ρ.satisfies_lift along r₀ b).mpr (h r₀ hr₀ _ ((ρ.holds_lift (stmts₁ := stmts₁) along _ b).mp ?_))
  rw [Finset.lift, Finset.map_union]
  exact hb

/-- The image of a visible phenomenon of the environment is visible. -/
theorem Problem.envVisible_lift :
    P.envVisible.image ρ.hom.map ⊆ (P.lift ρ stmts₁).envVisible := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (classOf_eq ρ P.machine p).trans (Finset.mem_filter.mp hp).2⟩

/-- Take a set of phenomena by class. For the fibre, each phenomenon of the
set is the image of a phenomenon of the upper set, or is new. -/
theorem ContextDiagram.Refinement.filter_class_subset (M : Finset C₀.Dom) (c : Class → Prop) [DecidablePred c] :
    (Finset.univ.filter (fun q => c (C₁.classOf (ρ.fiber M) q)) : PhenSet C₁.signature) ⊆
      (Finset.univ.filter (fun p => c (C₀.classOf M p)) : PhenSet C₀.signature).image ρ.hom.map
        ∪ (Finset.univ \ Finset.univ.image ρ.hom.map) := by
  intro q hq
  by_cases h : q ∈ Finset.univ.image ρ.hom.map
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
    have hq' := (Finset.mem_filter.mp hq).2
    rw [classOf_eq] at hq'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)

variable [Extend B]

/-- If the machine can satisfy `S` for the restriction of `b`, it can satisfy
the lifted `S` for `b`. -/
theorem Solution.SpecFeasibleAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    {b : B C₁.signature} (h : Sol.SpecFeasibleAt P i₀ (Restrict.restrict ρ.hom b)) :
    (Sol.lift K₁).SpecFeasibleAt (P.lift ρ stmts₁) i₁ b := by
  obtain ⟨b₀, hb₀, hS⟩ := h
  refine ⟨Extend.extend ρ.hom ρ.phenomenon_inj b₀ b, ?_, ?_⟩
  · refine (Behavior.equiv _).symm (Behavior.agree_mono
      (ρ.filter_class_subset P.machine (· = .ev))
      (Extend.agree ρ.hom ρ.phenomenon_inj ((Behavior.equiv _).symm hb₀)
        ((Behavior.equiv _).refl b)))
  · refine (ρ.holds_lift (stmts₀ := stmts₀) along Sol.S _).mpr ?_
    rw [Extend.restrict_extend]
    exact hS

/-- If the machine cannot make `W` false for the restriction of `b`, it cannot
make the lifted `W` false for `b`. -/
theorem Solution.EnvFeasibleAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    {b : B C₁.signature} (h : Sol.EnvFeasibleAt P i₀ (Restrict.restrict ρ.hom b)) :
    (Sol.lift K₁).EnvFeasibleAt (P.lift ρ stmts₁) i₁ b := by
  intro b' hb' hS
  obtain ⟨b₀, hb₀, hW⟩ := h (Restrict.restrict ρ.hom b')
    ((Restrict.agree ρ.hom _ b b').mp
      (Behavior.agree_mono (Problem.envVisible_lift ρ (stmts₁ := stmts₁)) hb'))
    ((ρ.holds_lift (stmts₀ := stmts₀) along Sol.S b').mp hS)
  refine ⟨Extend.extend ρ.hom ρ.phenomenon_inj b₀ b', ?_, ?_⟩
  · refine (Behavior.equiv _).symm (Behavior.agree_mono
      (ρ.filter_class_subset P.machine (· ≠ .eh))
      (Extend.agree ρ.hom ρ.phenomenon_inj ((Behavior.equiv _).symm hb₀)
        ((Behavior.equiv _).refl b')))
  · refine (ρ.holds_lift (stmts₀ := stmts₀) along P.W _).mpr ?_
    rw [Extend.restrict_extend]
    exact hW

/-- Realizable at the upper level gives realizable at the lower level. -/
theorem Solution.RealizableAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : Sol.RealizableAt P i₀) : (Sol.lift K₁).RealizableAt (P.lift ρ stmts₁) i₁ := by
  intro b hW
  obtain ⟨hspec, henv⟩ := h _ ((ρ.holds_lift (stmts₀ := stmts₀) along P.W b).mp hW)
  exact ⟨hspec.lift ρ along, henv.lift ρ along⟩

/-- Not vacuous at the upper level gives not vacuous at the lower level. The
witness is an extension of the upper witness. -/
theorem Problem.NonVacuous.lift (h : P.NonVacuous (B := B C₀.signature)) :
    (P.lift ρ stmts₁).NonVacuous (B := B C₁.signature) := by
  obtain ⟨⟨i, b⟩, hW, hR⟩ := h
  obtain ⟨base⟩ := Behavior.nonempty (Sig := C₁.signature) (Bx := B C₁.signature)
  have along := Interpretation.extend_along ρ.hom ρ.phenomenon_inj i
  refine ⟨⟨i.extend ρ.hom, Extend.extend ρ.hom ρ.phenomenon_inj b base⟩, ?_, ?_⟩
  · refine (ρ.holds_lift (stmts₀ := stmts₀) along P.W _).mpr ?_
    rw [Extend.restrict_extend]
    exact hW
  · intro hR'
    have := (ρ.holds_lift (stmts₀ := stmts₀) along P.R _).mp hR'
    rw [Extend.restrict_extend] at this
    exact hR this

end Transport

/-! ## Claims -/

section Claims
variable (ρ : ContextDiagram.Refinement C₀ C₁)
variable {stmts₀ : Table K₀ (Stmt C₀.signature (F C₀.signature))}

/-- An informal statement stays informal after substitution. -/
theorem Stmt.is_informal_subst {S S' : Signature} (f : S.Hom S') (s : Stmt S (F S)) :
    (s.subst f).is_informal_statement = s.is_informal_statement := by
  obtain ⟨_, φ⟩ := s
  cases φ with
  | atom a => cases a <;> rfl
  | _ => rfl

/-- A claim over `C₀`, as a claim over `C₁`: the same claim about the lifted
problem, the lifted solution and the lifted keys. -/
def Claim.lift (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature)))
    [hl : ρ.Lifts stmts₀ stmts₁] : Claim stmts₀ -> Claim stmts₁
  | .adequate P S => .adequate (P.lift ρ stmts₁) (S.lift K₁)
  | .realizable P S => .realizable (P.lift ρ stmts₁) (S.lift K₁)
  | .envFeasible P S => .envFeasible (P.lift ρ stmts₁) (S.lift K₁)
  | .specFeasible P S => .specFeasible (P.lift ρ stmts₁) (S.lift K₁)
  | .reading P informal read isInformal scope =>
    .reading (P.lift ρ stmts₁) (KeyIn.lift informal) (KeyIn.lift read)
      (by rw [hl.get, Stmt.is_informal_subst]; exact isInformal)
      (by rw [hl.get, hl.get, Stmt.subst_scope, Stmt.subst_scope]
          exact Finset.image_subset_image scope)

/-- The problem of the lifted claim is the lifted problem. -/
theorem Claim.lift_problem (stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature)))
    [ρ.Lifts stmts₀ stmts₁] (c : Claim stmts₀) :
    (c.lift ρ stmts₁).problem = c.problem.lift ρ stmts₁ := by
  cases c <;> rfl

/-- A claim that is true at the upper level gives a lifted claim that is true
at the lower level. -/
theorem Claim.satisfies_lift [DecidableEq K₀] [DecidableEq K₁] [Extend B]
    {stmts₁ : Table K₁ (Stmt C₁.signature (F C₁.signature))} [ρ.Lifts stmts₀ stmts₁]
    {i₀ : Interpretation C₀.signature (B C₀.signature)}
    {i₁ : Interpretation C₁.signature (B C₁.signature)}
    (along : Interpretation.Along ρ.hom i₀ i₁) {c : Claim stmts₀}
    (h : Models.satisfies i₀ c) : Models.satisfies i₁ (c.lift ρ stmts₁) := by
  cases c with
  | adequate P S => exact Solution.AdequateAt.lift ρ along h
  | realizable P S => exact Solution.RealizableAt.lift ρ along h
  | envFeasible P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  | specFeasible P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  | reading P informal read _ _ =>
    exact fun b => (ρ.satisfies_lift along informal b).trans
      ((h _).trans (ρ.satisfies_lift along read b).symm)

end Claims

end
