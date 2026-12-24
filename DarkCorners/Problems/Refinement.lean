import DarkCorners.Problems.Basic
import DarkCorners.Problems.Rule

/-! # Problems along a refinement

A refinement `ρ : Context.Refinement Γ₀ Γ₁` maps the phenomena of the coarse
context `Γ₀` to the phenomena of the fine context `Γ₁` (`ρ.hom`), and the keys
of `Γ₀` to keys of `Γ₁` (`ρ.key`). A statement of `Γ₀` gives a statement of
`Γ₁` by substitution (`Stmt.subst`). -/

open DarkCorners

section
variable {F B : Signature -> Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]

/-- `Γ₁` refines `Γ₀`: the diagram of `Γ₁` refines the diagram of `Γ₀`, and
the table of `Γ₁` has each statement of `Γ₀`, after substitution. -/
structure Context.Refinement (Γ₀ Γ₁ : Context F) where
  diagram : ContextDiagram.Refinement Γ₀.diagram Γ₁.diagram
  /-- The key in `Γ₁` of each statement of `Γ₀`. -/
  key : Γ₀.K ↪ Γ₁.K := by exact KeyIn.emb
  /-- The statement at the new key is the substituted statement. -/
  stmts : ∀ k, Γ₁.stmts (key k) = (Γ₀.stmts k).subst diagram.hom := by exact fun _ => rfl

variable {Γ₀ Γ₁ : Context F}

/-- The map of the phenomena. -/
abbrev Context.Refinement.hom (ρ : Context.Refinement Γ₀ Γ₁) :
    Signature.Hom Γ₀.signature Γ₁.signature :=
  ρ.diagram.hom

-- The usual lower table: the substituted upper table, and new statements.
-- Lean finds the keys and the proof.
example {C : ContextDiagram} (ρ : ContextDiagram.Refinement Γ₀.diagram C)
    {K : Type} [DecidableEq K] [KeyName K] (new : Table K (Stmt C.signature (F C.signature))) :
    Context.Refinement Γ₀
      { diagram := C, K := Γ₀.K ⊕ K, stmts := (Stmt.subst ρ.hom ∘ Γ₀.stmts) ⊕ₜ new } where
  diagram := ρ

/-- The scope condition of a set of keys moves along the refinement: if each
phenomenon of each upper statement has a class in `cls` for the machine `M`,
then each phenomenon of each lifted statement has a class in `cls` for the
fibre of `M`. -/
theorem Context.Refinement.scope_lift (ρ : Context.Refinement Γ₀ Γ₁)
    {ks : Finset Γ₀.K} {M : Finset Γ₀.diagram.Dom} {cls : Finset Class}
    (h : ∀ k ∈ ks, ∀ p ∈ (Scope.scope (Γ₀.stmts k) : PhenSet Γ₀.signature), Γ₀.diagram.classOf M p ∈ cls) :
    ∀ k ∈ ks.map ρ.key, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf (ρ.diagram.fiber M) p ∈ cls := by
  intro k hk p hp
  obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_map.mp hk
  change p ∈ (Scope.scope (Γ₁.stmts (ρ.key k₀)) : PhenSet Γ₁.signature) at hp
  rw [ρ.stmts k₀, Stmt.subst_scope] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
  rw [classOf_eq]
  exact h k₀ hk₀ p₀ hp₀

/-- A problem over `Γ₀`, as a problem over `Γ₁`. The machine is the fibre of
the machine: each domain of `Γ₁` whose parent is in the machine. `W` and `R`
are the lifted keys. -/
def Problem.lift (ρ : Context.Refinement Γ₀ Γ₁)
    (P : Problem Γ₀) : Problem Γ₁ where
  name := P.name
  machine := ρ.diagram.fiber P.machine
  W := P.W.map ρ.key
  R := P.R.map ρ.key
  W_scope := ρ.scope_lift P.W_scope
  R_scope := ρ.scope_lift P.R_scope

/-- A solution with keys in `Γ₀`, as a solution with keys in `Γ₁`. -/
def Solution.lift (ρ : Context.Refinement Γ₀ Γ₁) (Sol : Solution Γ₀.K) : Solution Γ₁.K where
  name := Sol.name
  S := Sol.S.map ρ.key

/-- The lifted solution is in the scope of the lifted problem. -/
theorem Solution.ScopeOK.lift (ρ : Context.Refinement Γ₀ Γ₁)
    {P : Problem Γ₀} {Sol : Solution Γ₀.K} (h : Sol.ScopeOK P) :
    (Sol.lift ρ).ScopeOK (P.lift ρ) :=
  ρ.scope_lift h

/-! ## Transport of claims

Each claim about a problem and a solution over `Γ₀` gives the same claim about
their lifts over `Γ₁`. The interpretations `i₀` and `i₁` must agree along
`ρ.hom`. `i₁.restrict ρ.hom` is such an `i₀` for each `i₁`. -/

section Transport
variable (ρ : Context.Refinement Γ₀ Γ₁)
variable {i₀ : Interpretation Γ₀.signature (B Γ₀.signature)}
variable {i₁ : Interpretation Γ₁.signature (B Γ₁.signature)}
variable {P : Problem Γ₀} {Sol : Solution Γ₀.K}

/-- A lifted statement is true of `b` exactly when the upper statement is true
of the restriction of `b`. -/
theorem Context.Refinement.satisfies_lift (along : Interpretation.Along ρ.hom i₀ i₁) (k : Γ₀.K)
    (b : B Γ₁.signature) :
    Models.satisfies (⟨i₁, b⟩ : Structure Γ₁.signature (B Γ₁.signature)) (Γ₁.stmts (ρ.key k)) ↔
      Models.satisfies (⟨i₀, Restrict.restrict ρ.hom b⟩ : Structure Γ₀.signature (B Γ₀.signature))
        (Γ₀.stmts k) := by
  rw [ρ.stmts k]
  exact Formula.subst_satisfies ρ.hom along (Γ₀.stmts k).statement b

/-- The lifted statements are true of `b` exactly when the upper statements
are true of the restriction of `b`. -/
theorem Context.Refinement.holds_lift (along : Interpretation.Along ρ.hom i₀ i₁) (ks : Finset Γ₀.K)
    (b : B Γ₁.signature) :
    Holds (⟨i₁, b⟩ : Structure Γ₁.signature (B Γ₁.signature)) Γ₁.stmts (ks.map ρ.key) ↔
      Holds (⟨i₀, Restrict.restrict ρ.hom b⟩ : Structure Γ₀.signature (B Γ₀.signature))
        Γ₀.stmts ks := by
  constructor
  · intro h k hk
    exact (ρ.satisfies_lift along k b).mp (h _ (Finset.mem_map_of_mem _ hk))
  · intro h k hk
    obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_map.mp hk
    exact (ρ.satisfies_lift along k₀ b).mpr (h k₀ hk₀)

/-- Adequate at the upper level gives adequate at the lower level. -/
theorem Solution.AdequateAt.lift
    (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : Sol.AdequateAt P i₀) : (Sol.lift ρ).AdequateAt (P.lift ρ) i₁ := by
  intro r hr b hb
  obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_map.mp hr
  refine (ρ.satisfies_lift along r₀ b).mpr (h r₀ hr₀ _ ((ρ.holds_lift along _ b).mp ?_))
  rw [Finset.map_union]
  exact hb

/-- The image of a visible phenomenon of the environment is visible. -/
theorem Problem.envVisible_lift :
    P.envVisible.image ρ.hom.map ⊆ (P.lift ρ).envVisible := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (classOf_eq ρ.diagram P.machine p).trans (Finset.mem_filter.mp hp).2⟩

/-- Take a set of phenomena by class. For the fibre, each phenomenon of the
set is the image of a phenomenon of the upper set, or is new. -/
theorem Context.Refinement.filter_class_subset
    (M : Finset Γ₀.diagram.Dom) (c : Class → Prop) [DecidablePred c] :
    (Finset.univ.filter (fun q => c (Γ₁.diagram.classOf (ρ.diagram.fiber M) q)) : PhenSet Γ₁.signature) ⊆
      (Finset.univ.filter (fun p => c (Γ₀.diagram.classOf M p)) : PhenSet Γ₀.signature).image ρ.hom.map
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
    {b : B Γ₁.signature} (h : Sol.SpecFeasibleAt P i₀ (Restrict.restrict ρ.hom b)) :
    (Sol.lift ρ).SpecFeasibleAt (P.lift ρ) i₁ b := by
  obtain ⟨b₀, hb₀, hS⟩ := h
  refine ⟨Extend.extend ρ.hom ρ.diagram.phenomenon_inj b₀ b, ?_, ?_⟩
  · refine (Behavior.equiv _).symm (Behavior.agree_mono
      (ρ.filter_class_subset P.machine (· = .ev))
      (Extend.agree ρ.hom ρ.diagram.phenomenon_inj ((Behavior.equiv _).symm hb₀)
        ((Behavior.equiv _).refl b)))
  · refine (ρ.holds_lift along Sol.S _).mpr ?_
    rw [Extend.restrict_extend]
    exact hS

/-- If `S` excludes no behavior of the environment for the restriction of `b`,
the lifted `S` excludes none for `b`. -/
theorem Solution.ConservativeAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    {b : B Γ₁.signature} (h : Sol.ConservativeAt P i₀ (Restrict.restrict ρ.hom b)) :
    (Sol.lift ρ).ConservativeAt (P.lift ρ) i₁ b := by
  obtain ⟨b₀, hb₀, hS⟩ := h
  refine ⟨Extend.extend ρ.hom ρ.diagram.phenomenon_inj b₀ b, ?_, ?_⟩
  · refine (Behavior.equiv _).symm (Behavior.agree_mono
      (ρ.filter_class_subset P.machine (· ∈ envControls))
      (Extend.agree ρ.hom ρ.diagram.phenomenon_inj ((Behavior.equiv _).symm hb₀)
        ((Behavior.equiv _).refl b)))
  · rw [holds_union] at hS ⊢
    refine ⟨(ρ.holds_lift along P.W _).mpr ?_, (ρ.holds_lift along Sol.S _).mpr ?_⟩ <;>
      rw [Extend.restrict_extend]
    exacts [hS.1, hS.2]

/-- If the machine cannot make `W` false for the restriction of `b`, it cannot
make the lifted `W` false for `b`. -/
theorem Solution.EnvFeasibleAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    {b : B Γ₁.signature} (h : Sol.EnvFeasibleAt P i₀ (Restrict.restrict ρ.hom b)) :
    (Sol.lift ρ).EnvFeasibleAt (P.lift ρ) i₁ b := by
  intro b' hb' hS
  obtain ⟨b₀, hb₀, hW⟩ := h (Restrict.restrict ρ.hom b')
    ((Restrict.agree ρ.hom _ b b').mp
      (Behavior.agree_mono (Problem.envVisible_lift ρ) hb'))
    ((ρ.holds_lift along Sol.S b').mp hS)
  refine ⟨Extend.extend ρ.hom ρ.diagram.phenomenon_inj b₀ b', ?_, ?_⟩
  · refine (Behavior.equiv _).symm (Behavior.agree_mono
      (ρ.filter_class_subset P.machine (· ≠ .eh))
      (Extend.agree ρ.hom ρ.diagram.phenomenon_inj ((Behavior.equiv _).symm hb₀)
        ((Behavior.equiv _).refl b')))
  · refine (ρ.holds_lift along P.W _).mpr ?_
    rw [Extend.restrict_extend]
    exact hW

/-- Relative consistency at the upper level gives relative consistency at the lower level. -/
theorem Solution.RelativelyConsistentAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : Sol.RelativelyConsistentAt P i₀) : (Sol.lift ρ).RelativelyConsistentAt (P.lift ρ) i₁ := by
  intro b hW
  obtain ⟨hspec, henv⟩ := h _ ((ρ.holds_lift along P.W b).mp hW)
  exact ⟨hspec.lift ρ along, henv.lift ρ along⟩

/-- Not vacuous at the upper level gives not vacuous at the lower level. The
witness is an extension of the upper witness. -/
theorem Problem.NonVacuous.lift (h : P.NonVacuous (B := B Γ₀.signature)) :
    (P.lift ρ).NonVacuous (B := B Γ₁.signature) := by
  obtain ⟨⟨i, b⟩, hW, hR⟩ := h
  obtain ⟨base⟩ := Behavior.nonempty (Sig := Γ₁.signature) (Bx := B Γ₁.signature)
  have along := Interpretation.extend_along ρ.hom ρ.diagram.phenomenon_inj i
  refine ⟨⟨i.extend ρ.hom, Extend.extend ρ.hom ρ.diagram.phenomenon_inj b base⟩, ?_, ?_⟩
  · refine (ρ.holds_lift along P.W _).mpr ?_
    rw [Extend.restrict_extend]
    exact hW
  · intro hR'
    have := (ρ.holds_lift along P.R _).mp hR'
    rw [Extend.restrict_extend] at this
    exact hR this

end Transport

/-! ## From the lower level to the upper level

If the lifted solution solves the lifted problem, the solution solves the
problem. The rule `refine` uses this. -/

section Reflect
variable (ρ : Context.Refinement Γ₀ Γ₁)
variable {i₀ : Interpretation Γ₀.signature (B Γ₀.signature)}
variable {i₁ : Interpretation Γ₁.signature (B Γ₁.signature)}
variable {P : Problem Γ₀} {Sol : Solution Γ₀.K}

/-- The class of the image of a phenomenon, for the lifted problem. -/
theorem Problem.phenomenonClass_lift (p : Γ₀.signature.Phenomenon) :
    (P.lift ρ).phenomenonClass (ρ.hom.map p) = P.phenomenonClass p :=
  classOf_eq ρ.diagram P.machine p

theorem Solution.ScopeOK.of_lift (h : (Sol.lift ρ).ScopeOK (P.lift ρ)) : Sol.ScopeOK P := by
  intro k hk p hp
  have := h (ρ.key k) (Finset.mem_map_of_mem _ hk) (ρ.hom.map p) (by
    rw [ρ.stmts, Stmt.subst_scope]; exact Finset.mem_image_of_mem _ hp)
  rwa [Problem.phenomenonClass_lift] at this

variable [Extend B]

/-- The lifted statements are true of an extension of `b` exactly when the
upper statements are true of `b`. -/
theorem Context.Refinement.holds_extend (along : Interpretation.Along ρ.hom i₀ i₁)
    (ks : Finset Γ₀.K) (b : B Γ₀.signature) (base : B Γ₁.signature) :
    Holds (⟨i₁, Extend.extend ρ.hom ρ.diagram.phenomenon_inj b base⟩ :
        Structure Γ₁.signature (B Γ₁.signature)) Γ₁.stmts (ks.map ρ.key) ↔
      Holds (⟨i₀, b⟩ : Structure Γ₀.signature (B Γ₀.signature)) Γ₀.stmts ks := by
  rw [ρ.holds_lift along, Extend.restrict_extend]

theorem Solution.AdequateAt.of_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : (Sol.lift ρ).AdequateAt (P.lift ρ) i₁) : Sol.AdequateAt P i₀ := by
  intro r hr b hb
  obtain ⟨base⟩ := Behavior.nonempty (Sig := Γ₁.signature) (Bx := B Γ₁.signature)
  have := h (ρ.key r) (Finset.mem_map_of_mem _ hr)
    (Extend.extend ρ.hom ρ.diagram.phenomenon_inj b base) (by
      have := (ρ.holds_extend along (P.W ∪ Sol.S) b base).mpr hb
      rwa [Finset.map_union] at this)
  rwa [ρ.satisfies_lift along, Extend.restrict_extend] at this

theorem Solution.RelativelyConsistentAt.of_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : (Sol.lift ρ).RelativelyConsistentAt (P.lift ρ) i₁) : Sol.RelativelyConsistentAt P i₀ := by
  intro b hW
  obtain ⟨base⟩ := Behavior.nonempty (Sig := Γ₁.signature) (Bx := B Γ₁.signature)
  let b₁ := Extend.extend ρ.hom ρ.diagram.phenomenon_inj b base
  have hb₁ : Restrict.restrict ρ.hom b₁ = b := Extend.restrict_extend ..
  obtain ⟨⟨b', hb', hS⟩, henv⟩ := h b₁ ((ρ.holds_extend along P.W b base).mpr hW)
  constructor
  · refine ⟨Restrict.restrict ρ.hom b', ?_, (ρ.holds_lift along Sol.S b').mp hS⟩
    have := (Restrict.agree ρ.hom _ b₁ b').mp
      (Behavior.agree_mono (Problem.envVisible_lift ρ) hb')
    rwa [hb₁] at this
  · intro b₀' hb₀' hS₀
    obtain ⟨b'', hb'', hW''⟩ := henv (Extend.extend ρ.hom ρ.diagram.phenomenon_inj b₀' b₁)
      ((Behavior.equiv _).symm (Behavior.agree_mono (ρ.filter_class_subset P.machine (· = .ev))
        (Extend.agree ρ.hom ρ.diagram.phenomenon_inj (c := b₁)
          (by rw [hb₁]; exact (Behavior.equiv _).symm hb₀') ((Behavior.equiv _).refl b₁))))
      ((ρ.holds_extend along Sol.S b₀' b₁).mpr hS₀)
    refine ⟨Restrict.restrict ρ.hom b'', ?_, (ρ.holds_lift along P.W b'').mp hW''⟩
    have sub : P.notEnvHidden.image ρ.hom.map ⊆ (P.lift ρ).notEnvHidden := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := (Finset.mem_filter.mp hp).2
      rwa [Problem.phenomenonClass_lift]
    have := (Restrict.agree ρ.hom _ _ b'').mp (Behavior.agree_mono sub hb'')
    rwa [Extend.restrict_extend] at this

/-- If the lifted solution solves the lifted problem, the solution solves the
problem. -/
theorem Solution.SolvesAt.of_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : (Sol.lift ρ).SolvesAt (P.lift ρ) i₁) : Sol.SolvesAt P i₀ :=
  ⟨.of_lift ρ h.1, .of_lift ρ along h.2.1, .of_lift ρ along h.2.2⟩

end Reflect

/-! ## Claims -/

section Claims
variable (ρ : Context.Refinement Γ₀ Γ₁)

/-- An informal statement stays informal after substitution. -/
theorem Stmt.is_informal_subst {S S' : Signature} (f : S.Hom S') (s : Stmt S (F S)) :
    (s.subst f).is_informal_statement = s.is_informal_statement := by
  obtain ⟨_, φ⟩ := s
  cases φ with
  | atom a => cases a <;> rfl
  | _ => rfl

/-- A claim over `Γ₀`, as a claim over `Γ₁`: the same claim about the lifted
problem, the lifted solution and the lifted keys. -/
def Claim.lift : Claim Γ₀ -> Claim Γ₁
  | .adequate P S => .adequate (P.lift ρ) (S.lift ρ)
  | .relativelyConsistent P S => .relativelyConsistent (P.lift ρ) (S.lift ρ)
  | .envFeasible P S => .envFeasible (P.lift ρ) (S.lift ρ)
  | .specFeasible P S => .specFeasible (P.lift ρ) (S.lift ρ)
  | .conservative P S => .conservative (P.lift ρ) (S.lift ρ)
  | .reading P informal read isInformal scope =>
    .reading (P.lift ρ) (ρ.key informal) (ρ.key read)
      (by rw [ρ.stmts, Stmt.is_informal_subst]; exact isInformal)
      (by rw [ρ.stmts, ρ.stmts, Stmt.subst_scope, Stmt.subst_scope]
          exact Finset.image_subset_image scope)

/-- The problem of the lifted claim is the lifted problem. -/
theorem Claim.lift_problem (c : Claim Γ₀) :
    (c.lift ρ).problem = c.problem.lift ρ := by
  cases c <;> rfl

/-- A claim that is true at the upper level gives a lifted claim that is true
at the lower level. -/
theorem Claim.satisfies_lift [Extend B]
    {i₀ : Interpretation Γ₀.signature (B Γ₀.signature)}
    {i₁ : Interpretation Γ₁.signature (B Γ₁.signature)}
    (along : Interpretation.Along ρ.hom i₀ i₁) {c : Claim Γ₀}
    (h : Models.satisfies i₀ c) : Models.satisfies i₁ (c.lift ρ) := by
  cases c with
  | adequate P S => exact Solution.AdequateAt.lift ρ along h
  | relativelyConsistent P S => exact Solution.RelativelyConsistentAt.lift ρ along h
  | envFeasible P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  | specFeasible P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  | conservative P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  | reading P informal read _ _ =>
    exact fun b => (ρ.satisfies_lift along informal b).trans
      ((h _).trans (ρ.satisfies_lift along read b).symm)

end Claims

end
