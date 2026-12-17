import DarkCorners.Core
import DarkCorners.Problems.Development

open DarkCorners

section
variable {Sig : Signature} {A B : Type} {K : Type} [DecidableEq K]
variable [Scope Sig A] [Behavior Sig B] [Models B A]
variable {stmts : Table K (Stmt Sig A)}
variable (T : Type) [DecidableEq T] [Models (Structure Sig B) T]
variable {Jₚ : Justification (AdequacyClaim stmts)} [Justifies (B := Structure Sig B) T Jₚ]
variable {Jᵣ : Justification (RealizabilityClaim stmts)}

/-- In each behavior that satisfies the trusted items of a development of
`P` with the solution `S`, the solution is true: if the behavior satisfies `W`
and `S`, it satisfies `R`. -/
theorem Development.sound

  {top P : Problem stmts} {S : Solution K}
  (D : Development B Jₚ Jᵣ top P S)
  (m : Structure Sig B)
  (trust : ∀ t ∈ D.trusted T, Models.satisfies m t):
  -- ---------------------------
  Models.satisfies m (⟨P, S⟩ : AdequacyClaim stmts)

:= by induction D with
      | claim P S _ _ _ adequate => exact Justifies.sound (T := T) adequate m trust

      | @expand top top₂ name HigherP LowerP S₁ S₂ Cut subproblem D₁ D₂ ih₁ ih₂ =>
        -- Each trusted item holds, so both levels hold in `m`.
        -- Then `H.W, L.W, S₂` give `L.R = S₁` by the lower level, and `H.W, S₁`
        -- give `H.R` by the higher level.
        have hH : Holds m stmts (HigherP.W ∪ S₁.S) → Holds m stmts HigherP.R :=
          ih₁ fun t ht => trust t (Finset.mem_union_left _ ht)
        have hL : Holds m stmts (LowerP.W ∪ S₂.S) → Holds m stmts LowerP.R :=
          ih₂ fun t ht => trust t (Finset.mem_union_right _ ht)
        change Holds m stmts ((HigherP.W ∪ LowerP.W) ∪ S₂.S) → Holds m stmts HigherP.R
        intro hWS
        rw [holds_union, holds_union] at hWS
        apply hH
        rw [holds_union, Cut]
        exact ⟨hWS.1.1, hL ((holds_union _ _ _ _).mpr ⟨hWS.1.2, hWS.2⟩)⟩

omit [DecidableEq T] [Models (Structure Sig B) T] [Justifies (B := Structure Sig B) T Jₚ] in
/-- The problem that a development proves refines the problem at which it
starts: the same requirements, the domain knowledge of the start and more,
and a boundary that is the same or inside. -/
theorem Development.refines

  {top P : Problem stmts} {S : Solution K}
  (D : Development B Jₚ Jᵣ top P S):
  -- ---------------------------
  P.Refines top

:= by induction D with
      | claim P _ _ _ _ _ => exact ⟨rfl, Finset.Subset.refl _, Problem.Subproblem.refl P⟩

      | @expand top top₂ name HigherP LowerP S₁ S₂ Cut subproblem D₁ D₂ ih₁ ih₂ =>
        exact ⟨ih₁.requirements,
          ih₁.knowledge.trans Finset.subset_union_left,
          ih₁.inward.trans subproblem⟩

/-- A solution that is true in each behavior is adequate. -/
theorem Solution.adequate_of_valid

  {P : Problem stmts}
  (S : Solution K)
  (h : ∀ m : Structure Sig B, Models.satisfies m (⟨P, S⟩ : AdequacyClaim stmts)):
  -- ----------------------------
  S.Adequate (B := B) P

:= fun i r hr b hyps => h ⟨i, b⟩ hyps r hr

/-- With no trust, a development proves that its problem is adequate. -/
theorem Development.no_trust_is_adequacy

  {top P : Problem stmts} {S : Solution K}
  (D : Development B Jₚ Jᵣ top P S)
  (h : D.trusted T = ∅):
  -- ----------------------------
  S.Adequate (B := B) P

:= by apply Solution.adequate_of_valid
      intro m
      apply D.sound T
      rw [h]
      simp

/-- Trust is exactly the gap: if each trusted item is true in each behavior,
the problem is adequate. -/
theorem Development.discharge_trust

  {top P : Problem stmts} {S : Solution K}
  (D : Development B Jₚ Jᵣ top P S)
  (h : ∀ t ∈ D.trusted T, ∀ m : Structure Sig B, Models.satisfies m t):
  -- ----------------------------------------------
  S.Adequate (B := B) P

:= by apply Solution.adequate_of_valid
      intro m
      apply D.sound T
      exact fun t ht => h t ht m

end

section

/-! ## Realizability

The trust is for each interpretation of the informal statements, as the trust
for adequacy is for each behavior. -/

variable {Sig : Signature} {A B : Type} {K : Type} [DecidableEq K]
variable [Scope Sig A] [Behavior Sig B] [Models B A]
variable {stmts : Table K (Stmt Sig A)}
variable {Jₚ : Justification (AdequacyClaim stmts)}
variable {Jᵣ : Justification (RealizabilityClaim stmts)}
variable [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]

/-- At each interpretation at which the trusted realizability claims are true,
each leaf of a development is realizable. -/
theorem Development.leaves_realizable

  {top P : Problem stmts} {S : Solution K}
  (D : Development B Jₚ Jᵣ top P S)
  (i : Interpretation Sig B)
  (trust : ∀ c ∈ D.trustedRealizable, Models.satisfies i c):
  -- ---------------------------
  ∀ c ∈ D.leafClaims, c.solution.RealizableAt c.problem i

:= by induction D with
      | claim P S _ _ realizable _ =>
        intro L hL
        rw [List.mem_singleton.mp hL]
        exact Justifies.sound (T := RealizabilityClaim stmts) realizable i trust

      | @expand top top₂ name HigherP LowerP S₁ S₂ Cut subproblem D₁ D₂ ih₁ ih₂ =>
        intro L hL
        rcases List.mem_append.mp hL with h | h
        · exact ih₁ (fun c hc => trust c (Finset.mem_union_left _ hc)) L h
        · exact ih₂ (fun c hc => trust c (Finset.mem_union_right _ hc)) L h

/-- With no trust, each leaf is realizable at each interpretation. -/
theorem Development.no_trust_is_realizability

  {top P : Problem stmts} {S : Solution K}
  (D : Development B Jₚ Jᵣ top P S)
  (h : D.trustedRealizable = ∅):
  -- ----------------------------
  ∀ i : Interpretation Sig B, ∀ c ∈ D.leafClaims, c.solution.RealizableAt c.problem i

:= by intro i
      apply D.leaves_realizable
      rw [h]
      simp

/-- The first part of realizability goes through the cut: the machine of the
problem of a development can satisfy its specification. The specification and
the classes of a cut are those of the lower problem.

The second part does not go through the cut in general. The domain knowledge
of two levels can be about the same hidden phenomena, and then each level
alone does not say that the two can be true together. -/
theorem Development.spec_feasible

  {top P : Problem stmts} {S : Solution K}
  (D : Development B Jₚ Jᵣ top P S)
  (i : Interpretation Sig B)
  (trust : ∀ c ∈ D.trustedRealizable, Models.satisfies i c)
  (b : B)
  (hW : Holds (⟨i, b⟩ : Structure Sig B) stmts P.W):
  -- ---------------------------
  S.SpecFeasibleAt P i b

:= by induction D with
      | claim P S _ _ realizable _ =>
        exact (Justifies.sound (T := RealizabilityClaim stmts) realizable i trust b hW).1

      | @expand top top₂ name HigherP LowerP S₁ S₂ Cut subproblem D₁ D₂ ih₁ ih₂ =>
        exact ih₂ (fun c hc => trust c (Finset.mem_union_right _ hc))
          (hW.mono (Finset.subset_union_right (s₁ := HigherP.W)))

end
