import DarkCorners.Core
import DarkCorners.Problems.Basic

section
variable {Sig : Signature} {A B : Type}
variable [Scope Sig A] [Behavior Sig B] [Models B A]
variable {Jₚ : Justification (Problem Sig A)} [Justifies (B := Structure Sig B) (Stmt Sig A) Jₚ]
variable {Jᵣ : Justification (RealizabilityClaim Sig A)}

/-- In each behavior that satisfies the trusted statements of a development of
`P`, `P` is true: if the behavior satisfies `W` and `S`, it satisfies `R`. -/
theorem Development.sound

  {P : Problem Sig A}
  (D : Development Sig A (B := B) Jₚ Jᵣ P)
  (m : Structure Sig B)
  (trust : List.Forall (Models.satisfies m) (D.trusted (B := B))):
  -- ---------------------------
  Models.satisfies m P

:= by induction D with
      | claim P _ _ _ adequate => exact Justifies.sound (T := Stmt Sig A) adequate m trust

      | expand HigherP LowerP Cut subproblem D₁ D₂ ih₁ ih₂ =>
        -- Each trusted statement holds, so both `HigherP` and `LowerP` hold in `m`.
        -- Then `H.W, L.W, L.S` give `L.R = H.S` by `LowerP`, and `H.W, H.S` give
        -- `H.R` by `HigherP`.
        change List.Forall (Models.satisfies m) (D₁.trusted (B := B) ++ D₂.trusted (B := B)) at trust
        rw [List.forall_iff_forall_mem] at trust
        have hH := ih₁ (List.forall_iff_forall_mem.mpr fun x hx => trust x (List.mem_append_left _ hx))
        have hL := ih₂ (List.forall_iff_forall_mem.mpr fun x hx => trust x (List.mem_append_right _ hx))
        change List.Forall (Models.satisfies m) ((HigherP.W ++ LowerP.W) ++ LowerP.S) →
          List.Forall (Models.satisfies m) HigherP.R
        change List.Forall (Models.satisfies m) (HigherP.W ++ HigherP.S) →
          List.Forall (Models.satisfies m) HigherP.R at hH
        change List.Forall (Models.satisfies m) (LowerP.W ++ LowerP.S) →
          List.Forall (Models.satisfies m) LowerP.R at hL
        simp only [List.forall_iff_forall_mem, List.mem_append] at hH hL ⊢
        intro hWS
        apply hH
        rintro x (hx | hx)
        · exact hWS x (Or.inl (Or.inl hx))
        · rw [Cut] at hx
          exact hL (fun y hy => hy.elim (fun h => hWS y (Or.inl (Or.inr h)))
            (fun h => hWS y (Or.inr h))) x hx

/-- A problem that is true in each behavior is adequate. -/
theorem Problem.adequate_of_valid

  (P : Problem Sig A)
  (h : ∀ m : Structure Sig B, Models.satisfies m P):
  -- ----------------------------
  P.Adequate (B := B)

:= fun r hr m hyps => List.forall_iff_forall_mem.mp (h m hyps) r hr

/-- With no trust, a development proves that its problem is adequate. -/
theorem Development.no_trust_is_adequacy

  (P : Problem Sig A)
  (D : Development Sig A (B := B) Jₚ Jᵣ P)
  (h : D.trusted (B := B) = []):
  -- ----------------------------
  P.Adequate (B := B)

:= by apply Problem.adequate_of_valid
      intro m
      apply D.sound
      rw [h]
      trivial

/-- Trust is exactly the gap: if each trusted statement gets a proof, the
problem is adequate. -/
theorem Development.discharge_trust

  (P : Problem Sig A)
  (D : Development Sig A (B := B) Jₚ Jᵣ P)
  (h : ∀ t ∈ D.trusted (B := B), Valid (Structure Sig B) t):
  -- ----------------------------------------------
  P.Adequate (B := B)

:= by apply Problem.adequate_of_valid
      intro m
      apply D.sound
      exact List.forall_iff_forall_mem.mpr fun t ht => h t ht m trivial

end

section

/-! ## Realizability

The trust is for each interpretation of the informal statements, as the trust
for adequacy is for each behavior. -/

variable {Sig : Signature} {A B : Type}
variable [Scope Sig A] [Behavior Sig B] [Models B A]
variable {Jₚ : Justification (Problem Sig A)}
variable {Jᵣ : Justification (RealizabilityClaim Sig A)}
variable [Justifies (B := Interpretation Sig B) (RealizabilityClaim Sig A) Jᵣ]

/-- At each interpretation at which the trusted realizability claims are true,
each leaf of a development is realizable. -/
theorem Development.leaves_realizable

  {P : Problem Sig A}
  (D : Development Sig A (B := B) Jₚ Jᵣ P)
  (i : Interpretation Sig B)
  (trust : List.Forall (Models.satisfies i) D.trustedRealizable):
  -- ---------------------------
  ∀ L ∈ D.leaves, Problem.RealizableAt Sig A L i

:= by induction D with
      | claim P _ _ realizable _ =>
        intro L hL
        rw [List.mem_singleton.mp hL]
        exact Justifies.sound (T := RealizabilityClaim Sig A) realizable i trust

      | expand HigherP LowerP Cut subproblem D₁ D₂ ih₁ ih₂ =>
        change List.Forall (Models.satisfies i)
          (D₁.trustedRealizable ++ D₂.trustedRealizable) at trust
        rw [List.forall_iff_forall_mem] at trust
        intro L hL
        rcases List.mem_append.mp hL with h | h
        · exact ih₁ (List.forall_iff_forall_mem.mpr fun x hx =>
            trust x (List.mem_append_left _ hx)) L h
        · exact ih₂ (List.forall_iff_forall_mem.mpr fun x hx =>
            trust x (List.mem_append_right _ hx)) L h

/-- With no trust, each leaf is realizable at each interpretation. -/
theorem Development.no_trust_is_realizability

  {P : Problem Sig A}
  (D : Development Sig A (B := B) Jₚ Jᵣ P)
  (h : D.trustedRealizable = []):
  -- ----------------------------
  ∀ i : Interpretation Sig B, ∀ L ∈ D.leaves, Problem.RealizableAt Sig A L i

:= by intro i
      apply D.leaves_realizable
      rw [h]
      trivial

/-- The first part of realizability goes through the cut: the machine of the
problem of a development can satisfy its specification. The specification and
the classes of a cut are those of the lower problem.

The second part does not go through the cut in general. The domain knowledge
of two levels can be about the same hidden phenomena, and then each level
alone does not say that the two can be true together. -/
theorem Development.spec_feasible

  {P : Problem Sig A}
  (D : Development Sig A (B := B) Jₚ Jᵣ P)
  (i : Interpretation Sig B)
  (trust : List.Forall (Models.satisfies i) D.trustedRealizable)
  (b : B)
  (hW : List.Forall (Models.satisfies (⟨i, b⟩ : Structure Sig B)) P.W):
  -- ---------------------------
  Problem.SpecFeasibleAt Sig A P i b

:= by induction D with
      | claim P _ _ realizable _ =>
        exact (Justifies.sound (T := RealizabilityClaim Sig A) realizable i trust b hW).1

      | expand HigherP LowerP Cut subproblem D₁ D₂ ih₁ ih₂ =>
        change List.Forall (Models.satisfies i)
          (D₁.trustedRealizable ++ D₂.trustedRealizable) at trust
        rw [List.forall_iff_forall_mem] at trust
        change List.Forall (Models.satisfies (⟨i, b⟩ : Structure Sig B))
          (HigherP.W ++ LowerP.W) at hW
        rw [List.forall_iff_forall_mem] at hW
        exact ih₂
          (List.forall_iff_forall_mem.mpr fun x hx => trust x (List.mem_append_right _ hx))
          (List.forall_iff_forall_mem.mpr fun x hx => hW x (List.mem_append_right _ hx))

end
