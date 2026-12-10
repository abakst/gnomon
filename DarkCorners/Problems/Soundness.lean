import DarkCorners.Core
import DarkCorners.Problems.Basic

section
variable {Sig : Signature} {A B : Type}
variable [Scope Sig A] [Behavior Sig B] [Models B A]
variable (J : Justification (Problem Sig A)) [Justifies (B := Structure Sig B) (Stmt Sig A) J]

/-- In each behavior that satisfies the trusted statements of a development of
`P`, `P` is true: if the behavior satisfies `W` and `S`, it satisfies `R`. -/
theorem Development.sound

  {P : Problem Sig A}
  (D : Development Sig A J P)
  (m : Structure Sig B)
  (trust : List.Forall (Models.satisfies m) (D.trusted (B := B))):
  -- ---------------------------
  Models.satisfies m P

:= by induction D with
      | claim P _ _ adequate => exact Justifies.sound (T := Stmt Sig A) adequate m trust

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
  (D : Development Sig A J P)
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
  (D : Development Sig A J P)
  (h : ∀ t ∈ D.trusted (B := B), Valid (Structure Sig B) t):
  -- ----------------------------------------------
  P.Adequate (B := B)

:= by apply Problem.adequate_of_valid
      intro m
      apply D.sound
      exact List.forall_iff_forall_mem.mpr fun t ht => h t ht m trivial

end
