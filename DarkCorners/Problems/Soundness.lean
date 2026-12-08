import DarkCorners.Core
import DarkCorners.Problems.Basic

section variable {Sig : Signature} {A B : Type} (J : Justification (Statement Sig A)) [Scope Sig A] [Behavior Sig B] [Models B A]

/-- A development of `P` is a proof of the entailment of `P`. -/
theorem Development.sound {P : Problem Sig A J} (D : Development Sig A J P) :
    Problem.Adequate (B := B) Sig A J P := by
  induction D with
  | claim P _ _ adequate => exact adequate
  | expand HigherP LowerP Cut subproblem D₁ D₂ ih₁ ih₂ =>
    intro r hr
    unfold Problem.cut
    rw [List.append_assoc]
    simp
    apply Entails.cut (Structure Sig B) (M := HigherP.S)
    · exact ih₁ r hr
    · -- An entry of `HigherP.S` has the same statement as an entry of
      -- `LowerP.R`, and the justification has no effect on `satisfies`.
      intro e he
      have hmem : e.stmt ∈ LowerP.R.map (·.stmt) := Cut ▸ List.mem_map_of_mem he
      obtain ⟨r, hr, hre⟩ := List.mem_map.mp hmem
      intro b hb
      have := ih₂ r hr b hb
      simpa only [Models.satisfies, hre] using this
