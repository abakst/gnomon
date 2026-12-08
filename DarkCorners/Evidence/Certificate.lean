import DarkCorners.Core
import DarkCorners.Problems

class Certificate (A : outParam Type) (C : Type) where
  assumed : C → List (Formula A)
  proved : C → List (Formula A)
  complete : C → Bool
  describe : C → String

def Certificate.statement {A C : Type} [Certificate A C] (c : C): Formula A :=
    if complete c then
      .implies
        (.conj (assumed c))
        (.conj (proved c))
    else
      .tt

structure ByCertificate {A : Type} (C: Type) [Certificate A C] (φ : Formula A) where
  certificate : C
  complete : Certificate.complete certificate = true
  proved : φ ∈ Certificate.proved certificate

section variable {A B C : Type} [Scope Sig A] [Models B A] [Certificate A C]

theorem satisfies_foldl_and (b : B) (φ : Formula A) (Φ : List (Formula A)) :
    satisfies_formula b (List.foldl .and φ Φ) ↔
      satisfies_formula b φ ∧ ∀ ψ ∈ Φ, satisfies_formula b ψ := by
  induction Φ generalizing φ with
  | nil => simp
  | cons ψ Φ ih =>
    rw [List.foldl_cons, ih]
    simp [satisfies_formula, and_assoc]

theorem satisfies_conj (b : B) (Φ : List (Formula A)) :
    satisfies_formula b (Formula.conj Φ) ↔ ∀ φ ∈ Φ, satisfies_formula b φ := by
  match Φ with
  | [] => simp [Formula.conj, satisfies_formula]
  | [φ] => simp [Formula.conj]
  | φ :: ψ :: Φ' =>
    rw [Formula.conj, satisfies_foldl_and]
    · simp
    · simp

def ByCertificate.trusted (j : ByCertificate C φ) : Formula A :=
  .and
    (Certificate.statement j.certificate)
    (.conj ( Certificate.assumed j.certificate))

theorem Certificate.sound (j : ByCertificate C φ) : [j.trusted] ⊢[B] φ := by
  intros m hyp
  obtain ⟨impl, trusted⟩ : Models.satisfies m j.trusted := by exact hyp
  simp only [Certificate.statement, ByCertificate.complete, ite_true] at impl
  refine (satisfies_conj m _).mp (impl trusted) φ j.proved

instance : Justifies (ByCertificate C) where
  trusted := ByCertificate.trusted
  sound := Certificate.sound
