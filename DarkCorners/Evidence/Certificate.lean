import DarkCorners.Core
import DarkCorners.Problems

class Certificate (A : outParam Type) (C : Type) where
  assumed : C → List A
  proved : C → List A
  complete : C → Bool
  describe : C → String

def Certificate.statement {A C : Type} [Certificate (Formula A) C] (c : C): Formula A :=
    if complete c then
      .implies
        (.conj (assumed c))
        (.conj (proved c))
    else
      .tt

section variable {A B C : Type} [Scope Sig A] [Models B A] [Certificate (Formula A) C]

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

end

section variable {Sig : Signature} {A B C : Type} [Scope Sig A] [Behavior Sig B] [Models B A]
variable [Certificate (Formula (Statement Sig A)) C]

/-- Evidence for a problem from a tool. The problem agrees with the
certificate: `W` has each statement that the tool assumed, and the tool proved
each statement of `R`. -/
structure ByCertificate (C : Type) [Certificate (Formula (Statement Sig A)) C]
    (P : Problem Sig A) where
  certificate : C
  complete : Certificate.complete certificate = true
  assumed : ∀ a ∈ Certificate.assumed certificate, a ∈ P.W.map (·.statement)
  proved : ∀ r ∈ P.R, r.statement ∈ Certificate.proved certificate

/-- The result of the tool, as one statement: what the tool assumed gives what
it proved. -/
def Certificate.result (c : C) : Stmt Sig A where
  name := Certificate.describe c
  text := "The result of the tool: the statements that it assumed give the statements that it proved."
  statement := Certificate.statement c

/-- The evidence trusts only the result of the tool. The statements that the
tool assumed are in `W` of the problem. -/
def ByCertificate.trusted {P : Problem Sig A} (j : ByCertificate C P) : List (Stmt Sig A) :=
  [Certificate.result j.certificate]

theorem Certificate.sound
  {P : Problem Sig A}
  (j : ByCertificate C P)
  (m : Structure Sig B)
  (hyp : List.Forall (Models.satisfies m) j.trusted):
  ------------------------
  Models.satisfies m P := by
  intro hWS
  have hWS' := List.forall_iff_forall_mem.mp hWS
  have result : Models.satisfies m (Certificate.statement j.certificate) :=
    (List.forall_iff_forall_mem.mp hyp) (Certificate.result j.certificate)
      (List.mem_singleton.mpr rfl)
  simp only [Certificate.statement, j.complete, ite_true] at result
  have assumed : Models.satisfies m (Formula.conj (Certificate.assumed j.certificate)) := by
    refine (satisfies_conj m _).mpr fun a ha => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (j.assumed a ha)
    exact hWS' w (List.mem_append_left _ hw)
  have proved := (satisfies_conj m _).mp (result assumed)
  exact List.forall_iff_forall_mem.mpr fun r hr => proved r.statement (j.proved r hr)

instance : Justifies (B := Structure Sig B) (Stmt Sig A) (ByCertificate (Sig := Sig) (A := A) C) where
  trusted := ByCertificate.trusted
  sound := Certificate.sound

end
