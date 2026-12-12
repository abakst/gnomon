import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import DarkCorners.Core
import DarkCorners.Problems.Justification

open DarkCorners

section variable (Sig : Signature) (A : Type) [Scope Sig A]

/-- A statement: its text in natural language and its formula. A development
has its statements in a table (`DarkCorners.Table`). The key of a statement is
its identity and gives its name. A problem holds keys. -/
structure Stmt where
  text : String
  statement : Formula (Statement Sig A)

instance : Scope Sig (Stmt Sig A) where
  scope := fun s => Scope.scope s.statement

instance {B : Type} [Models B (Statement Sig A)] : Models B (Stmt Sig A) where
  satisfies := fun b s => Models.satisfies b s.statement

end

/-- `m` satisfies the value of each key of `ks`. -/
def Holds {M K X : Type} [Models M X] (m : M) (t : Table K X) (ks : Finset K) : Prop :=
  ∀ k ∈ ks, Models.satisfies m (t k)

section
variable {M K X : Type} [Models M X] [DecidableEq K] (m : M) (t : Table K X)

omit [DecidableEq K] in
theorem holds_empty : Holds m t ∅ ↔ True := by
  simp [Holds]

omit [DecidableEq K] in
theorem holds_singleton (k : K) : Holds m t {k} ↔ Models.satisfies m (t k) := by
  simp [Holds]

theorem holds_insert (k : K) (ks : Finset K) :
    Holds m t (insert k ks) ↔ Models.satisfies m (t k) ∧ Holds m t ks := by
  simp [Holds]

theorem holds_union (ks₁ ks₂ : Finset K) :
    Holds m t (ks₁ ∪ ks₂) ↔ Holds m t ks₁ ∧ Holds m t ks₂ := by
  simp [Holds, or_imp, forall_and]

omit [DecidableEq K] in
variable {m t} in
theorem Holds.mono {ks₁ ks₂ : Finset K} (h : ks₁ ⊆ ks₂) (holds : Holds m t ks₂) :
    Holds m t ks₁ :=
  fun k hk => holds k (h hk)

end

inductive Class where
  | eh   -- the environment controls it; hidden from the machine
  | ev   -- the environment controls it; the machine sees it
  | sv   -- the machine controls it; the environment sees it
  | sh   -- the machine controls it; hidden from the environment
  deriving DecidableEq

instance : Fintype Class :=
  ⟨ {.eh, .ev, .sh, .sv}, by intro c; cases c <;> decide ⟩

def envControls: Finset Class := { .eh, .ev }
def envReads: Finset Class := { .eh, .ev, .sv }
def machineControls: Finset Class := { .sh, .sv }
def machineReads: Finset Class := { .ev, .sh, .sv }

section
variable {Sig : Signature} {A : Type} [Scope Sig A] {K : Type} [DecidableEq K]

/-- A problem over a table of statements. `W`, `S` and `R` are sets of keys of
the table, so a statement is in a set one time. -/
structure Problem (stmts : Table K (Stmt Sig A)) where
  /-- The name of the problem, for reports. -/
  name : String
  W : Finset K
  R : Finset K
  S : Finset K

  phenomenonClass : Sig.Phenomenon -> Class
  W_scope :
    ∀ k ∈ W, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig), phenomenonClass p ∈ envReads
  R_scope :
    ∀ k ∈ R, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig), phenomenonClass p ∈ envReads
  S_scope :
    ∀ k ∈ S, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig),
      phenomenonClass p ∈ envReads ∩ machineReads

variable {stmts : Table K (Stmt Sig A)}

omit [DecidableEq K] in
/-- Two problems are the same if their names, their sets of keys and the
classes of their phenomena are the same. -/
theorem Problem.ext_iff' (P Q : Problem stmts) :
    P = Q ↔ P.name = Q.name ∧ P.W = Q.W ∧ P.R = Q.R ∧ P.S = Q.S ∧
      P.phenomenonClass = Q.phenomenonClass := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    cases P
    cases Q
    simp only at h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    rfl

/-- Lean can decide if two problems are the same. -/
instance : DecidableEq (Problem stmts) :=
  fun P Q => decidable_of_iff _ (Problem.ext_iff' P Q).symm

def Structure.satisfies_problem [Behavior Sig B] [Models B A] (m : Structure Sig B)
    (P : Problem stmts) : Prop :=
  Holds m stmts (P.W ∪ P.S) -> Holds m stmts P.R

instance [Behavior Sig B] [Models B A] : Models (Structure Sig B) (Problem stmts) where
  satisfies := Structure.satisfies_problem

section variable {B : Type} [Behavior Sig B] [Models B A]

/-- In each behavior, `W` and `S` give each statement of `R`. -/
def Problem.Adequate (P : Problem stmts): Prop :=
  ∀ r ∈ P.R, ∀ m : Structure Sig B, Holds m stmts (P.W ∪ P.S) -> Models.satisfies m (stmts r)

/-- W and S can be true together. -/
def Problem.Consistent (P : Problem stmts) : Prop :=
  ∃ m : Structure Sig B, Holds m stmts (P.W ∪ P.S)

/-- W alone does not give R: the machine has something to do. -/
def Problem.NonVacuous (P : Problem stmts) : Prop :=
  ∃ m : Structure Sig B, Holds m stmts P.W ∧ ¬ Holds m stmts P.R

def Problem.envControlled (P : Problem stmts) : PhenSet Sig :=
  Finset.univ.filter (fun p => P.phenomenonClass p ∈ envControls)

/-- The phenomena that the environment controls and the machine sees. -/
def Problem.envVisible (P : Problem stmts) : PhenSet Sig :=
  Finset.univ.filter (fun p => P.phenomenonClass p = .ev)

/-- All phenomena but those that the environment controls and hides. -/
def Problem.notEnvHidden (P : Problem stmts) : PhenSet Sig :=
  Finset.univ.filter (fun p => P.phenomenonClass p ≠ .eh)

/-- The machine can satisfy `S`: for the visible behavior of the environment
in `b`, some behavior of the machine satisfies `S`. -/
def Problem.SpecFeasibleAt (P : Problem stmts) (i : Interpretation Sig B) (b : B) : Prop :=
  ∃ b', Behavior.agree P.envVisible b b'
      ∧ Holds (⟨ i, b' ⟩ : Structure Sig B) stmts P.S

/-- The machine cannot make `W` false: for each behavior of the machine that
satisfies `S` with the visible behavior of the environment in `b`, the hidden
part of the environment can satisfy `W`. -/
def Problem.EnvFeasibleAt (P : Problem stmts) (i : Interpretation Sig B) (b : B) : Prop :=
  ∀ b', Behavior.agree P.envVisible b b' ->
    Holds (⟨ i, b' ⟩ : Structure Sig B) stmts P.S ->
      ∃ b'', Behavior.agree P.notEnvHidden b' b''
           ∧ Holds (⟨ i, b'' ⟩ : Structure Sig B) stmts P.W

/-- Relative consistency of the reference model (Gunter, Gunter, Jackson,
Zave), at one interpretation of the informal statements:

    ∀ e_v. (∃ e_h s. W) ⇒ (∃ s. S) ∧ (∀ s. S ⇒ ∃ e_h. W)

The visible behavior of the environment stays. The hidden part of the
environment is selected again, because it can react to the machine. -/
def Problem.RealizableAt (P : Problem stmts) (i : Interpretation Sig B) : Prop :=
  ∀ b : B,
    Holds (⟨ i, b ⟩ : Structure Sig B) stmts P.W ->
      P.SpecFeasibleAt i b ∧ P.EnvFeasibleAt i b

/-- The claim that a problem is realizable. It is true or false at an
interpretation of the informal statements. -/
structure RealizabilityClaim (stmts : Table K (Stmt Sig A)) where
  problem : Problem stmts

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (RealizabilityClaim stmts) :=
  fun c d => decidable_of_iff (c.problem = d.problem)
    ⟨fun h => by cases c; cases d; simp_all, fun h => h ▸ rfl⟩

instance : Models (Interpretation Sig B) (RealizabilityClaim stmts) where
  satisfies := fun i c => c.problem.RealizableAt i

def Problem.Subproblem (P P' : Problem stmts) :=
    ∀ p,
      (P.phenomenonClass p ∈ envControls -> P'.phenomenonClass p ∈ envControls)
    ∧ (P.phenomenonClass p ∈ envReads -> P'.phenomenonClass p ∈ envReads)
    ∧ (P'.phenomenonClass p ∈ machineReads -> P.phenomenonClass p ∈ machineReads)

/-- The end-to-end problem of a cut on the specification of `H`:

    H.W, Δ ⊢ H.R        L.W, L.S ⊢ Δ        (Δ = H.S = L.R)
    ──────────────────────────────────────────
              H.W ∪ L.W, L.S ⊢ H.R

`W` is a set, so a statement of the two levels is there one time.

It is stated at the boundary of the lower problem, because its specification
is the specification of the lower machine. The scope proofs need only that
what the environment reads at `H`, it still reads at `L`. -/
def Problem.cut (name : String) (H L : Problem stmts) (inward : H.Subproblem L) :
    Problem stmts where
  name := name
  W := H.W ∪ L.W
  R := H.R
  S := L.S
  phenomenonClass := L.phenomenonClass
  W_scope := by
    intro k hk p hp
    rcases Finset.mem_union.mp hk with h | h
    · exact ((inward p).2.1 (H.W_scope k h p hp))
    · exact L.W_scope k h p hp
  R_scope := by
    intro k hk p hp
    exact ((inward p).2.1 (H.R_scope k hk p hp))
  S_scope := L.S_scope

variable (B) in
/-- A development of a problem, over behaviors of the type `B`. -/
inductive Development (Jₚ : Justification (Problem stmts))
    (Jᵣ : Justification (RealizabilityClaim stmts)) : Problem stmts -> Type where
  | claim
    (P : Problem stmts)
    (nonvacuous : P.NonVacuous (B := B))
    (consistent : P.Consistent (B := B))
    (realizable : Jᵣ ⟨P⟩)
    (adequate : Jₚ P) : Development Jₚ Jᵣ P
  | expand
    (name : String)
    (P₁ P₂ : Problem stmts)
    -- P₁.W, Δ ⊢ P₁.R
    -- P₂.W, P₂.S ⊢ Δ
    (Cut : P₁.S = P₂.R)
    (subproblem : P₁.Subproblem P₂)
    (D₁ : Development Jₚ Jᵣ P₁)
    (D₂ : Development Jₚ Jᵣ P₂): Development Jₚ Jᵣ (Problem.cut name P₁ P₂ subproblem)

section
variable {Jₚ : Justification (Problem stmts)} {Jᵣ : Justification (RealizabilityClaim stmts)}

/-- The problems at the leaves of a development: those that have a claim. -/
def Development.leaves {P : Problem stmts} (d : Development B Jₚ Jᵣ P) : List (Problem stmts) :=
  match d with
  | Development.claim P _ _ _ _ => [P]
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.leaves ++ d₂.leaves

/-- The items of the type `T` that the evidence for adequacy trusts. With
proofs in Lean only, the set is empty. -/
def Development.trusted (T : Type) [DecidableEq T] [Models (Structure Sig B) T]
    [Justifies (B := Structure Sig B) T Jₚ] {P : Problem stmts}
    (d : Development B Jₚ Jᵣ P) : Finset T :=
  match d with
  | Development.claim _ _ _ _ adequate =>
    Justifies.trusted (B := Structure Sig B) (T := T) adequate
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trusted T ∪ d₂.trusted T

/-- The realizability claims that the evidence for realizability trusts. With
proofs in Lean only, the set is empty. -/
def Development.trustedRealizable {P : Problem stmts}
    [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]
    (d : Development B Jₚ Jᵣ P) : Finset (RealizabilityClaim stmts) :=
  match d with
  | Development.claim _ _ _ realizable _ =>
    Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim stmts) realizable
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trustedRealizable ∪ d₂.trustedRealizable

end

end

end
