import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import DarkCorners.Core
import DarkCorners.Problems.Class
import DarkCorners.Problems.Context
import DarkCorners.Problems.Justification

open DarkCorners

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

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] (Γ : Context F) {K : Type} [DecidableEq K]

/-- A problem in a context. `W`, `S` and `R` are sets of keys of the table of
the context, so a statement is in a set one time. -/
structure Problem where
  /-- The name of the problem, for reports. -/
  name : String
  machine : Finset Γ.diagram.Dom
  W : Finset Γ.K
  R : Finset Γ.K
  W_scope :
    ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature), Γ.diagram.classOf machine p ∈ envReads
    := by decide
  R_scope :
    ∀ k ∈ R, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature), Γ.diagram.classOf machine p ∈ envReads
    := by decide

variable {Γ}

/-- The class of each phenomenon: computed from the context and the machine. -/
def Problem.phenomenonClass (P : Problem Γ) : Γ.signature.Phenomenon -> Class :=
  Γ.diagram.classOf P.machine

structure Solution (K : Type) where
  name : String
  S : Finset K

/-- Two problems are the same if their names, their machines and their sets
of keys are the same. -/
theorem Problem.ext_iff' (P Q : Problem Γ) :
    P = Q ↔ P.name = Q.name ∧ P.machine = Q.machine ∧ P.W = Q.W ∧ P.R = Q.R := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    cases P
    cases Q
    simp only at h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    rfl

/-- Lean can decide if two problems are the same. -/
instance : DecidableEq (Problem Γ) :=
  fun P Q => decidable_of_iff _ (Problem.ext_iff' P Q).symm

omit [DecidableEq K] in
theorem Solution.ext_iff' (S S' : Solution K) :
  S = S' ↔ S.name = S'.name ∧ S.S = S'.S := by
  constructor
  . rintro rfl
    exact ⟨ rfl, rfl ⟩
  . rintro ⟨ h₁, h₂ ⟩
    cases S
    cases S'
    simp only at h₁ h₂
    subst h₁ h₂
    rfl

instance : DecidableEq (Solution K) :=
  fun S T => decidable_of_iff _ (Solution.ext_iff' S T).symm

section variable {B : Type} [Behavior Γ.signature B] [Models B (F Γ.signature)]

/-- At the interpretation `i`: in each behavior, `W` and `S` give each
statement of `R`. -/
def Solution.AdequateAt (P : Problem Γ) (Sol : Solution Γ.K) (i : Interpretation Γ.signature B): Prop :=
  ∀ r ∈ P.R, ∀ b, Holds ⟨i, b⟩ Γ.stmts (P.W ∪ Sol.S) -> Models.satisfies ⟨i, b⟩ (Γ.stmts r)

/-- At each interpretation: in each behavior, `W` and `S` give each statement
of `R`. -/
def Solution.Adequate (P : Problem Γ) (Sol : Solution Γ.K): Prop :=
  ∀ i, Solution.AdequateAt P Sol i

/-- At the interpretation `i`, `W` and `S` can be true together. -/
def Solution.ConsistentAt (P : Problem Γ) (Sol : Solution Γ.K) (i : Interpretation Γ.signature B): Prop :=
  ∃ b, Holds ⟨i, b⟩ Γ.stmts (P.W ∪ Sol.S)

/-- W alone does not give R: the machine has something to do. -/
def Problem.NonVacuous (P : Problem Γ) : Prop :=
  ∃ m : Structure Γ.signature B, Holds m Γ.stmts P.W ∧ ¬ Holds m Γ.stmts P.R

def Problem.envControlled (P : Problem Γ) : PhenSet Γ.signature :=
  Finset.univ.filter (fun p => P.phenomenonClass p ∈ envControls)

/-- The phenomena that the environment controls and the machine sees. -/
def Problem.envVisible (P : Problem Γ) : PhenSet Γ.signature :=
  Finset.univ.filter (fun p => P.phenomenonClass p = .ev)

/-- All phenomena but those that the environment controls and hides. -/
def Problem.notEnvHidden (P : Problem Γ) : PhenSet Γ.signature :=
  Finset.univ.filter (fun p => P.phenomenonClass p ≠ .eh)

/-- `S` excludes no behavior of the environment: some behavior satisfies `W`
and `S`, and is equal to `b` in each phenomenon that the environment
controls. -/
def Solution.ConservativeAt (P : Problem Γ) (Sol : Solution Γ.K) (i : Interpretation Γ.signature B) (b : B) : Prop :=
  ∃ b', Behavior.agree P.envControlled b b'
      ∧ Holds (⟨ i, b' ⟩ : Structure Γ.signature B) Γ.stmts (P.W ∪ Sol.S)

/-- The machine can satisfy `S`: for the visible behavior of the environment
in `b`, some behavior of the machine satisfies `S`. -/
def Solution.SpecFeasibleAt (P : Problem Γ) (Sol : Solution Γ.K) (i : Interpretation Γ.signature B) (b : B) : Prop :=
  ∃ b', Behavior.agree P.envVisible b b'
      ∧ Holds (⟨ i, b' ⟩ : Structure Γ.signature B) Γ.stmts Sol.S

/-- The machine cannot make `W` false: for each behavior of the machine that
satisfies `S` with the visible behavior of the environment in `b`, the hidden
part of the environment can satisfy `W`. -/
def Solution.EnvFeasibleAt (P : Problem Γ) (Sol : Solution Γ.K) (i : Interpretation Γ.signature B) (b : B) : Prop :=
  ∀ b', Behavior.agree P.envVisible b b' ->
    Holds (⟨ i, b' ⟩ : Structure Γ.signature B) Γ.stmts Sol.S ->
      ∃ b'', Behavior.agree P.notEnvHidden b' b''
           ∧ Holds (⟨ i, b'' ⟩ : Structure Γ.signature B) Γ.stmts P.W

/-- A set that excludes no behavior of the environment is a set that the
machine can satisfy. -/
theorem Solution.ConservativeAt.specFeasible {P : Problem Γ} {Sol : Solution Γ.K}
    {i : Interpretation Γ.signature B} {b : B} (h : Sol.ConservativeAt P i b) :
    Sol.SpecFeasibleAt P i b := by
  obtain ⟨b', hb', hS⟩ := h
  refine ⟨b', Behavior.agree_mono (fun p hp => ?_) hb', hS.mono Finset.subset_union_right⟩
  have hv : P.phenomenonClass p = .ev := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; decide⟩

def Solution.ScopeOK (P : Problem Γ) (Sol : Solution Γ.K) : Prop :=
  ∀ k ∈ Sol.S, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
    P.phenomenonClass p ∈ envReads ∩ machineReads

/-- Lean can decide if a solution is in the scope of a problem. -/
instance (P : Problem Γ) (Sol : Solution Γ.K) : Decidable (Sol.ScopeOK P) := by
  unfold Solution.ScopeOK
  infer_instance

/-- Relative consistency of the reference model (Gunter, Gunter, Jackson,
Zave), at one interpretation of the informal statements:

    ∀ e_v. (∃ e_h s. W) ⇒ (∃ s. S) ∧ (∀ s. S ⇒ ∃ e_h. W)

The visible behavior of the environment stays. The hidden part of the
environment is selected again, because it can react to the machine. -/
def Solution.RelativelyConsistentAt (P : Problem Γ) (Sol : Solution Γ.K) (i : Interpretation Γ.signature B) : Prop :=
  ∀ b : B,
    Holds (⟨ i, b ⟩ : Structure Γ.signature B) Γ.stmts P.W ->
      Sol.SpecFeasibleAt P i b ∧ Sol.EnvFeasibleAt P i b

/-- A solution solves a problem at the interpretation `i`: it is in scope,
adequate and relatively consistent.

Consistency is not a part of this. One witness for the complete development
shows that the end-to-end claim is not empty: see `CompletedDevelopment`. -/
def Solution.SolvesAt (Sol : Solution Γ.K) (P : Problem Γ) (i : Interpretation Γ.signature B): Prop :=
    Sol.ScopeOK P
  ∧ Sol.AdequateAt P i
  ∧ Sol.RelativelyConsistentAt P i

def Problem.SolutionsAt (P : Problem Γ) (i : Interpretation Γ.signature B): Type := { s: Solution Γ.K // s.SolvesAt P i }

variable (Γ) in
structure AdequacyClaim where
  problem : Problem Γ
  solution : Solution Γ.K

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (AdequacyClaim Γ)
  | ⟨P, S⟩, ⟨P', S'⟩ =>
    if hP : P = P' then by
      subst hP
      exact if hS : S = S' then isTrue (hS ▸ rfl)
        else isFalse fun h => hS (AdequacyClaim.mk.inj h).2
    else isFalse fun h => hP (congrArg AdequacyClaim.problem h)

instance : Models (Structure Γ.signature B) (AdequacyClaim Γ) where
  satisfies := fun m a =>
    Holds m Γ.stmts (a.problem.W ∪ a.solution.S) -> Holds m Γ.stmts a.problem.R

end

end
