import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import DarkCorners.Core
import DarkCorners.Problems.Class
import DarkCorners.Problems.Context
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

section
variable (C : Context) {A : Type} [Scope C.signature A] {K : Type} [DecidableEq K]

/-- A problem over a table of statements. `W`, `S` and `R` are sets of keys of
the table, so a statement is in a set one time. -/
structure Problem (stmts : Table K (Stmt C.signature A)) where
  /-- The name of the problem, for reports. -/
  name : String
  machine : Finset C.Dom
  W : Finset K
  R : Finset K
  W_scope :
    ∀ k ∈ W, ∀ p ∈ (Scope.scope (stmts k) : PhenSet C.signature), C.classOf machine p ∈ envReads
    := by decide
  R_scope :
    ∀ k ∈ R, ∀ p ∈ (Scope.scope (stmts k) : PhenSet C.signature), C.classOf machine p ∈ envReads
    := by decide

variable {C} {stmts : Table K (Stmt C.signature A)}

omit [DecidableEq K] in
/-- The class of each phenomenon: computed from the context and the machine. -/
def Problem.phenomenonClass (P : Problem C stmts) : C.signature.Phenomenon -> Class :=
  C.classOf P.machine

structure Solution K where
  name : String
  S : Finset K

omit [DecidableEq K] in
/-- Two problems are the same if their names, their machines and their sets
of keys are the same. -/
theorem Problem.ext_iff' (P Q : Problem C stmts) :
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
instance : DecidableEq (Problem C stmts) :=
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

section variable {B : Type} [Behavior C.signature B] [Models B A]

/-- At the interpretation `i`: in each behavior, `W` and `S` give each
statement of `R`. -/
def Solution.AdequateAt (P : Problem C stmts) (Sol : Solution K) (i : Interpretation C.signature B): Prop :=
  ∀ r ∈ P.R, ∀ b, Holds ⟨i, b⟩ stmts (P.W ∪ Sol.S) -> Models.satisfies ⟨i, b⟩ (stmts r)

/-- At each interpretation: in each behavior, `W` and `S` give each statement
of `R`. -/
def Solution.Adequate (P : Problem C stmts) (Sol : Solution K): Prop :=
  ∀ i, Solution.AdequateAt P Sol i

/-- At the interpretation `i`, `W` and `S` can be true together. -/
def Solution.ConsistentAt (P : Problem C stmts) (Sol : Solution K) (i : Interpretation C.signature B): Prop :=
  ∃ b, Holds ⟨i, b⟩ stmts (P.W ∪ Sol.S)

/-- W alone does not give R: the machine has something to do. -/
def Problem.NonVacuous (P : Problem C stmts) : Prop :=
  ∃ m : Structure C.signature B, Holds m stmts P.W ∧ ¬ Holds m stmts P.R

def Problem.envControlled (P : Problem C stmts) : PhenSet C.signature :=
  Finset.univ.filter (fun p => P.phenomenonClass p ∈ envControls)

/-- The phenomena that the environment controls and the machine sees. -/
def Problem.envVisible (P : Problem C stmts) : PhenSet C.signature :=
  Finset.univ.filter (fun p => P.phenomenonClass p = .ev)

/-- All phenomena but those that the environment controls and hides. -/
def Problem.notEnvHidden (P : Problem C stmts) : PhenSet C.signature :=
  Finset.univ.filter (fun p => P.phenomenonClass p ≠ .eh)

/-- The machine can satisfy `S`: for the visible behavior of the environment
in `b`, some behavior of the machine satisfies `S`. -/
def Solution.SpecFeasibleAt (P : Problem C stmts) (Sol : Solution K) (i : Interpretation C.signature B) (b : B) : Prop :=
  ∃ b', Behavior.agree P.envVisible b b'
      ∧ Holds (⟨ i, b' ⟩ : Structure C.signature B) stmts Sol.S

/-- The machine cannot make `W` false: for each behavior of the machine that
satisfies `S` with the visible behavior of the environment in `b`, the hidden
part of the environment can satisfy `W`. -/
def Solution.EnvFeasibleAt (P : Problem C stmts) (Sol : Solution K) (i : Interpretation C.signature B) (b : B) : Prop :=
  ∀ b', Behavior.agree P.envVisible b b' ->
    Holds (⟨ i, b' ⟩ : Structure C.signature B) stmts Sol.S ->
      ∃ b'', Behavior.agree P.notEnvHidden b' b''
           ∧ Holds (⟨ i, b'' ⟩ : Structure C.signature B) stmts P.W

def Solution.ScopeOK (P : Problem C stmts) (Sol : Solution K) : Prop :=
  ∀ k ∈ Sol.S, ∀ p ∈ (Scope.scope (stmts k) : PhenSet C.signature),
    P.phenomenonClass p ∈ envReads ∩ machineReads

/-- Lean can decide if a solution is in the scope of a problem. -/
instance (P : Problem C stmts) (Sol : Solution K) : Decidable (Sol.ScopeOK P) := by
  unfold Solution.ScopeOK
  infer_instance

/-- Relative consistency of the reference model (Gunter, Gunter, Jackson,
Zave), at one interpretation of the informal statements:

    ∀ e_v. (∃ e_h s. W) ⇒ (∃ s. S) ∧ (∀ s. S ⇒ ∃ e_h. W)

The visible behavior of the environment stays. The hidden part of the
environment is selected again, because it can react to the machine. -/
def Solution.RealizableAt (P : Problem C stmts) (Sol : Solution K) (i : Interpretation C.signature B) : Prop :=
  ∀ b : B,
    Holds (⟨ i, b ⟩ : Structure C.signature B) stmts P.W ->
      Sol.SpecFeasibleAt P i b ∧ Sol.EnvFeasibleAt P i b

/-- A solution solves a problem at the interpretation `i`: it is in scope,
adequate and realizable.

Consistency is not a part of this. One witness for the complete development
shows that the end-to-end claim is not empty: see `CompletedDevelopment`. That
witness satisfies the statements of each problem of a `cut`, because each
problem has a subset of the statements of the result. -/
def Solution.SolvesAt (Sol : Solution K) (P : Problem C stmts) (i : Interpretation C.signature B): Prop :=
    Sol.ScopeOK P
  ∧ Sol.AdequateAt P i
  ∧ Sol.RealizableAt P i

def Problem.SolutionsAt (P : Problem C stmts) (i : Interpretation C.signature B): Type := { s: Solution K // s.SolvesAt P i }

structure AdequacyClaim (stmts : Table K (Stmt C.signature A)) where
  problem : Problem C stmts
  solution : Solution K

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (AdequacyClaim stmts)
  | ⟨P, S⟩, ⟨P', S'⟩ =>
    if hP : P = P' then by
      subst hP
      exact if hS : S = S' then isTrue (hS ▸ rfl)
        else isFalse fun h => hS (AdequacyClaim.mk.inj h).2
    else isFalse fun h => hP (congrArg AdequacyClaim.problem h)

instance : Models (Structure C.signature B) (AdequacyClaim stmts) where
  satisfies := fun m a =>
    Holds m stmts (a.problem.W ∪ a.solution.S) -> Holds m stmts a.problem.R

def Problem.Subproblem (P P' : Problem C stmts) :=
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
def Problem.cut (name : String) (H L : Problem C stmts) (inward : H.Subproblem L) :
    Problem C stmts where
  name := name
  W := H.W ∪ L.W
  R := H.R
  machine := L.machine
  W_scope := by
    intro k hk p hp
    rcases Finset.mem_union.mp hk with h | h
    · exact ((inward p).2.1 (H.W_scope k h p hp))
    · exact L.W_scope k h p hp
  R_scope := by
    intro k hk p hp
    exact ((inward p).2.1 (H.R_scope k hk p hp))

omit [DecidableEq K] in
/-- A problem with a smaller machine is a subproblem. -/
theorem Problem.subproblem_of_machine {H L : Problem C stmts} (h : L.machine ⊆ H.machine) :
    H.Subproblem L :=
  fun p => C.classOf_narrow h p

omit [DecidableEq K] in
/-- Each problem is a subproblem of itself. -/
theorem Problem.Subproblem.refl (P : Problem C stmts) : P.Subproblem P :=
  fun _ => ⟨id, id, id⟩

omit [DecidableEq K] in
/-- A subproblem of a subproblem is a subproblem. -/
theorem Problem.Subproblem.trans {P₁ P₂ P₃ : Problem C stmts}
    (h₁ : P₁.Subproblem P₂) (h₂ : P₂.Subproblem P₃) : P₁.Subproblem P₃ :=
  fun p => ⟨fun h => (h₂ p).1 ((h₁ p).1 h), fun h => (h₂ p).2.1 ((h₁ p).2.1 h),
    fun h => (h₁ p).2.2 ((h₂ p).2.2 h)⟩

/-- `result` refines `top`: it has the same requirements, it keeps the domain
knowledge of `top` (it can have more), and its boundary is that of `top` or
inside it. The specification can be different: `result` is a problem for a
different machine that gives the requirements of `top`. -/
structure Problem.Refines (result top : Problem C stmts) : Prop where
  requirements : result.R = top.R
  knowledge : top.W ⊆ result.W
  inward : top.Subproblem result

/-- The domain knowledge that `result` has and `top` does not have. A person
who accepts the domain knowledge of `top` must also accept these
statements. -/
def Problem.addedKnowledge (result top : Problem C stmts) : Finset K :=
  result.W \ top.W

end

end
