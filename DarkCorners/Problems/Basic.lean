import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import DarkCorners.Core
import DarkCorners.Problems.Class
import DarkCorners.Problems.ContextDiagram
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

/-- Substitute phenomena in a statement: the same text, and each phenomenon
of the formula replaced by its image. -/
def Stmt.subst
  {Sig Sig' : Signature}
  {B F : Signature -> Type}
  [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
  (f : Sig.Hom Sig') (s : Stmt Sig (F Sig)): Stmt Sig' (F Sig') :=
  ⟨ s.text, s.statement.map (Statement.subst f) ⟩

/-- The scope after substitution is the image of the scope. -/
theorem Stmt.subst_scope
  {Sig Sig' : Signature}
  {B F : Signature -> Type}
  [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
  (f : Sig.Hom Sig') (s : Stmt Sig (F Sig)):
  (Scope.scope (s.subst f) : PhenSet Sig') = (Scope.scope s : PhenSet Sig).image f.map :=
  Formula.subst_scope f s.statement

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
variable (C : ContextDiagram) {A : Type} [Scope C.signature A] {K : Type} [DecidableEq K]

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
shows that the end-to-end claim is not empty: see `CompletedDevelopment`. -/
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

end

end
