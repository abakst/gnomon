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

  phenomenonClass : Sig.Phenomenon -> Class
  W_scope :
    ∀ k ∈ W, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig), phenomenonClass p ∈ envReads
  R_scope :
    ∀ k ∈ R, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig), phenomenonClass p ∈ envReads

structure Solution (P : Problem (stmts : Table K (Stmt Sig A))) where
  name : String
  S : Finset K
  specification_scope :
    ∀ k ∈ S, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig),
      P.phenomenonClass p ∈ envReads ∩ machineReads

variable {stmts : Table K (Stmt Sig A)}

omit [DecidableEq K] in
/-- Two problems are the same if their names, their sets of keys and the
classes of their phenomena are the same. -/
theorem Problem.ext_iff' (P Q : Problem stmts) :
    P = Q ↔ P.name = Q.name ∧ P.W = Q.W ∧ P.R = Q.R ∧
      P.phenomenonClass = Q.phenomenonClass := by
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
instance : DecidableEq (Problem stmts) :=
  fun P Q => decidable_of_iff _ (Problem.ext_iff' P Q).symm

omit [DecidableEq K] in
theorem Solution.ext_iff' {P : Problem stmts} (S S' : Solution P) :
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

instance {P : Problem stmts} : DecidableEq (Solution P) :=
  fun S T => decidable_of_iff _ (Solution.ext_iff' S T).symm

def Structure.satisfies_solution {P : Problem stmts} [Behavior Sig B] [Models B A] (m : Structure Sig B)
    (S : Solution P) : Prop :=
  Holds m stmts (P.W ∪ S.S) -> Holds m stmts P.R

instance {P : Problem stmts} [Behavior Sig B] [Models B A] : Models (Structure Sig B) (Solution P) where
  satisfies := Structure.satisfies_solution

section variable {B : Type} [Behavior Sig B] [Models B A]

/-- In each behavior, `W` and `S` give each statement of `R`. -/
def Solution.Adequate {P : Problem stmts}  (Sol : Solution P): Prop :=
  ∀ r ∈ P.R, ∀ m : Structure Sig B, Holds m stmts (P.W ∪ Sol.S) -> Models.satisfies m (stmts r)

/-- W and S can be true together. -/
def Solution.Consistent {P : Problem stmts} (Sol : Solution P) : Prop :=
  ∃ m : Structure Sig B, Holds m stmts (P.W ∪ Sol.S)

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
def Solution.SpecFeasibleAt {P : Problem stmts} (Sol : Solution P) (i : Interpretation Sig B) (b : B) : Prop :=
  ∃ b', Behavior.agree P.envVisible b b'
      ∧ Holds (⟨ i, b' ⟩ : Structure Sig B) stmts Sol.S

/-- The machine cannot make `W` false: for each behavior of the machine that
satisfies `S` with the visible behavior of the environment in `b`, the hidden
part of the environment can satisfy `W`. -/
def Solution.EnvFeasibleAt {P : Problem stmts} (Sol : Solution P) (i : Interpretation Sig B) (b : B) : Prop :=
  ∀ b', Behavior.agree P.envVisible b b' ->
    Holds (⟨ i, b' ⟩ : Structure Sig B) stmts Sol.S ->
      ∃ b'', Behavior.agree P.notEnvHidden b' b''
           ∧ Holds (⟨ i, b'' ⟩ : Structure Sig B) stmts P.W

/-- Relative consistency of the reference model (Gunter, Gunter, Jackson,
Zave), at one interpretation of the informal statements:

    ∀ e_v. (∃ e_h s. W) ⇒ (∃ s. S) ∧ (∀ s. S ⇒ ∃ e_h. W)

The visible behavior of the environment stays. The hidden part of the
environment is selected again, because it can react to the machine. -/
def Solution.RealizableAt {P : Problem stmts} (Sol : Solution P) (i : Interpretation Sig B) : Prop :=
  ∀ b : B,
    Holds (⟨ i, b ⟩ : Structure Sig B) stmts P.W ->
      Sol.SpecFeasibleAt i b ∧ Sol.EnvFeasibleAt i b

structure AdequacyClaim (stmts : Table K (Stmt Sig A)) where
  problem : Problem stmts
  solution : Solution problem

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (AdequacyClaim stmts)
  | ⟨P, S⟩, ⟨P', S'⟩ =>
    if hP : P = P' then by
      subst hP
      exact if hS : S = S' then isTrue (hS ▸ rfl)
        else isFalse fun h => hS (eq_of_heq (AdequacyClaim.mk.inj h).2)
    else isFalse fun h => hP (congrArg AdequacyClaim.problem h)

instance : Models (Structure Sig B) (AdequacyClaim stmts) where
  satisfies := fun m a => Structure.satisfies_solution m a.solution

/-- The claim that a problem is realizable. It is true or false at an
interpretation of the informal statements. -/
structure RealizabilityClaim (stmts : Table K (Stmt Sig A)) where
  problem : Problem stmts
  solution : Solution problem

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (RealizabilityClaim stmts)
  | ⟨P, S⟩, ⟨P', S'⟩ =>
    if hP : P = P' then by
      subst hP
      exact if hS : S = S' then isTrue (hS ▸ rfl)
        else isFalse fun h => hS (eq_of_heq (RealizabilityClaim.mk.inj h).2)
    else isFalse fun h => hP (congrArg RealizabilityClaim.problem h)

instance : Models (Interpretation Sig B) (RealizabilityClaim stmts) where
  satisfies := fun i c => c.solution.RealizableAt i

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
  phenomenonClass := L.phenomenonClass
  W_scope := by
    intro k hk p hp
    rcases Finset.mem_union.mp hk with h | h
    · exact ((inward p).2.1 (H.W_scope k h p hp))
    · exact L.W_scope k h p hp
  R_scope := by
    intro k hk p hp
    exact ((inward p).2.1 (H.R_scope k hk p hp))

/-- The solution of the lower problem of a cut is a solution of the cut: the
cut has the classes of the lower problem, so the scope is the same. -/
def Solution.cut (name : String) {H L : Problem stmts} (inward : H.Subproblem L)
    (S : Solution L) : Solution (Problem.cut name H L inward) where
  name := S.name
  S := S.S
  specification_scope := S.specification_scope

omit [DecidableEq K] in
/-- Each problem is a subproblem of itself. -/
theorem Problem.Subproblem.refl (P : Problem stmts) : P.Subproblem P :=
  fun _ => ⟨id, id, id⟩

omit [DecidableEq K] in
/-- A subproblem of a subproblem is a subproblem. -/
theorem Problem.Subproblem.trans {P₁ P₂ P₃ : Problem stmts}
    (h₁ : P₁.Subproblem P₂) (h₂ : P₂.Subproblem P₃) : P₁.Subproblem P₃ :=
  fun p => ⟨fun h => (h₂ p).1 ((h₁ p).1 h), fun h => (h₂ p).2.1 ((h₁ p).2.1 h),
    fun h => (h₁ p).2.2 ((h₂ p).2.2 h)⟩

/-- `result` refines `top`: it has the same requirements, it keeps the domain
knowledge of `top` (it can have more), and its boundary is that of `top` or
inside it. The specification can be different: `result` is a problem for a
different machine that gives the requirements of `top`. -/
structure Problem.Refines (result top : Problem stmts) : Prop where
  requirements : result.R = top.R
  knowledge : top.W ⊆ result.W
  inward : top.Subproblem result

/-- The domain knowledge that `result` has and `top` does not have. A person
who accepts the domain knowledge of `top` must also accept these
statements. -/
def Problem.addedKnowledge (result top : Problem stmts) : Finset K :=
  result.W \ top.W

variable (B) in
/-- A development, over behaviors of the type `B`. It has two problems:

- `top`: the problem at which the development starts;
- `result`: the problem that the development proves.

`result` refines `top` (`Development.refines`): the same requirements, with
the specification of the lowest level and the domain knowledge of all
levels. -/
inductive Development {stmts : Table K (Stmt Sig A)}
    (Jₚ : Justification (AdequacyClaim stmts))
    (Jᵣ : Justification (RealizabilityClaim stmts)) :
    (top result : Problem stmts) -> Solution result -> Type where
  /-- A problem with evidence. -/
  | claim
    (P : Problem stmts)
    (S : Solution P)
    (nonvacuous : P.NonVacuous (B := B))
    (consistent : S.Consistent (B := B))
    (realizable : Jᵣ ⟨P, S⟩)
    (adequate : Jₚ ⟨P, S⟩) : Development Jₚ Jᵣ P P S
  /-- A cut. The development starts where its higher part starts. The start
  of the lower part, `top₂`, is an intermediate problem. -/
  | expand
    {top top₂ : Problem stmts}
    (name : String)
    (P₁ P₂ : Problem stmts)
    {S₁ : Solution P₁}
    {S₂ : Solution P₂}
    -- P₁.W, S₁ ⊢ P₁.R
    -- P₂.W, S₂ ⊢ S₁
    (Cut : S₁.S = P₂.R)
    (subproblem : P₁.Subproblem P₂)
    (D₁ : Development Jₚ Jᵣ top P₁ S₁)
    (D₂ : Development Jₚ Jᵣ top₂ P₂ S₂) :
    Development Jₚ Jᵣ top (Problem.cut name P₁ P₂ subproblem) (S₂.cut name subproblem)

section
variable {Jₚ : Justification (AdequacyClaim stmts)} {Jᵣ : Justification (RealizabilityClaim stmts)}

/-- The problems at the leaves of a development: those that have a claim. -/
def Development.leaves {top P : Problem stmts} {S : Solution P} (d : Development B Jₚ  Jᵣ top P S) : List (Problem stmts) :=
  match d with
  | Development.claim P _ _ _ _ _ => [P]
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.leaves ++ d₂.leaves

/-- The leaves of a development, each with its solution. -/
def Development.leafClaims {top P : Problem stmts} {S : Solution P}
    (d : Development B Jₚ Jᵣ top P S) : List (RealizabilityClaim stmts) :=
  match d with
  | Development.claim P S _ _ _ _ => [⟨P, S⟩]
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.leafClaims ++ d₂.leafClaims

/-- The items of the type `T` that the evidence for adequacy trusts. With
proofs in Lean only, the set is empty. -/
def Development.trusted (T : Type) [DecidableEq T] [Models (Structure Sig B) T]
    [Justifies (B := Structure Sig B) T Jₚ] {top P : Problem stmts} {S : Solution P}
    (d : Development B Jₚ Jᵣ top P S) : Finset T :=
  match d with
  | Development.claim _ _ _ _ _ adequate =>
    Justifies.trusted (B := Structure Sig B) (T := T) adequate
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trusted T ∪ d₂.trusted T

/-- The realizability claims that the evidence for realizability trusts. With
proofs in Lean only, the set is empty. -/
def Development.trustedRealizable {top P : Problem stmts} {S : Solution P}
    [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]
    (d : Development B Jₚ Jᵣ top P S) : Finset (RealizabilityClaim stmts) :=
  match d with
  | Development.claim _ _ _ _ realizable _ =>
    Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim stmts) realizable
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trustedRealizable ∪ d₂.trustedRealizable

end

end

end
