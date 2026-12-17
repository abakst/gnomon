import Mathlib.Data.Fin.VecNotation
import DarkCorners.Core
import DarkCorners.Problems.Basic

open DarkCorners

variable {Sig : Signature} {A : Type} {K : Type} [DecidableEq K]
variable {B : Type} [Behavior Sig B] [Models B A]
variable [Scope Sig A]

/-- A rule changes a problem (the goal) into subproblems. It gives a function
that makes a solution of the goal from solutions of the subproblems.

A rule has obligations: claims about the solutions of the subproblems. `O` is
the type of the claims. A claim is true or false at an interpretation of the
informal statements. Each use of the rule must give evidence for each
obligation.

`solvesAt` is at one interpretation `i`: if the obligations are true at `i`
and each solution solves its subproblem at `i`, then the combined solution
solves the goal at `i`. -/
structure Rule (O : Type) [Models (Interpretation Sig B) O] (stmts : Table K (Stmt Sig A)) where
  name : String
  goal : Problem stmts
  arity : Nat
  subproblem : Fin arity -> Problem stmts
  combine : (Fin arity -> Solution K) -> Solution K
  obligations : (Fin arity -> Solution K) -> List O
  solvesAt :
    ∀ (i : Interpretation Sig B) (S : Fin arity -> Solution K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, Solution.SolvesAt (S j) (subproblem j) i) ->
      Solution.SolvesAt (combine S) goal i

/-- The claims that the rules of this file use as obligations. Each claim is
about a problem and a solution. -/
inductive Claim (stmts : Table K (Stmt Sig A)) where
  /-- In each behavior, `W` and `S` give `R`. -/
  | adequate (P : Problem stmts) (S : Solution K)
  /-- `W` and `S` can be true together. -/
  | consistent (P : Problem stmts) (S : Solution K)
  /-- The machine can satisfy `S`, and it cannot make `W` false. -/
  | realizable (P : Problem stmts) (S : Solution K)
  /-- The machine cannot make `W` false. This is the second part of
  `realizable`. -/
  | envFeasible (P : Problem stmts) (S : Solution K)
  /-- The statements of `S` are the requirements of `P`. This claim does not
  change with the interpretation. -/
  | link (P : Problem stmts) (S : Solution K)
  deriving DecidableEq

variable {stmts : Table K (Stmt Sig A)}

/-- The problem of a claim. -/
def Claim.problem : Claim stmts -> Problem stmts
  | adequate P _ | consistent P _ | realizable P _ | envFeasible P _ | link P _ => P

/-- The solution of a claim. -/
def Claim.solution : Claim stmts -> Solution K
  | adequate _ S | consistent _ S | realizable _ S | envFeasible _ S | link _ S => S

/-- The meaning of a claim at the interpretation `i`. -/
def Claim.holdsAt (i : Interpretation Sig B) : Claim stmts -> Prop
  | adequate P S => S.AdequateAt P i
  | consistent P S => S.ConsistentAt P i
  | realizable P S => S.RealizableAt P i
  | envFeasible P S =>
      ∀ b, Holds (⟨i, b⟩ : Structure Sig B) stmts P.W -> S.EnvFeasibleAt P i b
  | link P S => S.S = P.R

instance : Models (Interpretation Sig B) (Claim stmts) where
  satisfies := Claim.holdsAt

/-- The rule for a leaf: the claim that `S` solves `P`. It has no subproblems.
It is the analogue of an axiom of a proof calculus, but its obligations need
evidence.

Lean decides the scope. The proof that `P` is not vacuous does not change
with the interpretation, so it is an argument of the rule. -/
def Rule.claim (P : Problem stmts) (S : Solution K)
    (scope : S.ScopeOK P) (_nonvacuous : P.NonVacuous (B := B)) :
    Rule (B := B) (Claim stmts) stmts where
  name := P.name
  goal := P
  arity := 0
  subproblem := Fin.elim0
  combine := fun _ => S
  obligations := fun _ => [.adequate P S, .consistent P S, .realizable P S]
  solvesAt := fun _ _ side _ =>
    ⟨scope, side (.adequate P S) (by simp), side (.consistent P S) (by simp),
      side (.realizable P S) (by simp)⟩

/-- The cut as a rule.

    H.W, S₁ ⊢ H.R        L.W, S₂ ⊢ L.R        (S₁ = L.R)
    ───────────────────────────────────────────
              H.W ∪ L.W, S₂ ⊢ H.R

The subproblems are `H`, then `L`. The solution of the goal is the solution
of `L`. The obligations are:

- `link`: the solution of `H` is the requirement of `L`;
- `consistent`: the domain knowledge of the two levels and `S₂` can be true
  together;
- `envFeasible`: the machine cannot make the domain knowledge of the two
  levels false.

The two levels do not give the last two. Each level has its own behavior that
shows them, and the domain knowledge of the two levels can be about the same
hidden phenomena. -/
def Rule.cut (name : String) (H L : Problem stmts) (inward : H.Subproblem L) :
    Rule (B := B) (Claim stmts) stmts where
  name := name
  goal := Problem.cut name H L inward
  arity := 2
  subproblem := ![H, L]
  combine := fun S => S 1
  obligations := fun S =>
    [.link L (S 0),
     .consistent (Problem.cut name H L inward) (S 1),
     .envFeasible (Problem.cut name H L inward) (S 1)]
  solvesAt := by
    intro i S side hsub
    have hH : (S 0).SolvesAt H i := hsub 0
    have hL : (S 1).SolvesAt L i := hsub 1
    have link : (S 0).S = L.R := side (.link L (S 0)) (by simp)
    have consistent : (S 1).ConsistentAt (Problem.cut name H L inward) i :=
      side (.consistent (Problem.cut name H L inward) (S 1)) (by simp)
    have envFeasible : ∀ b, Holds (⟨i, b⟩ : Structure Sig B) stmts (H.W ∪ L.W) ->
        (S 1).EnvFeasibleAt (Problem.cut name H L inward) i b :=
      side (.envFeasible (Problem.cut name H L inward) (S 1)) (by simp)
    refine ⟨hL.1, ?_, consistent, fun b hW => ⟨?_, envFeasible b hW⟩⟩
    · -- `H.W, L.W, S₂` give `L.R = S₁` by the lower level, and `H.W, S₁` give
      -- `H.R` by the higher level.
      intro r hr b hWS
      change Holds ⟨i, b⟩ stmts ((H.W ∪ L.W) ∪ (S 1).S) at hWS
      rw [holds_union, holds_union] at hWS
      apply hH.2.1 r hr b
      rw [holds_union, link]
      exact ⟨hWS.1.1, fun k hk =>
        hL.2.1 k hk b ((holds_union _ _ _ _).mpr ⟨hWS.1.2, hWS.2⟩)⟩
    · -- The goal has the boundary of `L`, so the lower level shows that the
      -- machine can satisfy `S₂`.
      exact (hL.2.2.2 b (hW.mono (Finset.subset_union_right (s₁ := H.W)))).1
