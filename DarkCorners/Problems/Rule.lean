import DarkCorners.Core
import DarkCorners.Problems.Basic

open DarkCorners

variable {ctx : Context} {A : Type} {K : Type} [DecidableEq K]
variable {B : Type} [Behavior ctx.signature B] [Models B A]
variable [Scope ctx.signature A]

/-- A rule changes a problem (the goal) into subproblems. It gives a function
that makes a solution of the goal from solutions of the subproblems.

A rule has obligations: claims about the solutions of the subproblems. `O` is
the type of the claims. A claim is true or false at an interpretation of the
informal statements. Each use of the rule must give evidence for each
obligation.

`solvesAt` is at one interpretation `i`: if the obligations are true at `i`
and each solution solves its subproblem at `i`, then the combined solution
solves the goal at `i`. -/
structure Rule (O : Type) [Models (Interpretation ctx.signature B) O] (stmts : Table K (Stmt ctx.signature A)) where
  /-- The name of the reasoning step, for example "cut". -/
  name : String
  goal : Problem ctx stmts
  arity : Nat
  subproblem : Fin arity -> Problem ctx stmts
  combine : (Fin arity -> Solution K) -> Solution K
  obligations : (Fin arity -> Solution K) -> List O
  solvesAt :
    ∀ (i : Interpretation ctx.signature B) (S : Fin arity -> Solution K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, Solution.SolvesAt (S j) (subproblem j) i) ->
      Solution.SolvesAt (combine S) goal i

/-- The claims that a development uses as obligations. Each claim is about a
problem and a solution. -/
inductive Claim (stmts : Table K (Stmt ctx.signature A)) where
  /-- In each behavior, `W` and `S` give `R`. -/
  | adequate (P : Problem ctx stmts) (S : Solution K)
  /-- `W` and `S` can be true together. -/
  | consistent (P : Problem ctx stmts) (S : Solution K)
  /-- The machine can satisfy `S`, and it cannot make `W` false. -/
  | realizable (P : Problem ctx stmts) (S : Solution K)
  /-- The machine cannot make `W` false. This is the second part of
  `realizable`. -/
  | envFeasible (P : Problem ctx stmts) (S : Solution K)

variable {stmts : Table K (Stmt ctx.signature A)}

/-- The problem of a claim. -/
def Claim.problem : Claim stmts -> Problem ctx stmts
  | adequate P _ | consistent P _ | realizable P _ | envFeasible P _ => P

/-- The solution of a claim. -/
def Claim.solution : Claim stmts -> Solution K
  | adequate _ S | consistent _ S | realizable _ S | envFeasible _ S => S

/-- The kind of a claim, as a number. -/
def Claim.tag : Claim stmts -> Nat
  | adequate _ _ => 0 | consistent _ _ => 1 | realizable _ _ => 2
  | envFeasible _ _ => 3

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (Claim stmts) := fun c d =>
  decidable_of_iff (c.tag = d.tag ∧ c.problem = d.problem ∧ c.solution = d.solution)
    ⟨fun h => by
      cases c <;> cases d <;> simp_all [Claim.tag, Claim.problem, Claim.solution],
     fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- The meaning of a claim at the interpretation `i`. -/
def Claim.holdsAt (i : Interpretation ctx.signature B) : Claim stmts -> Prop
  | adequate P S => S.AdequateAt P i
  | consistent P S => S.ConsistentAt P i
  | realizable P S => S.RealizableAt P i
  | envFeasible P S =>
      ∀ b, Holds (⟨i, b⟩ : Structure ctx.signature B) stmts P.W -> S.EnvFeasibleAt P i b

instance : Models (Interpretation ctx.signature B) (Claim stmts) where
  satisfies := Claim.holdsAt

/-- The solution of the higher problem of a cut: the requirements of the
lower problem. -/
def Problem.cutOn (H L : Problem ctx stmts) : Solution K := ⟨H.name, L.R⟩

/-- The cut as a rule: a progression of the requirements.

    H.W, Δ ⊢ H.R        L.W, S ⊢ Δ        (Δ = L.R)
    ─────────────────────────────────────
              H.W ∪ L.W, S ⊢ H.R

The rule has one subproblem, `L`. The higher problem `H` is not a subproblem:
its solution is not free, it is `Δ`. The solution of the goal is the solution
of `L`. The obligations are:

- `adequate`: in `H`, the domain knowledge and `Δ` give the requirements;
- `consistent`: the domain knowledge of the two levels and `S` can be true
  together;
- `envFeasible`: the machine cannot make the domain knowledge of the two
  levels false.

`L` alone does not give the last two: the domain knowledge of the two levels
can be about the same hidden phenomena. -/
def Rule.cut (name : String) (H L : Problem ctx stmts) (inward : H.Subproblem L) :
    Rule (B := B) (Claim stmts) stmts where
  name := "cut"
  goal := Problem.cut name H L inward
  arity := 1
  subproblem := fun _ => L
  combine := fun S => S 0
  obligations := fun S =>
    [.adequate H (H.cutOn L),
     .consistent (Problem.cut name H L inward) (S 0),
     .envFeasible (Problem.cut name H L inward) (S 0)]
  solvesAt := by
    intro i S side hsub
    have hL : (S 0).SolvesAt L i := hsub 0
    have hH : (H.cutOn L).AdequateAt H i := side (.adequate H (H.cutOn L)) (by simp)
    have consistent : (S 0).ConsistentAt (Problem.cut name H L inward) i :=
      side (.consistent (Problem.cut name H L inward) (S 0)) (by simp)
    have envFeasible : ∀ b, Holds (⟨i, b⟩ : Structure ctx.signature B) stmts (H.W ∪ L.W) ->
        (S 0).EnvFeasibleAt (Problem.cut name H L inward) i b :=
      side (.envFeasible (Problem.cut name H L inward) (S 0)) (by simp)
    refine ⟨hL.1, ?_, consistent, fun b hW => ⟨?_, envFeasible b hW⟩⟩
    · -- `L.W, S` give `Δ` by the lower level, and `H.W, Δ` give `H.R`.
      intro r hr b hWS
      change Holds ⟨i, b⟩ stmts ((H.W ∪ L.W) ∪ (S 0).S) at hWS
      rw [holds_union, holds_union] at hWS
      apply hH r hr b
      rw [holds_union]
      exact ⟨hWS.1.1, fun k hk =>
        hL.2.1 k hk b ((holds_union _ _ _ _).mpr ⟨hWS.1.2, hWS.2⟩)⟩
    · -- The goal has the boundary of `L`, so the lower level shows that the
      -- machine can satisfy `S`.
      exact (hL.2.2.2 b (hW.mono (Finset.subset_union_right (s₁ := H.W)))).1
