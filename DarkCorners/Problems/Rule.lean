import DarkCorners.Core
import DarkCorners.Problems.Basic

open DarkCorners

variable {Sig : Signature} {A : Type} {K : Type} [DecidableEq K] [Behavior Sig B] [Models B A]
variable [Scope Sig A]

-- A rule for transforming a problem into subproblems and
structure Rule (stmts : Table K (Stmt Sig A)) where
  name : String
  goal : Problem stmts
  arity : Nat
  subproblem : Fin arity -> Problem stmts
  combine : (Fin arity -> Solution K) -> Solution K
  sideCondition : (Fin arity -> Solution K) -> Prop
  solvesAt :
    ∀ (i : Interpretation Sig B) (S : Fin arity -> Solution K),
      sideCondition S ->
      (∀ j, Solution.SolvesAt (S j) (subproblem j) i) ->
      Solution.SolvesAt (combine S) goal i
