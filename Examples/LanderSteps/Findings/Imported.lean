module

public import Examples.LanderSteps.System.Model
public import DarkCorners.Trace.LassoCheck

/-!
# lander with steps: a behavior from a model finder, checked by Lean

Findings about the model. No development uses a theorem of this file.

Alloy gave the behavior `nonvacuous` for the command `run nonvacuous` of
`alloy/lander_steps/reviewed.als`: one state, with a loop to itself. This
file has the behavior as a lasso (`DarkCorners.Trace.Lasso`), and Lean
checks what Alloy says about it.

- `endToEnd_nonVacuous`: the reviewed domain knowledge is true for the
  behavior, and the requirements are false. So the end-to-end problem is not
  vacuous.

Alloy gave the behavior `loss` for the command `check adequate` of
`alloy/lander_steps/latch_reviewed.als`: two states, with a loop at the
second one.

- `latch_loss`: the reviewed domain knowledge and the latching design are
  true for the behavior, and the requirements are false. It is the loss at
  the system level: a report of the sensor while the legs deploy, and then a
  shutdown below 40 m with the lander above the surface.

The proof does not use the export to Alloy and does not trust it. The tactic
`lasso_check` unfolds each statement of the table to a check of a finite
number of instants, and `decide` does the check.

The behavior is the same as `onSurface` of `System/NonVacuity.lean`, which a
person wrote.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps.Imported

/-- The interpretation of the informal statements in which each one is
true. The statements of this file are formal: the proofs do not read it. -/
def allTrue : Interpretation Sig (Trace Sig) :=
  fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

local notation "T" => true
local notation "F" => false

/-- A state from its six values. -/
def st (landed' deploying' sensor' low' cutoff' period' : Bool) : State Sig := fun p =>
  match p with
  | landed => landed'
  | deploying => deploying'
  | sensor => sensor'
  | low => low'
  | cutoff => cutoff'
  | period => period'

/-- The behavior from Alloy: the lander is on the surface, the sensor reports
contact, the radar has sensed 40 m, and the engines run. -/
def nonvacuous : Lasso Sig where
  pre := []
  --          landed deploying sensor low cutoff period
  first := st T      F         T      T   F      T
  rest := []

/-- **`W` alone does not give `R`.** -/
theorem endToEnd_nonVacuous : endToEnd.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨allTrue, nonvacuous.trace⟩, ?_⟩
  lasso_check

/-- The counterexample from Alloy. -/
def loss : Lasso Sig where
  --        landed deploying sensor low cutoff period
  pre := [st F      T         T      F   F      T]
  first := st F     F         F      T   T      F
  rest := []

/-- **The loss.** The latching design is not adequate with the reviewed
domain knowledge. -/
theorem latch_loss :
    let m : Structure Sig (Trace Sig) := ⟨allTrue, loss.trace⟩
    Holds m ctx.stmts endToEnd.W ∧ Holds m ctx.stmts Naive.design.S ∧
      ¬ Holds m ctx.stmts endToEnd.R := by
  lasso_check

end LanderSteps.Imported
