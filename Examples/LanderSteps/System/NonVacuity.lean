module

public import Examples.LanderSteps.System.Statements
import DarkCorners.Alloy.Bridge
import Examples.LanderSteps.Findings.AlloyWitnesses

/-!
# lander with steps: the end-to-end problem is not vacuous

A reviewer does not need to read this file.

- `endToEnd_nonVacuous`, `Naive.endToEnd_nonVacuous`: the domain knowledge
  alone does not give the requirements. Each behavior is an instance of
  Alloy that Lean checks (`Examples/LanderSteps/Findings/AlloyWitnesses.lean`).
- `onSurface`: a behavior for the informal problems (`Naive.lean`,
  `Reviewed.lean`). Their statements have an interpretation, and the export
  to Alloy does not have it.
-/

open DarkCorners Instant

namespace LanderSteps

/-- The lander is on the surface, and the engines run. -/
@[expose] public def landedState : State Sig := fun p =>
  match p with
  | landed => true
  | low => true
  | sensor => true
  | ⟨.legs, .deploying⟩ => false
  | ⟨.control, _⟩ => false

/-- The behavior in which the lander is on the surface and the engines run at
each moment. -/
@[expose] public def onSurface : Trace Sig := fun _ => landedState

public theorem onSurface_surface : Surface onSurface :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

public theorem onSurface_not_requirements : ¬ Requirements onSurface := fun r => by
  obtain ⟨k, hk⟩ := r.after 0 rfl
  exact Bool.noConfusion hk

/-- `W` alone does not give `R`. Alloy found the behavior, and Lean checks
it: `AlloyWitnesses.reviewed_nonvacuous`. -/
public theorem endToEnd_nonVacuous : endToEnd.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous AlloyWitnesses.reviewed_nonvacuous_found

/-- The same, for the naive problem: `AlloyWitnesses.naive_nonvacuous`. -/
public theorem Naive.endToEnd_nonVacuous : Naive.endToEnd.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous AlloyWitnesses.naive_nonvacuous_found

end LanderSteps
