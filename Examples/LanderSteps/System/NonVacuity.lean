module

public import Examples.LanderSteps.System.Statements

/-!
# lander with steps: the end-to-end problem is not vacuous

A reviewer does not need to read this file.

- `endToEnd_nonVacuous`, `Naive.endToEnd_nonVacuous`: the domain knowledge
  alone does not give the requirements. The behavior is `onSurface`.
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

/-- `W` alone does not give `R`: in `onSurface` the lander is on the surface
and the engines run. -/
public theorem endToEnd_nonVacuous : endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, onSurface⟩,
    (world_iff _).mpr ⟨⟨onSurface_surface, fun _ h => Bool.noConfusion h.2,
      fun _ h => Bool.noConfusion h⟩, fun _ h => Bool.noConfusion h, rfl⟩,
    fun h => onSurface_not_requirements ((mission_iff _).mp h)⟩

/-- The same, for the naive problem. -/
public theorem Naive.endToEnd_nonVacuous : Naive.endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, onSurface⟩, (naive_iff _).mpr ⟨onSurface_surface, fun _ _ => rfl, rfl⟩,
    fun h => onSurface_not_requirements ((naive_mission_iff _).mp h)⟩

end LanderSteps
