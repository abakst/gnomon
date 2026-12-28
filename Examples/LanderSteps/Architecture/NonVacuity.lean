module

public import Examples.LanderSteps.Architecture.Common

/-!
# lander with steps: the problems of the architecture level are not vacuous

A reviewer does not need to read this file.

- `timing_nonVacuous`: in `still` the statements about the clock are true,
  and no entry function is open.
- `functionMachine_nonVacuous`, `latchMachine_nonVacuous`: the behavior
  `rash` has a call of `engine_cutoff` before a read.
-/

open DarkCorners

namespace LanderSteps.Architecture

/-- The timing part is not vacuous: in `still` the clock statements are true,
and an entry function is always open. -/
public theorem timing_nonVacuous : timing.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, still⟩, (timingW_iff _).mpr ⟨⟨fun n h => ?_, fun n => ?_⟩, fun n => ?_⟩,
    fun h => ?_⟩
  · cases n with
    | zero => exact absurd h (by simp [histRun, Hist.ticked])
    | succ n => exact absurd rfl ((ticked_iff still n).mp h)
  · exact ⟨0, by simp [Hist.waiting, still_not_pending]⟩
  · exact ⟨0, by simp [Hist.busy, still_not_pending]⟩
  · obtain ⟨k, hk⟩ := ((timingP_iff _).mp h).recur 0
    have hp := ((Hist.waiting_iff _).mp hk).1
    rw [still_not_pending] at hp
    exact Bool.noConfusion hp

/-- A behavior with a call of `engine_cutoff` in the first step. -/
@[expose] public def rash : Trace Sig := fun n p =>
  match p with
  | call => Fn.engine_cutoff
  | cbit => decide (1 ≤ n)
  | p => start p

/-- The function part is not vacuous: `rash` has a call of `engine_cutoff`
before a read. -/
theorem function_nonVacuous : function.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, rash⟩, ?_, fun h => ?_⟩
  · show Holds _ ctx.stmts function.W
    rw [show function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  · have := (((filter_iff ⟨noInformal, rash⟩).mp h).1.cutNeeds 1 ⟨by decide, rfl⟩).1
    revert this
    decide

/-- The machine problem is not vacuous: its requirements are those of the
function part. -/
public theorem functionMachine_nonVacuous : functionMachine.NonVacuous (B := Trace Sig) := function_nonVacuous

/-! ## The naive development -/

/-- The function part of the latching design is not vacuous: `rash` has a
call of `engine_cutoff` before a read. -/
theorem latch_nonVacuous : Naive.function.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, rash⟩, ?_, fun h => ?_⟩
  · show Holds _ ctx.stmts Naive.function.W
    rw [show Naive.function.W = ∅ by decide]
    exact (holds_empty _ _).mpr trivial
  · have := (((latch_iff ⟨noInformal, rash⟩).mp h).1.cutNeeds 1 ⟨by decide, rfl⟩).1
    revert this
    decide

/-- The machine problem is not vacuous: its requirements are those of the
function part. -/
public theorem latchMachine_nonVacuous : Naive.functionMachine.NonVacuous (B := Trace Sig) := latch_nonVacuous

end LanderSteps.Architecture
