module

public import Examples.LanderSteps.Architecture.Common
import DarkCorners.Alloy.Bridge
import Examples.LanderSteps.Findings.AlloyWitnessesArchitecture

/-!
# lander with steps: the problems of the architecture level are not vacuous

A reviewer does not need to read this file.

Each behavior is an instance of Alloy that Lean checks
(`Examples/LanderSteps/Findings/AlloyWitnessesArchitecture.lean`). The
comment of each instance has a table of its states and the requirement that
is false in it.

- `timing_nonVacuous`: the timing part.
- `functionMachine_nonVacuous`, `latchMachine_nonVacuous`: the machine
  problems, from the function parts.
-/

open DarkCorners

namespace LanderSteps.Architecture

/-- The timing part is not vacuous. Alloy found the behavior, and Lean
checks it: `AlloyWitnessesArchitecture.timing_nonvacuous`. In it,
`passes_recur` is false. -/
public theorem timing_nonVacuous : timing.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous AlloyWitnessesArchitecture.timing_nonvacuous_found

/-- The function part is not vacuous:
`AlloyWitnessesArchitecture.function_nonvacuous`. In it,
`filter_cut_needs_reading` is false. -/
theorem function_nonVacuous : function.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous AlloyWitnessesArchitecture.function_nonvacuous_found

/-- The machine problem is not vacuous: its requirements are those of the
function part. -/
public theorem functionMachine_nonVacuous : functionMachine.NonVacuous (B := Trace Sig) := function_nonVacuous

/-! ## The naive development -/

/-- The function part of the latching design is not vacuous:
`AlloyWitnessesArchitecture.latch_function_nonvacuous`. In it,
`latch_cut_needs_reading` is false. -/
theorem latch_nonVacuous : Naive.function.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous AlloyWitnessesArchitecture.latch_function_nonvacuous_found

/-- The machine problem is not vacuous: its requirements are those of the
function part. -/
public theorem latchMachine_nonVacuous : Naive.functionMachine.NonVacuous (B := Trace Sig) := latch_nonVacuous

end LanderSteps.Architecture
