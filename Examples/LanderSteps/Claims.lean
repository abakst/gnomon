module

public import Examples.LanderSteps.System.Adequacy
public import Examples.LanderSteps.System.Consistency
public import Examples.LanderSteps.System.NonVacuity
public import Examples.LanderSteps.Architecture.Adequacy
public import Examples.LanderSteps.Architecture.Consistency
public import Examples.LanderSteps.Architecture.NonVacuity

/-!
# lander with steps: the obligations of the development

A reviewer does not need to read the files that this file imports. They have
the proof of each obligation of the developments in `Reviewed.lean` and
`Naive.lean`. This file has no declaration.

Each level has one file for each kind of obligation: `Adequacy.lean`,
`Consistency.lean` (the claims of the game form) and `NonVacuity.lean`.

| Rule | Obligation | Theorem | File |
|---|---|---|---|
| `refineNarrow` | the design is adequate | `LanderSteps.design_adequate` | `System/Adequacy.lean` |
| | the descent control cannot make the domain knowledge false, some play satisfies it, and the domain knowledge and the design are closed under stuttering | `LanderSteps.knowledge_side` | `System/Consistency.lean` |
| | the drivers, the clock and the engines have a strategy for the statements about them | `inside_realizable` | `Architecture/Consistency.lean` |
| | the end-to-end problem is not vacuous | `LanderSteps.endToEnd_nonVacuous` | `System/NonVacuity.lean` |
| `join` | the two designed behaviors give the design | `join_adequate` | `Architecture/Adequacy.lean` |
| | one software has a strategy for the two specifications, and the environment of the software can keep its domain knowledge true | `join_consistent` | `Architecture/Consistency.lean` |
| leaf, machine problem of the function part | adequate | `functionMachine_adequate` | `Architecture/Adequacy.lean` |
| | consistent | `functionMachine_consistent` | `Architecture/Consistency.lean` |
| | not vacuous | `functionMachine_nonVacuous` | `Architecture/NonVacuity.lean` |
| leaf, timing part | adequate | `timing_adequate` | `Architecture/Adequacy.lean` |
| | consistent | `timing_consistent` | `Architecture/Consistency.lean` |
| | not vacuous | `timing_nonVacuous` | `Architecture/NonVacuity.lean` |

The naive development has the same obligations: `Naive.design_adequate`,
`Naive.knowledge_side`, `Naive.endToEnd_nonVacuous`, `naive_inside_realizable`,
`naive_join_adequate`, `naive_join_consistent`, and `latchMachine_adequate`,
`latchMachine_consistent`, `latchMachine_nonVacuous`.

The theorems of a leaf are about the problem of the part in the context of
this level. The developments move them into the context of the part
(`Solution.Adequate.of_lift`, `Solution.GameConsistentAt.of_lift_each`,
`Problem.NonVacuous.of_lift`).

What the proofs share: `System/Statements.lean` and
`Architecture/Statements.lean` have the statements in ordinary Lean,
`Architecture/Common.lean` has the facts about the histories, and
`Architecture/Consistency/Programs.lean` has the two programs.

`Architecture/Witnesses/Descent.lean` has a behavior that satisfies each
hypothesis of the end-to-end claim.
-/
