module

public import Examples.LanderSteps.Shared
public import Examples.LanderSteps.Reviewed
public import Examples.LanderSteps.Reviewed.Consequences
public import Examples.LanderSteps.Naive
public import Examples.LanderSteps.Naive.Consequences


/-!
# The Lander with steps: the developments

Two developments of the same requirements
(`Examples/LanderSteps/System/Model.lean`), each in its own file. This file has no
declaration: it imports the files below, and it describes them.

| File | Has |
|---|---|
| `LanderSteps/Shared.lean` | what the two developments share: the four contexts, the platform, the implementation of the timing part, the sentences with their readings |
| `LanderSteps/Reviewed.lean` | the reviewed development: `Reviewed.completed`, and `Reviewed.informalCompleted` from the informal statements |
| `LanderSteps/Reviewed/Consequences.lean` | what follows from it: what a person must accept, and the end-to-end claims `Reviewed.final`, `Reviewed.informal_final`, `Reviewed.final_of_items` |
| `LanderSteps/Naive.lean` | the naive development: `Naive.completed`, `Naive.informalCompleted` |
| `LanderSteps/Naive/Consequences.lean` | what follows from it: `Naive.final`, `Naive.informal_final` |
| `LanderSteps/Claims.lean` | the list of the obligations of the two developments, and the file that has the proof of each one |
| `LanderSteps/System/` | the system level: the model, the statements in ordinary Lean, and one file for each kind of obligation: `Adequacy.lean`, `Consistency.lean`, `NonVacuity.lean` |
| `LanderSteps/Architecture/` | the architecture level, in the same form. `Consistency/Programs.lean` has the two programs, and `Witnesses/` has a behavior for each development |
| `LanderSteps/Findings/` | findings about the model. No development uses them |

The text below describes the reviewed development. Its names are in the
namespace `Reviewed`. The naive development has the same form, with the
naive domain knowledge, the latching design and `vf/latch.c`.

The problem of `Examples/LanderSteps/System/Model.lean`, with the game form of the
consistency check (`ConsistencyNotion.game`). One step of a behavior is one move of one
side. The program has two entry functions: the platform calls `init` one
time, and then `step` when each period ends. A call of a driver function is
two steps: the software issues the call, and the drivers return with
`result`. The return of an entry function is one step of the software.
`Examples/LanderSteps/Architecture/Model.lean` has the model.

The development has four rules and four contexts:
the system level, the architecture level, and one context for each part of
the software problem.

1. `refineNarrow`: the design, and the flight software as the machine. The
   drivers, the clock and the engines go to the environment of the software.
   The rule introduces the statements about them (`insideControl`).
2. `join`: the software problem has two parts for the same machine.
   - The function part: which calls, in which order, and when an entry
     function returns. Its statements read `call` and `result`. They do not
     read `period`.
   - The timing part: the software issues one call at a time, and each
     entry function returns. Its statements read `period`.
3. `project`, one time for each part: from the part at the architecture
   level to the same problem in the context of the part.
4. `narrow`, for the function part, with no domain removed: from the
   function part to the machine problem. The machine problem has the
   statements of the function part as its requirements. Its specification
   is one statement: the program follows the machine
   (`Function.filter_machine`). A person wrote the machine
   (`Architecture.machine`).
5. Two open problems: the machine problem and the timing part, each in its
   context.

**The machine implements the specification.** The adequacy claim of the
machine problem is `functionMachine_adequate`: a behavior that follows
the machine satisfies the statements of the function part
(`Architecture.machineB_iff`). It is evidence of the development: `final`
needs it.

## The obligations in the game form

| Rule | Obligation | Who must have a strategy |
|---|---|---|
| `refineNarrow` | `knowledge_side` | the lander, the legs and the radar: for the domain knowledge of the system level. Also: some play satisfies it (`knowledge_play`) |
| `refineNarrow` | `inside_realizable` | the drivers, the clock and the engines: for the statements about them |
| `join` | `join_consistent` | the software: for the two specifications. Its environment: for the domain knowledge of the software |
| `narrow` | in `Reviewed.functionEvidence`, from `function_consistent` | no domain moved: each strategy wins. The environment of the function part: for its domain knowledge |
| leaf | `functionMachine_consistent`, `timing_consistent` | the software: for the machine statement, and for the specification of the timing part. Its environment: for the domain knowledge of the part |

Each strategy is a program: `softProgram` and `serveProgram` in
`Examples/LanderSteps/Architecture/Consistency/Programs.lean`.

## The implementation

`vf/filter.c` implements the machine statement. VeriFast proved it against
the header `vf/gen_filter.h`, which has the contracts of the machine. For a
driver function, `requires` is
the step of the call, and `ensures` is the step of the return, with
`result`. For an entry function (`init`, `step`), `ensures` is the step of
its return, and the caller establishes `requires`. `vf` is the certificate.
The timing part has two statements, and no tool proves them:

- `Timing.legal_caller` (the software issues no call and no return while a
  call is pending or no entry function is open) is a platform statement: a sequential C program on a platform
  that runs one call at a time satisfies it. `timingImplementation` says
  so, with no tool and no trusted result.
- `Timing.passes_recur` (each entry function returns) has no program. The
  header asks VeriFast for no proof of termination.

`final` is the end-to-end claim. Its hypotheses are the result of VeriFast,
the platform statements of the two parts, the statements about the drivers,
the engines and the clock, and `Timing.passes_recur`. Each one is a value of
the completed development: `completed_toolResults`, `completed_platform`,
`completed_introduced`, `completed_unimplemented`.

## From the informal statements

`informalCompleted` is the same development with one more rule above it:
`formalize`, from the problem in sentences (`informal`) to `endToEnd`. Its
obligations are ten readings, one for each sentence of `W` and of `R`. A
person accepts them; no proof gives them. `informal_final` is the end-to-end
claim about the sentences, with the readings as a hypothesis.

## What the review changed

In `Examples/LanderSteps/Findings/NaiveVsReviewed.lean`: `review_removed`,
`review_added`, `same_requirements`, `same_inside`, `tool_results_differ`.
The two developments differ in four statements of
`W`, in the design, and in the function part with its program. All the rest
is the same.

Theorems about the model. The first four are in
`Examples/LanderSteps/Findings/Counterexamples.lean`:

| theorem | says |
|---|---|
| `Architecture.descent_story` | the behavior that shows "not empty" is a descent: a false report of the sensor above 40 m with no shutdown, a landing, and then the shutdown. |
| `Architecture.latch_not_adequate` | with the reviewed `W`, the latching design shuts the engines down above the surface. The timing part does not help. |
| `Architecture.filter_needs_pass_short` | without `Function.pass_short` the filtering design is not adequate: a pass with two calls of `read_sensor` has its reads in different periods. |
| `Architecture.filter_needs_timing` | the function part of the filtering design alone is not adequate: a software that issues no call satisfies it. |
| `stutterClosed`, `Architecture.stutterClosed` | each formal statement is closed under stuttering. The game form asks this of each `W` and each `S`: the proofs of the game form use these theorems (`Architecture.closed`, `knowledge_side`). |

## Public and private theorems

The files are Lean modules. In a file of proofs (`Proofs`, `Statements`,
`Adequacy`, `Programs`, `Claims`, `Calm`, `Descent`) a theorem is private
unless it says `public theorem`: another file uses it. In the other files a
theorem is public unless it says `private theorem`: a public theorem there
is used by another file, by the development, or it is a result.
-/

@[expose] public section

