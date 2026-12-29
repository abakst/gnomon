module

public import Examples.LanderSteps.Architecture.Designs.Filtering
public import Examples.LanderSteps.Architecture.Designs.Latching

/-!
# lander with steps: the architecture level

The descent control of the system level is four domains here: the flight
software, the drivers, the clock, and the descent engines.

## The call model

The program has two entry functions, `init` and `step`. The platform calls
`init` one time, and then `step` when each period ends. An entry function
calls the driver functions. This is the usual form of control software:
`init(); while(1) loop()` in Erbsen and others, "Integration verification
across software and hardware for a simple embedded system" (PLDI 2021),
section 5.2, and `reset` and `step` in Biernacki, Colaço, Hamon and Pouzet,
"Clock-directed modular code generation for synchronous data-flow languages"
(LCTES 2008). That the platform calls the touchdown monitor in each period is
an assumption of the example; JPL D-18709, p. 118, gives only the rate of the
samples.

One step of a trace is one move of one side. There are four events:

| Event | Made by | In a trace |
|---|---|---|
| the platform calls `step` | the clock | a change of `period` (a tick) |
| an entry function returns | the software | a change of `cbit`, with `endPass` as `call` |
| the software calls a driver function | the software | a change of `cbit`, with the function as `call` |
| a driver function returns | the drivers | a change of `rbit`, with the value as `result` |

The first state is inside `init`: the platform has called it, and it has not
returned. So the call of `init` is no step.

The interface is the procedure interface of Abadi, Lamport and Merz, "A TLA
Solution to the RPC-Memory Specification Problem" (1996), section 1: a
channel with four wires.

| Wire | Controlled by | In the source |
|---|---|---|
| `call` | the software | `arg`: the function, or `endPass` |
| `cbit` | the software | `cbit`: the software changes it to issue a call or to return |
| `result` | the drivers | `res`: the value that the call returns |
| `rbit` | the drivers | `rbit`: the drivers change it to return |

**Differences from the source.**

1. The software also returns on the channel: the value `endPass` of `call` is
   the return of the open entry function. The platform answers it at the next
   tick, with the next call of `step`. Reason: the source has one direction
   of calls. Here the platform calls the software, and the software calls the
   drivers. This example has one entry function after `init`, so the channel
   needs no wire for the name of the entry function.
2. There a call is pending when `cbit` and `rbit` are different, and the
   first state has no pending call. In the game the environment selects the
   first state, and no statement that a rule introduces can limit it. So here
   a call is pending by the history of the steps (`TimingHistory`): a call is a change
   of `cbit`, and a return is a change of `rbit`. The first state has an
   empty history. This is "pending" of Herlihy and Wing, "Linearizability"
   (1990), section 2.1: an invocation with no matching response after it. A
   change of `call` or of `result` alone is no event.

**No entry function is open** from a return of an entry function to the next
tick. The history has this as "the action `finish` is pending" (`TimingHistory.waiting`).

**A pass** is the time in which an entry function is open: from the first
state or a tick to the next return of an entry function.

**A well-formed history** (Herlihy and Wing, the same section) is
`Timing.legal_caller`: the software issues no call and no return while a
driver call is pending or no entry function is open. It is `LegalCaller` of
Abadi, Lamport and Merz. `Drivers.legal_returner` is their `LegalReturner`.

## The statements

| Table | About | Use |
|---|---|---|
| `Drivers` | what a call returns | domain knowledge of the software |
| `Engine` | the engines | domain knowledge of the software |
| `Schedule` | the speed of the processor against the period | domain knowledge of the software |
| `Clock` | the platform calls `step` again | domain knowledge of the software |
| `Reply` | each call returns | domain knowledge of the software |
| `Function` | which calls the software issues, in which order, and when an entry function returns | designed behavior and specification of the function part |
| `Timing` | the software issues one call at a time, and each entry function returns | designed behavior and specification of the timing part |
| `Tool` | what the program runs on | platform of an implementation |

A statement about calls has a ghost: `FunctionHistory` for the function
part, `TimingHistory` for the others. A ghost is not a phenomenon.

**The function part is an automaton on the events of the software.** The
ghost is the state. Each event has an update of the ghost (`SoftwareMemory.call`,
`SoftwareMemory.ret`), and each event of the software has a guard: what the
ghost must be at a call of a driver function, and at the return of an entry
function. The statements of `Function` are the guards. This is the form of
the Aoraï plug-in of Frama-C (Stouls and Prevosto, "Aoraï plugin tutorial",
Frama-C 33.0, sections 3.1 and 5.1): an automaton on the calls and returns of
C functions, with variables, checked by generated contracts.
**Differences:** Aoraï has events only for functions with a body, and one
`main`. Here the events are also the calls of functions with no body (the
drivers), and the platform calls the entry functions. The ghost has no update
at the call of `step`: the reset of a pass is at the return of the entry
function before, which is an event of the software.

## Time

No statement counts steps, and no statement counts the calls of a pass.
`Schedule.pass_fits` is the synchrony hypothesis (Benveniste and Berry,
1991): the period does not end while an entry function is open. It is not a
statement about the clock alone: it is the speed of the processor against
the period, as a timing analysis of the program gives it.

So the platform calls `step` only after the return of the entry function
before: the calls are not nested. The function part says which readings a
decision uses: the readings of the present pass. The timing part says that
the pass is inside one period. The two together say that the readings are of
the present period (`timing_design` in `Architecture/Adequacy.lean`).

**What the model assumes about speed.** In the model, a period does not end
in a pass (`Schedule.pass_fits`), and the radar does not sense 40 m
before the period of the deployment ends (`World.slow_descent`). So in the
model the clock waits for the pass. The real clock does not wait. The
meaning is: the claim of this example is for a processor and a program for
which each pass is shorter than one period (10 ms).

- On a slower processor `pass_fits` is false. Then the claim says nothing
  about the lander. It is not a wrong claim.
- No statement here says "the software ends a pass in time" as a duty of
  the software. No statement counts steps, and VeriFast proves no bound on
  time. The evidence for `pass_fits` is a timing analysis of the binary
  (worst-case execution time), which is not a part of this example.
- The assumption does not let the software win by doing nothing. The
  statements about the clock and the drivers say "not for ever"
  (`Clock.clock_runs`, `Reply.drivers_return`). A software that stops in a
  pass makes none of them false.

**The files.** A reviewer must read the definitions of these files:

- `Architecture/Phenomena.lean`: the domains, the phenomena and the diagram.
- `Architecture/Software.lean`: the types of the ghosts.
- `Architecture/Designs/Filtering.lean` and
  `Architecture/Designs/Latching.lean`: for each design, the start of a pass,
  the machine and the histories. No definition there has a parameter for the
  design.
- This file: the contexts, the statements and the problems. Each statement
  of a design selects the definitions of that design.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps.Architecture

/-! # A context for each part of the software problem

The software problem has two parts (rule `join`). Each part has its own
context, with only what the part is about. The domains are the same. A
domain has fewer phenomena, or none.

| Context | Phenomena | It forgets |
|---|---|---|
| `FunctionPart` | `call`, `cbit`, `result`, `rbit` | the lander, `cutoff`, `period` |
| `TimingPart` | `call`, `cbit`, `rbit`, `period` | the lander, `cutoff`, `result` |

So a statement of the function part cannot read `period`: its context has no
name for it. -/

namespace FunctionPart

/-- The context diagram of the function part: the diagram of this level
without the phenomena that the part forgets. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain
    | .drivers => driversSig
    | .software => softwareSig
    | .body | .legs | .radar | .engine | .clock => .empty
  interfaces := [
    { domains := {.software, .drivers, .clock, .engine},
      phenomena := {⟨.software, .call⟩, ⟨.software, .cbit⟩} },
    { domains := {.drivers, .software}, phenomena := {⟨.drivers, .result⟩} },
    { domains := {.drivers, .software, .clock, .engine}, phenomena := {⟨.drivers, .rbit⟩} }]

abbrev Sig : Signature := diagram.signature

abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev result : Phen := ⟨.drivers, .result⟩
@[match_pattern] abbrev rbit : Phen := ⟨.drivers, .rbit⟩
@[match_pattern] abbrev call : Phen := ⟨.software, .call⟩
@[match_pattern] abbrev cbit : Phen := ⟨.software, .cbit⟩

/-- The diagram of this level has each phenomenon of the function part, with
the same domains around it. -/
abbrev diagramRefinement : ContextDiagram.Refinement diagram Architecture.diagram where
  parent := id
  hom :=
    { map := fun
        | ⟨.drivers, p⟩ => ⟨.drivers, p⟩
        | ⟨.software, p⟩ => ⟨.software, p⟩
      denotation := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  phenomenon_inj := by decide
  owner := by decide
  shared := by decide

end FunctionPart

namespace TimingPart

inductive DriversPhen where
  | rbit
  deriving DecidableEq, Repr, Fintype

/-- The drivers in the context of the timing part: the return wire only. -/
abbrev driversSig : Signature where
  Phenomenon := DriversPhen
  phenomenonName := KeyName.name
  denotation := fun _ => Bool
  designation
    | .rbit => Architecture.driversSig.designation .rbit

/-- The context diagram of the timing part: the diagram of this level
without the phenomena that the part forgets. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain
    | .drivers => driversSig
    | .clock => clockSig
    | .software => softwareSig
    | .body | .legs | .radar | .engine => .empty
  interfaces := [
    { domains := {.software, .drivers, .clock, .engine},
      phenomena := {⟨.software, .call⟩, ⟨.software, .cbit⟩} },
    { domains := {.drivers, .software, .clock, .engine}, phenomena := {⟨.drivers, .rbit⟩} },
    { domains := {.clock, .software, .drivers, .engine, .legs, .radar},
      phenomena := {⟨.clock, .period⟩} }]

abbrev Sig : Signature := diagram.signature

abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev rbit : Phen := ⟨.drivers, .rbit⟩
@[match_pattern] abbrev period : Phen := ⟨.clock, .period⟩
@[match_pattern] abbrev call : Phen := ⟨.software, .call⟩
@[match_pattern] abbrev cbit : Phen := ⟨.software, .cbit⟩

/-- The diagram of this level has each phenomenon of the timing part, with
the same domains around it. -/
abbrev diagramRefinement : ContextDiagram.Refinement diagram Architecture.diagram where
  parent := id
  hom :=
    { map := fun
        | ⟨.drivers, .rbit⟩ => Architecture.rbit
        | ⟨.clock, p⟩ => ⟨.clock, p⟩
        | ⟨.software, p⟩ => ⟨.software, p⟩
      denotation := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  phenomenon_inj := by decide
  owner := by decide
  shared := by decide

end TimingPart

/-! # The drivers and the engines -/

/-- The history of the calls, at this level. -/
def hist : GStep Sig TimingHistory :=
  gstep% (init := {}) fun g s _ => TimingHistory.next g (s call) (s cbit) (s rbit) (s period)

/-- The drivers return only from a call that they answer: `LegalReturner` of
Abadi, Lamport and Merz (1996), section 1, with "pending" from the
history. -/
def legalReturner : Ltl Sig TimingHistory :=
  □ atom% fun g s => g.driverReturned (s rbit) = true → g.busy = true

/-- A return of `read_sensor` has the value of `sensor`. -/
def returnsSensor : Ltl Sig TimingHistory :=
  □ atom% fun g s =>
    g.driverReturned (s rbit) = true ∧ g.lastAction = SoftwareAction.call .read_sensor → s result = s sensor

/-- A return of `below_40m` has the value of `low`. -/
def returnsLow : Ltl Sig TimingHistory :=
  □ atom% fun g s =>
    g.driverReturned (s rbit) = true ∧ g.lastAction = SoftwareAction.call .below_40m → s result = s low

/-- At a return of `engine_cutoff`, the engines are shut down. -/
def returnsAfterCutoff : Ltl Sig TimingHistory :=
  □ atom% fun g s =>
    g.driverReturned (s rbit) = true ∧ g.lastAction = SoftwareAction.call .engine_cutoff → s cutoff = true

/-- The driver functions. A person who knows the drivers reviews these
statements. -/
inductive Drivers where
  | legal_returner
  | returns_sensor
  | returns_low
  | returns_after_cutoff
  deriving DecidableEq, Repr, Fintype

def Drivers.stmt : Table Drivers (Stmt Sig (Temporal Sig))
  | .legal_returner => .formal
      (cited "The drivers return only when a call of read_sensor, below_40m or engine_cutoff is pending."
        "Not from the report: it describes the driver functions. It is LegalReturner of Abadi, Lamport and Merz (1996).")
      (.ghosted hist legalReturner)
  | .returns_sensor => .formal
      (cited "A return of read_sensor has the value of sensor in the moment of the return."
        "Not from the report: it describes the driver function. The report says that the software reads the sensors from the input/output card (p. 116).")
      (.ghosted hist returnsSensor)
  | .returns_low => .formal
      (cited "A return of below_40m has the value of low in the moment of the return."
        "Not from the report: it describes the driver function.")
      (.ghosted hist returnsLow)
  | .returns_after_cutoff => .formal
      (cited "At a return of engine_cutoff, the engines are shut down."
        "JPL D-18709, p. 114: 'The descent engines are shut down by a command initiated by the flight software'. That the function returns after the shutdown is an assumption of the example.")
      (.ghosted hist returnsAfterCutoff)

/-- The history of the calls, and `cutoff` in the state before. -/
def engineHist : GStep Sig (TimingHistory × Bool) :=
  gstep% (init := ({}, false)) fun g s _ =>
    (TimingHistory.next g.1 (s call) (s cbit) (s rbit) (s period), s cutoff)

/-- The engines shut down only while a call of `engine_cutoff` is
pending. -/
def cutoffOnlyOnCall : Ltl Sig (TimingHistory × Bool) :=
  □ atom% fun g s =>
    g.1.hasPrev = true ∧ g.2 = false ∧ s cutoff = true →
      g.1.pending = true ∧ g.1.lastAction = SoftwareAction.call .engine_cutoff

/-- The engines. A person who knows the propulsion system reviews this
statement. -/
inductive Engine where
  | cutoff_only_on_call
  deriving DecidableEq, Repr, Fintype

def Engine.stmt : Table Engine (Stmt Sig (Temporal Sig))
  | .cutoff_only_on_call => .formal
      (cited "The engines shut down only while a call of engine_cutoff is pending."
        "Not from the report: an assumption of the example. The report names other ways to lose thrust; this statement excludes them.")
      (.ghosted engineHist cutoffOnlyOnCall)

/-! # The clock, and the returns, against the calls

These statements are in the context of the timing part. -/

/-- The history of the calls, in the context of the timing part. -/
def TimingPart.hist : GStep TimingPart.Sig TimingHistory :=
  gstep% (init := {}) fun g s _ =>
    TimingHistory.next g (s TimingPart.call) (s TimingPart.cbit) (s TimingPart.rbit) (s TimingPart.period)

/-- The period ends only while no entry function is open: each pass is
inside one period.

This is the synchrony hypothesis of Benveniste and Berry, "The synchronous
approach to reactive and real-time systems", Proc. IEEE 79(9), 1991. Section
IV, p. 1273: "ideal reactive systems that produce their outputs synchronously
with their inputs, their reaction taking no observable time". Section V,
p. 1275: the model is realistic for a machine in which "internal actions and
communications occur within a clock cycle". Here a reaction is a pass, and
the clock cycle is the period.

**Differences:**
1. The source has the hypothesis as a property of the model. Here it is a
   statement of `W`. Reason: the game has no time, so a clock with no limit
   can end the period before any pass ends.
2. The statement has no condition on the form of a pass. The evidence for
   it is a timing analysis of the program that runs: that analysis has the
   calls of the program. So no statement of the function part counts
   calls. -/
def passFits : Ltl TimingPart.Sig TimingHistory :=
  □ atom% fun g s =>
    g.ticked (s TimingPart.period) = true → g.waiting = true

/-- The clock does not stop: the time with no open entry function has an end. -/
def clockRuns : Ltl TimingPart.Sig TimingHistory :=
  □ ◇ atom% fun g _ => g.waiting = false

/-- The processor against the clock: the speed of the software and the
length of the period together. It is not a statement about the clock alone.
A person who knows the timing of the flight computer reviews this
statement. -/
inductive Schedule where
  | pass_fits
  deriving DecidableEq, Repr, Fintype

def TimingPart.scheduleStmt : Table Schedule (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .pass_fits => .formal
      (cited "A period ends only while no entry function is open: each pass is inside one period."
        "Not from the report: an assumption of the example. It is the synchrony hypothesis of Benveniste and Berry (1991): a pass is inside one cycle of the clock. The period is 10 ms (JPL D-18709, p. 118: 'sampled at 100-Hz rate'). A timing analysis of the binary supports it.")
      (.ghosted TimingPart.hist passFits)

/-- The clock of the control cycle. A person who knows the flight computer
reviews this statement. -/
inductive Clock where
  | clock_runs
  deriving DecidableEq, Repr, Fintype

def TimingPart.clockStmt : Table Clock (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .clock_runs => .formal
      (cited "The time with no open entry function has an end: the period ends, and the platform calls step."
        "JPL D-18709, p. 118: 'The touchdown sensors shall be sampled at 100-Hz rate.' The statement says only that the cycle does not stop.")
      (.ghosted TimingPart.hist clockRuns)

/-- A call that the drivers answer does not stay pending. -/
def driversReturn : Ltl TimingPart.Sig TimingHistory :=
  □ ◇ atom% fun g _ => g.busy = false

/-- Each call returns. A person who knows the drivers reviews this
statement. -/
inductive Reply where
  | drivers_return
  deriving DecidableEq, Repr, Fintype

def TimingPart.replyStmt : Table Reply (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .drivers_return => .formal
      (cited "A call of read_sensor, below_40m or engine_cutoff does not stay pending: the drivers return."
        "Not from the report: it describes the driver functions.")
      (.ghosted TimingPart.hist driversReturn)

/-! # The function part

The ghost `SoftwareMemory` is what the software has read and done. Each statement of the
function part says what an action of the software needs from the ghost: a
call of a driver function, or the return of an entry function. The machine
of the program (`machine`) has the same ghost and the same guards
(`machineB_iff` in `Architecture/Statements.lean`), and the header for VeriFast is
printed from the machine. -/

/-- The history of the function part, for the latching design. -/
def latchStep : GStep FunctionPart.Sig FunctionHistory :=
  gstep% (init := {}) fun g s _ =>
    Latching.functionNext g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The history of the function part, for the filtering design. -/
def filterStep : GStep FunctionPart.Sig FunctionHistory :=
  gstep% (init := {}) fun g s _ =>
    Filtering.functionNext g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- A call of `engine_cutoff` needs `sawContact` and `sawLow`. -/
def prohibition : Ltl FunctionPart.Sig FunctionHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true ∧ s FunctionPart.call = SoftwareAction.call .engine_cutoff →
      g.memory.sawContact = true ∧ g.memory.sawLow = true

/-- The return of an entry function needs a complete pass: the two reads,
and the command if `seen` and `low` are true. The first ghost has the two
reads, so `init` needs no call. -/
def passComplete : Ltl FunctionPart.Sig FunctionHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true ∧ s FunctionPart.call = SoftwareAction.endPass →
      g.memory.readSensor = true ∧ g.memory.readRadar = true ∧
        (g.memory.sawContact = true ∧ g.memory.sawLow = true → g.memory.cutThisPass = true)

/-- The history of the machine statement, for the latching design. -/
def latchMachineStep : GStep FunctionPart.Sig MachineHistory :=
  gstep% (init := {}) fun g s _ =>
    Latching.machineNext g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The history of the machine statement, for the filtering design. -/
def filterMachineStep : GStep FunctionPart.Sig MachineHistory :=
  gstep% (init := {}) fun g s _ =>
    Filtering.machineNext g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The program follows the machine of the latching design: each action of
the software has the guard of the machine. -/
def latchFollows : Ltl FunctionPart.Sig MachineHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true →
      Latching.machine.allows g.state (g.machineEvent (s FunctionPart.call)) = true

/-- The program follows the machine of the filtering design. -/
def filterFollows : Ltl FunctionPart.Sig MachineHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true →
      Filtering.machine.allows g.state (g.machineEvent (s FunctionPart.call)) = true

/-- The statements of the function part, for one design each. `latch_machine` and
`filter_machine` are the machine statements: the specification of the C
program. `Architecture/Statements.lean` proves that each one gives the two statements
of its design. -/
inductive Function where
  | latch_cut_needs_reading
  | latch_pass_complete
  | filter_cut_needs_reading
  | filter_pass_complete
  | latch_machine
  | filter_machine
  deriving DecidableEq, Repr, Fintype

/-- The statements of the function part, in its context. -/
def FunctionPart.functionStmt :
    Table Function (Stmt FunctionPart.Sig (Temporal FunctionPart.Sig))
  | .latch_cut_needs_reading => .formal
      (cited "The software calls engine_cutoff only if a call of read_sensor returned true before, in this pass or in an earlier one, and the last call of below_40m returned true."
        "JPL D-18709, p. 117: 'the flight software does not reset the Indicator State to False: instead, the indicator remains as True', and the command needs 'Event Enabled'.")
      (.ghosted latchStep prohibition)
  | .latch_pass_complete => .formal
      (cited "At the return of step, this pass has a return of read_sensor and a return of below_40m. At the return of init or of step: if a call of read_sensor returned true before and the last call of below_40m returned true, this pass has a call of engine_cutoff. The function init needs no call of read_sensor or below_40m."
        "JPL D-18709, p. 116: 'If the Indicator State is True, the Indicator Health is Good, and the Touchdown Event is Enabled, the command to terminate thrust of the descent engines will be issued.' This statement does not have the health test.")
      (.ghosted latchStep passComplete)
  | .filter_cut_needs_reading => .formal
      (cited "The software calls engine_cutoff only if a call of read_sensor returned true in this pass, and the last call of below_40m in this pass returned true."
        "JPL D-18709, p. 116: 'a line of code (Indicator State = False) that the Mars 2001 program added to correct the logic'. With that line, the Indicator State is from the samples of the current cycle.")
      (.ghosted filterStep prohibition)
  | .filter_pass_complete => .formal
      (cited "At the return of step, this pass has a return of read_sensor and a return of below_40m. At the return of init or of step: if a call of read_sensor returned true in this pass and the last call of below_40m in this pass returned true, this pass has a call of engine_cutoff. The function init needs no call of read_sensor or below_40m."
        "JPL D-18709, p. 117: 'The correction provided by the 2001 flight software would prevent descent engine shutdown until the real touchdown occurs.'")
      (.ghosted filterStep passComplete)
  | .latch_machine => .formal
      (cited "The program follows the machine of the latching design (Latching.machine): each call of a driver function and each return of an entry function has the guard of the machine, for the ghost of the machine after the events before."
        "Not from the report: it is the specification of the C program latch.c. The header gen_latch.h has it in the contracts of the entry functions.")
      (.ghosted latchMachineStep latchFollows)
  | .filter_machine => .formal
      (cited "The program follows the machine of the filtering design (Filtering.machine): each call of a driver function and each return of an entry function has the guard of the machine, for the ghost of the machine after the events before."
        "Not from the report: it is the specification of the C program filter.c. The header gen_filter.h has it in the contracts of the entry functions.")
      (.ghosted filterMachineStep filterFollows)

/-! # The timing part -/

/-- The software issues no call and no return while a call is pending or no
entry function is open: `LegalCaller` of
Abadi, Lamport and Merz (1996), section 1, and a well-formed history of
Herlihy and Wing (1990), section 2.1. **Difference:** "pending" is from the
history, not from the two wires (see the header). -/
def legalCaller : Ltl TimingPart.Sig TimingHistory :=
  □ atom% fun g s => g.softwareActed (s TimingPart.cbit) = true → g.pending = false

/-- No entry function is open, again and again: each call of an entry
function returns. -/
def passesRecur : Ltl TimingPart.Sig TimingHistory :=
  □ ◇ atom% fun g _ => g.waiting = true

/-- The statements of the timing part: its specification, which is also its
designed behavior. Their ghost reads `period`: no entry function is open
from a return to the next tick. -/
inductive Timing where
  | legal_caller
  | passes_recur
  deriving DecidableEq, Repr, Fintype

/-- The statements of the timing part, in its context. -/
def TimingPart.timingStmt : Table Timing (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .legal_caller => .formal
      (cited "The software issues no call of a driver function and no return of an entry function while a call of a driver function is pending or no entry function is open: the history of the calls is well-formed."
        "Not from the report. It is LegalCaller of Abadi, Lamport and Merz (1996), and a well-formed history of Herlihy and Wing (1990). A sequential C program satisfies it, on a platform that runs one call at a time: a call does not return before the step of its return. So it is a platform statement of the implementation (timingImplementation), and no tool proves it.")
      (.ghosted TimingPart.hist legalCaller)
  | .passes_recur => .formal
      "After each moment, no entry function is open again: each call of an entry function returns."
      (.ghosted TimingPart.hist passesRecur)

/-! ## The platform -/

/-- The platform: what the program runs on, as VeriFast assumed it. The
statements are informal. They are not domain knowledge about the lander, so
they are in no `W`. They are in the platform of an implementation. -/
inductive Tool where
  /-- How the C program and the ghost list of VeriFast are a behavior. -/
  | harness
  /-- The tool has the correct model of the language. -/
  | c_semantics
  /-- The contracts of the generated header say the machine statement. -/
  | contracts
  deriving DecidableEq, Repr, Fintype

/-- The platform statements, in the context of the function part. -/
def FunctionPart.toolStmt : Table Tool (Stmt FunctionPart.Sig (Temporal FunctionPart.Sig))
  | .harness => .informal
      (cited "The platform calls the function init of the generated header one time, with the global variables of the program at their first values. This call is the first state. After the return of init, the platform calls the function step again and again, each call after the return of the call before. Nothing changes the variables of the program from a return of an entry function to the next call. The return of an entry function by the program is one step that changes cbit, with endPass as call. Each call of a driver function by the program is one step that changes cbit, with that function as call, in the order of the program. The value that the call returns in the program is result at the step that changes rbit. The software changes cbit in no other step. At each call of an entry function, the ghost list trace of the generated header is empty. Each call of a driver function adds one event to the list: the function, and the value that the call returns. Each call of a driver function returns."
      "Not from the report: it describes the generated header of this example. The form init, then step again and again, is that of Erbsen and others (PLDI 2021), section 5.2.")
      "harness" "the generated header gen_latch.h or gen_filter.h"
      {FunctionPart.call, FunctionPart.cbit, FunctionPart.result, FunctionPart.rbit}
  | .c_semantics => .informal
      (cited "The platform runs C as VeriFast models it."
      "Not from the report: it is the trust in VeriFast.")
      "c_semantics" "VeriFast 26.10, symbolic execution of C"
      {FunctionPart.call, FunctionPart.cbit}
  | .contracts => .informal
      (cited "The contracts of the generated header say the machine statement: if a program has these contracts and the platform calls its entry functions as the harness statement says, then each call of an entry function returns, and at each call of a driver function and at each return of an entry function the guard of the machine is true, for the ghost of the machine after the events before."
      "Not from the report: it is the trust in the printer of the header (DarkCorners.ContractVerifier.Presentation.traceHeader) and in the form of the contracts. The header has the guards in the postcondition of each entry function, for the list of the events of its pass, and each function must terminate. Lean proves that each printed expression has the value of the function of the machine (the presentation of the design), and that the postcondition, on the calls of a pass, is true exactly when the machine accepts them (Presentation.listPassOk_eq). No proof connects the text of the header and the machine.")
      "contracts" "the generated header gen_latch.h or gen_filter.h, and the presentation of the design (Filtering.presentation, Latching.presentation)"
      {FunctionPart.call, FunctionPart.cbit, FunctionPart.result, FunctionPart.rbit}

/-! # The contexts of the parts -/

namespace FunctionPart

/-- The context of the function part. The keys are its statements, and the
platform of its program. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := Function ⊕ Tool
  stmts := functionStmt ⊕ₜ toolStmt
  deceq := KeyEq.dec

end FunctionPart

namespace TimingPart

/-- The context of the timing part. The keys are the schedule, the clock,
the returns, and its statements. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := Schedule ⊕ Clock ⊕ Reply ⊕ Timing
  stmts := scheduleStmt ⊕ₜ clockStmt ⊕ₜ replyStmt ⊕ₜ timingStmt
  deceq := KeyEq.dec

end TimingPart

/-! # The table of the architecture level -/

/-- The statements of the function part at this level: after substitution. -/
def Function.stmt : Table Function (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) FunctionPart.diagramRefinement.hom ∘ FunctionPart.functionStmt

def Tool.stmt : Table Tool (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) FunctionPart.diagramRefinement.hom ∘ FunctionPart.toolStmt

def Schedule.stmt : Table Schedule (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) TimingPart.diagramRefinement.hom ∘ TimingPart.scheduleStmt

def Clock.stmt : Table Clock (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) TimingPart.diagramRefinement.hom ∘ TimingPart.clockStmt

def Reply.stmt : Table Reply (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) TimingPart.diagramRefinement.hom ∘ TimingPart.replyStmt

def Timing.stmt : Table Timing (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) TimingPart.diagramRefinement.hom ∘ TimingPart.timingStmt

/-- The keys of the new statements. -/
abbrev New : Type :=
  Drivers ⊕ Engine ⊕ Schedule ⊕ Clock ⊕ Reply ⊕ Function ⊕ Timing ⊕ Tool

/-- The new statements. -/
abbrev newStmts : Table New (Stmt Sig (Temporal Sig)) :=
  Drivers.stmt ⊕ₜ Engine.stmt ⊕ₜ Schedule.stmt ⊕ₜ Clock.stmt ⊕ₜ Reply.stmt ⊕ₜ Function.stmt ⊕ₜ
    Timing.stmt ⊕ₜ Tool.stmt

/-- The context of the architecture level: the finer diagram, the statements
of the system level after substitution, and the new statements. The keys are
those of the system level and those of the new statements. -/
abbrev ctx : Context Temporal :=
  LanderSteps.ctx.extend diagramRefinement newStmts

/-- The equality of the keys of this level, in one step. Without this
instance, the search goes through each of the fourteen tables, and a larger
search that needs it becomes too large for Lean. -/
instance : DecidableEq ctx.K := ctx.deceq

/-- This level refines the system level. Each statement of the system level
is in the table, after substitution. -/
abbrev refinement : Context.Refinement LanderSteps.ctx ctx where
  diagram := diagramRefinement

/-- This level has each phenomenon and each statement of the function
part. -/
abbrev FunctionPart.refinement : Context.Refinement FunctionPart.ctx Architecture.ctx where
  diagram := FunctionPart.diagramRefinement
  key := ⟨Sum.elim (fun k => (KeyIn.lift k : Architecture.ctx.K))
    (fun k => (KeyIn.lift k : Architecture.ctx.K)), by decide⟩
  stmts := fun k => by rcases k with k | k <;> rfl

/-- This level has each phenomenon and each statement of the timing
part. -/
abbrev TimingPart.refinement : Context.Refinement TimingPart.ctx Architecture.ctx where
  diagram := TimingPart.diagramRefinement
  key := ⟨Sum.elim (fun k => (KeyIn.lift k : Architecture.ctx.K))
    (Sum.elim (fun k => (KeyIn.lift k : Architecture.ctx.K))
      (Sum.elim (fun k => (KeyIn.lift k : Architecture.ctx.K))
        (fun k => (KeyIn.lift k : Architecture.ctx.K)))), by decide⟩
  stmts := fun k => by rcases k with k | k | k | k <;> rfl

/-! # Closed under stuttering

`DarkCorners.Trace.StutterClosed` has the condition and the theorems. Each
statement with a ghost has one of two forms:

- `□ a`, where `a` says something only at a call, a return, a tick or a
  shutdown. After the update of the ghost with the same state, the ghost has
  the value of each wire, so the ghost sees no such event.
- `□◇ a`, where `a` reads only the ghost.

For each ghost: the update reads one state, and a second update with the
same state changes nothing. -/

private theorem TimingHistory.next_settles (g : TimingHistory) (call : SoftwareAction) (cbit rbit period : Bool) :
    (g.next call cbit rbit period).next call cbit rbit period = g.next call cbit rbit period := by
  simp [TimingHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned, TimingHistory.ticked]

private theorem FunctionHistory.next_settles (design : Design) (g : FunctionHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    FunctionHistory.next design (FunctionHistory.next design g call cbit result rbit) call cbit result rbit =
      FunctionHistory.next design g call cbit result rbit := by
  simp [FunctionHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned]

private theorem hist_settles : hist.OneState ∧ hist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => TimingHistory.next_settles g _ _ _ _⟩

private theorem engineHist_settles : engineHist.OneState ∧ engineHist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Prod.ext (TimingHistory.next_settles g.1 _ _ _ _) rfl⟩

private theorem TimingPart.hist_settles : TimingPart.hist.OneState ∧ TimingPart.hist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => TimingHistory.next_settles g _ _ _ _⟩

private theorem latchStep_settles : latchStep.OneState ∧ latchStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => by
    simp only [latchStep, Latching.functionNext_eq]
    exact FunctionHistory.next_settles _ g _ _ _ _⟩

private theorem filterStep_settles : filterStep.OneState ∧ filterStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => by
    simp only [filterStep, Filtering.functionNext_eq]
    exact FunctionHistory.next_settles _ g _ _ _ _⟩

private theorem MachineHistory.next_settles (design : Design) (g : MachineHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    MachineHistory.next design (MachineHistory.next design g call cbit result rbit) call cbit result rbit =
      MachineHistory.next design g call cbit result rbit := by
  simp [MachineHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned, MachineHistory.events]

private theorem latchMachineStep_settles : latchMachineStep.OneState ∧ latchMachineStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => by
    simp only [latchMachineStep, Latching.machineNext_eq]
    exact MachineHistory.next_settles _ g _ _ _ _⟩

private theorem filterMachineStep_settles : filterMachineStep.OneState ∧ filterMachineStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => by
    simp only [filterMachineStep, Filtering.machineNext_eq]
    exact MachineHistory.next_settles _ g _ _ _ _⟩

/-- Proves `Action.Quiet st a`: after the update with the same state, the
ghost sees no event. -/
macro "quiet" : tactic =>
  `(tactic| (intro g s _; simp [hist, engineHist, TimingPart.hist, latchStep, filterStep,
    latchMachineStep, filterMachineStep, Latching.functionNext_eq, Filtering.functionNext_eq,
    Latching.machineNext_eq, Filtering.machineNext_eq, TimingHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned,
    TimingHistory.ticked, FunctionHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned, MachineHistory.next,
    PrevCallBit.softwareActed]))

/-- Proves that a statement with a ghost is closed under stuttering, from
the two facts about its ghost. -/
macro "stutter_closed" h:term : tactic =>
  `(tactic| first
    | exact trivial
    | exact Temporal.ghosted_always_stutterClosed ($h).1 ($h).2 (fun _ _ _ _ => Iff.rfl)
        (by quiet)
    | exact Temporal.ghosted_ghostOnly_stutterClosed ($h).1 ($h).2 (by next_free))

/-- **Each formal statement of the function part is closed under
stuttering.** The two platform statements are informal. -/
private theorem FunctionPart.stutterClosed : ∀ k : FunctionPart.ctx.K, (FunctionPart.ctx.stmts k).StutterClosed := by
  intro k
  rcases k with k | k <;> cases k
  · stutter_closed latchStep_settles
  · stutter_closed latchStep_settles
  · stutter_closed filterStep_settles
  · stutter_closed filterStep_settles
  · stutter_closed latchMachineStep_settles
  · stutter_closed filterMachineStep_settles
  all_goals exact trivial

/-- **Each statement of the timing part is closed under stuttering.** -/
private theorem TimingPart.stutterClosed : ∀ k : TimingPart.ctx.K, (TimingPart.ctx.stmts k).StutterClosed := by
  intro k
  rcases k with k | k | k | k <;> cases k <;> stutter_closed TimingPart.hist_settles

/-- **Each formal statement of the architecture level is closed under
stuttering.** The statements of the system level and of the two parts are
here after substitution, which keeps the condition. -/
theorem stutterClosed : ∀ k : ctx.K, (ctx.stmts k).StutterClosed := by
  intro k
  rcases k with k | k | k | k | k | k | k | k | k
  · exact (LanderSteps.stutterClosed k).subst _
  · cases k <;> stutter_closed hist_settles
  · cases k; stutter_closed engineHist_settles
  · exact (TimingPart.stutterClosed (.inl k)).subst _
  · exact (TimingPart.stutterClosed (.inr (.inl k))).subst _
  · exact (TimingPart.stutterClosed (.inr (.inr (.inl k)))).subst _
  · exact (FunctionPart.stutterClosed (.inl k)).subst _
  · exact (TimingPart.stutterClosed (.inr (.inr (.inr k)))).subst _
  · exact (FunctionPart.stutterClosed (.inr k)).subst _

/-! # The machines -/

/-- The machine of the system level, in this context. -/
abbrev controlMachine : Finset Dom := {.software, .drivers, .clock, .engine}

/-- The smaller machine: the flight software. The drivers, the clock and the
engines are in its environment. -/
abbrev softwareMachine : Finset Dom := controlMachine \ {.engine, .drivers, .clock}

/-! # Evidence -/

abbrev Cert : Type → Type := VerifierCertificate

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J (Γ : Context Temporal) : Justification (Claim Trace Γ) :=
  fun c => ByProof (Γ.Interp Trace) c

end LanderSteps.Architecture

/-! # The problem of the software, and its two parts

The rule `refineNarrow` goes from the problem of the system level to the
problem of the software (`software`). Its requirement is the design.

The rule `join` splits `software` into two parts for the same machine. Each
part is a problem in its own context (`FunctionPart`, `TimingPart`). At this
level the part is the lifted problem, and the rule `project` goes from the
lifted problem to the problem in its context:

| Part | Domain knowledge | Designed behavior (`R`) | Specification | Evidence |
|---|---|---|---|---|
| function | none | which calls, in which order: `Function` | the same statements | VeriFast |
| timing | `Schedule`, `Clock`, `Reply` | `legal_caller`, `passes_recur` | the same statements | `legal_caller`: the platform, with no tool. `passes_recur`: none |

No statement of the function part reads `period`. No statement of the timing
part reads `result`, `sensor` or `low`. Obligation 1 of the join is where the
two meet: with the domain knowledge of `software`, the two designed behaviors
give the design. `Schedule.pass_fits` is used there. -/

namespace LanderSteps

open Architecture

/-- The timing part, in its context. -/
def Architecture.TimingPart.timing : Problem TimingPart.ctx where
  name := "timing"
  machine := {.software}
  W := {↑Schedule.pass_fits, ↑Clock.clock_runs, ↑Reply.drivers_return}
  R := {↑Timing.legal_caller, ↑Timing.passes_recur}

/-- The specification of the timing part. `legal_caller` is a platform
statement of the implementation. No program implements `passes_recur` in
this example. -/
def Architecture.TimingPart.timing.solution : Solution TimingPart.ctx.K where
  name := "timing"
  S := {↑Timing.legal_caller, ↑Timing.passes_recur}

/-- The function part of the filtering design, in its context. -/
def Architecture.FunctionPart.reviewed : Problem FunctionPart.ctx where
  name := "reviewed_function"
  machine := {.software}
  W := ∅
  R := {↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete}

/-- Its specification: the two statements. The machine problem has them
as its requirements. -/
def Architecture.FunctionPart.reviewed.solution : Solution FunctionPart.ctx.K where
  name := "reviewed_function"
  S := {↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete}

/-- The function part of the latching design, in its context. The naive
development uses it. With the reviewed domain knowledge it is not adequate:
see `latch_not_adequate`. -/
def Architecture.FunctionPart.latch : Problem FunctionPart.ctx where
  name := "latch_function"
  machine := {.software}
  W := ∅
  R := {↑Function.latch_cut_needs_reading, ↑Function.latch_pass_complete}

/-- Its specification: the two statements. The machine problem has them
as its requirements. -/
def Architecture.FunctionPart.latch.solution : Solution FunctionPart.ctx.K where
  name := "latch_function"
  S := {↑Function.latch_cut_needs_reading, ↑Function.latch_pass_complete}

/-- The machine problem of the filtering design: the function part with its
statements as the requirements. The rule `narrow` goes from the function
part to it, with no domain removed. Its specification is the machine
statement. -/
abbrev Architecture.FunctionPart.reviewedMachine : Problem FunctionPart.ctx :=
  FunctionPart.reviewed.narrow FunctionPart.reviewed.solution ∅ "reviewed_machine" ∅

/-- Its specification: the program follows the machine. -/
def Architecture.FunctionPart.reviewedMachine.solution : Solution FunctionPart.ctx.K where
  name := "reviewed_machine"
  S := {↑Function.filter_machine}

/-- The machine problem of the latching design. -/
abbrev Architecture.FunctionPart.latchMachine : Problem FunctionPart.ctx :=
  FunctionPart.latch.narrow FunctionPart.latch.solution ∅ "latch_machine" ∅

/-- Its specification: the program follows the machine. -/
def Architecture.FunctionPart.latchMachine.solution : Solution FunctionPart.ctx.K where
  name := "latch_machine"
  S := {↑Function.latch_machine}

/-- The timing part at this level: the lifted problem. The rule `project`
goes from it to `TimingPart.timing`. -/
abbrev timing : Problem Architecture.ctx := TimingPart.timing.lift TimingPart.refinement

/-- The specification of the timing part at this level. -/
abbrev timing.solution : Solution Architecture.ctx.K :=
  TimingPart.timing.solution.lift TimingPart.refinement

/-- What the software knows about the drivers, the engines and the clock.
The rule `refineNarrow` introduces these statements. -/
abbrev insideControl : List Architecture.ctx.K :=
  {↑Drivers.legal_returner, ↑Drivers.returns_sensor, ↑Drivers.returns_low,
    ↑Drivers.returns_after_cutoff, ↑Engine.cutoff_only_on_call, ↑Schedule.pass_fits,
    ↑Clock.clock_runs, ↑Reply.drivers_return}

/-- `endToEnd` in the finer context, with the drivers, the clock and the
engines in the environment. The machine is the flight software. The domain
knowledge is that of `endToEnd`, and `insideControl`. The requirement is the
filtering design. -/
abbrev software : Problem Architecture.ctx :=
  endToEnd.refineNarrow refinement design {.engine, .drivers, .clock} "software"
    (endToEnd.W.map refinement.key ∪ insideControl)

/-- The function part at this level: the lifted problem. The rule `project`
goes from it to `FunctionPart.reviewed`. -/
abbrev function : Problem Architecture.ctx := FunctionPart.reviewed.lift FunctionPart.refinement

/-- The specification of the function part at this level. -/
abbrev function.solution : Solution Architecture.ctx.K :=
  FunctionPart.reviewed.solution.lift FunctionPart.refinement

/-- The machine problem at this level. -/
abbrev functionMachine : Problem Architecture.ctx :=
  FunctionPart.reviewedMachine.lift FunctionPart.refinement

/-- Its specification at this level. -/
abbrev functionMachine.solution : Solution Architecture.ctx.K :=
  FunctionPart.reviewedMachine.solution.lift FunctionPart.refinement

/-- The two parts of `software`. -/
abbrev parts : Fin 2 → Problem Architecture.ctx := ![function, timing]

namespace Naive

/-- `Naive.endToEnd` in the finer context, as `LanderSteps.software`. The
domain knowledge is that of `Naive.endToEnd`, and `insideControl`. The
requirement is the latching design. -/
abbrev software : Problem Architecture.ctx :=
  endToEnd.refineNarrow refinement design {.engine, .drivers, .clock} "software"
    (endToEnd.W.map refinement.key ∪ insideControl)

/-- The function part of the latching design at this level. -/
abbrev function : Problem Architecture.ctx := FunctionPart.latch.lift FunctionPart.refinement

/-- Its specification at this level. -/
abbrev function.solution : Solution Architecture.ctx.K :=
  FunctionPart.latch.solution.lift FunctionPart.refinement

/-- The machine problem of the latching design at this level. -/
abbrev functionMachine : Problem Architecture.ctx :=
  FunctionPart.latchMachine.lift FunctionPart.refinement

/-- Its specification at this level. -/
abbrev functionMachine.solution : Solution Architecture.ctx.K :=
  FunctionPart.latchMachine.solution.lift FunctionPart.refinement

/-- The two parts of `Naive.software`. The timing part is that of the
reviewed development. -/
abbrev parts : Fin 2 → Problem Architecture.ctx := ![function, timing]

end Naive

end LanderSteps
