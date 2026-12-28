module

public import DarkCorners.ContractVerifier.Presentation
public import Examples.LanderSteps.System.Model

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

A statement about calls has a ghost: `FunctionHistory` and `CallsThisPass` for the function
part, `TimingHistory` for the others. A ghost is not a phenomenon.

**The function part is an automaton on the events of the software.** The
ghost is the state. Each event has an update of the ghost (`SoftwareMemory.call`,
`SoftwareMemory.ret`, `CallsThisPass.next`), and each event of the software has a guard: what the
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

No statement counts steps. `Schedule.pass_fits` is the synchrony hypothesis
(Benveniste and Berry, 1991) for a pass of a given form: the period does not
end in a pass that has at most one call of each driver function. It is not a
statement about the clock alone: it is the speed of the processor against
the period, as a timing analysis of one path of the program gives it.

That each pass has this form is `Function.pass_short`. It is a statement of
the function part: it reads the calls only, and VeriFast proves it. The two
statements give "when a period ends, no entry function is open"
(`timing_design` in `Architecture/Adequacy.lean`). So the platform calls `step` only after
the return of the entry function before: the calls are not nested.

**What the model assumes about speed.** In the model, a period does not end
in a short pass (`Schedule.pass_fits`), and the radar does not sense 40 m
before the period of the deployment ends (`World.slow_descent`). So in the
model the clock waits for the pass. The real clock does not wait. The
meaning is: the claim of this example is for a processor on which one pass
with at most one call of each driver function is shorter than one period
(10 ms).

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

This file has the definitions that a reviewer must read. It has no proofs.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps.Architecture

/-! ## Phenomena -/

/-- The domains. The lander, the legs and the radar are those of the system
level. -/
inductive Dom where
  /-- The lander and the surface of Mars. -/
  | body
  /-- The landing legs, with the touchdown sensors. -/
  | legs
  /-- The radar altimeter. -/
  | radar
  /-- The descent engines, with their valves. -/
  | engine
  /-- The driver functions that the software calls. -/
  | drivers
  /-- The clock of the control cycle. -/
  | clock
  /-- The flight software. -/
  | software
  deriving DecidableEq, Repr, Fintype

/-- An action of the software on the channel: the return of the open entry
function (`endPass`), or a call of a driver function. -/
inductive SoftwareAction where
  /-- The return of the open entry function, `init` or `step`. The pass
  ends. The platform answers at the next tick, with a call of `step`. -/
  | endPass
  /-- `read_sensor()`: it returns the value of `sensor`. -/
  | read_sensor
  /-- `below_40m()`: it returns the value of `low`. -/
  | below_40m
  /-- `engine_cutoff()`: the command to shut the engines down. -/
  | engine_cutoff
  deriving DecidableEq, Repr, Fintype

inductive EnginePhen where
  | cutoff
  deriving DecidableEq, Repr, Fintype

inductive DriversPhen where
  | result
  | rbit
  deriving DecidableEq, Repr, Fintype

inductive ClockPhen where
  | period
  deriving DecidableEq, Repr, Fintype

inductive SoftwarePhen where
  | call
  | cbit
  deriving DecidableEq, Repr, Fintype

/-- The phenomena that the engines control. -/
abbrev engineSig : Signature where
  Phenomenon := EnginePhen
  phenomenonName := KeyName.name
  denotation := fun _ => Bool
  designation
    | .cutoff => ⟨"the descent engines are shut down"⟩

/-- The phenomena that the drivers control. -/
abbrev driversSig : Signature where
  Phenomenon := DriversPhen
  phenomenonName := KeyName.name
  denotation := fun _ => Bool
  designation
    | .result => ⟨"the value that the last call of a driver function returned"⟩
    | .rbit => ⟨"the return wire: the drivers change the value to return from a call"⟩

/-- The phenomena that the clock controls. -/
abbrev clockSig : Signature where
  Phenomenon := ClockPhen
  phenomenonName := KeyName.name
  denotation := fun _ => Bool
  designation
    | .period => ⟨"the period of the control cycle: the value changes when a period ends (a tick). At a tick the platform calls the entry function step"⟩

/-- The phenomena that the flight software controls. `call` is a driver
function; each other phenomenon of this level is a Boolean. -/
abbrev softwareSig : Signature where
  Phenomenon := SoftwarePhen
  phenomenonName := KeyName.name
  denotation
    | .call => SoftwareAction
    | .cbit => Bool
  designation
    | .call => ⟨"the last action of the flight software on the channel: the driver function that it called, or endPass for the return of the entry function"⟩
    | .cbit => ⟨"the call wire: the flight software changes the value to call a driver function or to return from the entry function"⟩
  denotation_nonempty
    | .call => ⟨.endPass⟩
    | .cbit => ⟨false⟩

/-- The context diagram.

    legs ──sensor──┐
    radar ──low────┤
                   drivers ══ call, cbit, result, rbit ══ software
    body ──cutoff── engine                 clock ──period── software

The software sees `result`, `rbit` and `period`. It does not see `sensor`,
`low` and `cutoff`. The drivers, the clock and the engines see the calls. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  -- The lander, the legs and the radar are those of the system level.
  domain
    | .body => LanderSteps.bodySig
    | .legs => LanderSteps.legsSig
    | .radar => LanderSteps.radarSig
    | .engine => engineSig
    | .drivers => driversSig
    | .clock => clockSig
    | .software => softwareSig
  interfaces := [
    { domains := {.legs, .drivers}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .drivers}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.software, .drivers, .clock, .engine},
      phenomena := {⟨.software, .call⟩, ⟨.software, .cbit⟩} },
    { domains := {.drivers, .software}, phenomena := {⟨.drivers, .result⟩} },
    { domains := {.drivers, .software, .clock, .engine}, phenomena := {⟨.drivers, .rbit⟩} },
    { domains := {.clock, .software, .drivers, .engine, .legs, .radar},
      phenomena := {⟨.clock, .period⟩} },
    { domains := {.engine, .drivers, .body}, phenomena := {⟨.engine, .cutoff⟩} }]

/-- The signature of the architecture level: calculated from the domains. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev landed : Phen := ⟨.body, .landed⟩
@[match_pattern] abbrev deploying : Phen := ⟨.legs, .deploying⟩
@[match_pattern] abbrev low : Phen := ⟨.radar, .low⟩
@[match_pattern] abbrev sensor : Phen := ⟨.legs, .sensor⟩
@[match_pattern] abbrev cutoff : Phen := ⟨.engine, .cutoff⟩
@[match_pattern] abbrev result : Phen := ⟨.drivers, .result⟩
@[match_pattern] abbrev rbit : Phen := ⟨.drivers, .rbit⟩
@[match_pattern] abbrev period : Phen := ⟨.clock, .period⟩
@[match_pattern] abbrev call : Phen := ⟨.software, .call⟩
@[match_pattern] abbrev cbit : Phen := ⟨.software, .cbit⟩

/-! ## The refinement of the diagram -/

/-- From the system level to this level. `control` became `software`,
`drivers`, `clock` and `engine`. The engines control `cutoff`, and the clock
controls `period`. The wires of the channel are new. -/
abbrev diagramRefinement : ContextDiagram.Refinement LanderSteps.diagram diagram where
  parent := fun
    | .body => .body
    | .legs => .legs
    | .radar => .radar
    | .engine | .drivers | .clock | .software => .control
  hom :=
    { map := fun
        | ⟨.body, p⟩ => ⟨.body, p⟩
        | ⟨.legs, p⟩ => ⟨.legs, p⟩
        | ⟨.radar, p⟩ => ⟨.radar, p⟩
        | ⟨.control, .cutoff⟩ => cutoff
        | ⟨.control, .period⟩ => period
      denotation := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  phenomenon_inj := by decide
  owner := by decide
  shared := by decide

/-! # The ghosts -/

/-- The ghost of the function part: what the software has read and done.

- `sawContact`: a call of `read_sensor` returned true. The filtering design
  forgets it at the return of an entry function.
- `sawLow`: the last call of `below_40m` returned true. The filtering design
  forgets it at the return of an entry function.
- `readSensor`, `readRadar`: this pass has a return of `read_sensor`, of
  `below_40m`.
- `cutThisPass`: this pass has a call of `engine_cutoff`.

At the first moment `init` is open, and the ghost has the two reads: `init`
needs no call of a driver function before its return. -/
structure SoftwareMemory where
  sawContact : Bool := false
  sawLow : Bool := false
  readSensor : Bool := true
  readRadar : Bool := true
  cutThisPass : Bool := false
  deriving DecidableEq, Repr, Fintype

/-- The wire of the software in the state before. A ghost keeps it to see an
action of the software: the step to a state has an action exactly when `cbit`
changed.

- `hasPrev`: false at the first state only. No step is before it.
- `prevCbit`: the value of the wire in the state before. -/
structure PrevCallBit where
  hasPrev : Bool := false
  prevCbit : Bool := false
  deriving DecidableEq, Repr

/-- The step to this state has an action of the software: `cbit` changed. -/
def PrevCallBit.softwareActed (g : PrevCallBit) (cbit : Bool) : Bool := g.hasPrev && (cbit != g.prevCbit)

/-- The two wires in the state before: `PrevCallBit`, and the wire of the drivers.
The step to a state has a return of the drivers exactly when `rbit` changed. -/
structure PrevWireBits extends PrevCallBit where
  prevRbit : Bool := false
  deriving DecidableEq, Repr

/-- The step to this state has a return of the drivers: `rbit` changed. -/
def PrevWireBits.driverReturned (g : PrevWireBits) (rbit : Bool) : Bool := g.hasPrev && (rbit != g.prevRbit)

/-- The two designs of the software. They differ in one thing: what the
software has at the start of a pass (`SoftwareMemory.nextPass`).

This type is artificial. It is not a part of a design, and a person who
writes one design does not write it. It is here only because this example
shows the two designs together: with it, the two designs use the same
definitions and the same proofs. In a definition with a parameter of this
type, read the parameter as "the design": `machine .latching` is the machine
of the latching design.

The naive development uses `latching`, and the reviewed development uses
`filtering`. -/
inductive DesignKind where
  /-- The latching design: `sawContact` and `sawLow` stay from one pass to the next. -/
  | latching
  /-- The filtering design: each pass starts with nothing. -/
  | filtering
  deriving DecidableEq, Repr, Fintype

/-- The ghost at the start of the next pass. -/
def SoftwareMemory.nextPass : DesignKind → SoftwareMemory → SoftwareMemory
  | .latching, g => ⟨g.sawContact, g.sawLow, false, false, false⟩
  | .filtering, _ => ⟨false, false, false, false, false⟩

/-- No pass starts with a call of `engine_cutoff`. -/
@[simp] theorem SoftwareMemory.nextPass_cut (kind : DesignKind) (g : SoftwareMemory) : (g.nextPass kind).cutThisPass = false := by
  cases kind <;> rfl

/-- The ghost after the step of a call. At the return of an entry function
(`endPass`) the next pass starts. -/
def SoftwareMemory.afterCall (kind : DesignKind) (g : SoftwareMemory) : SoftwareAction → SoftwareMemory
  | .endPass => g.nextPass kind
  | .read_sensor => g
  | .below_40m => g
  | .engine_cutoff => { g with cutThisPass := true }

/-- The ghost after the step of a return, with the returned value. -/
def SoftwareMemory.afterReturn (g : SoftwareMemory) (f : SoftwareAction) (result : Bool) : SoftwareMemory :=
  match f with
  | .endPass => g
  | .read_sensor => { g with sawContact := g.sawContact || result, readSensor := true }
  | .below_40m => { g with sawLow := result, readRadar := true }
  | .engine_cutoff => g

/-- The history that the function part keeps: the two wires in the state
before (`PrevWireBits`), the function of the last call, and the ghost `SoftwareMemory`. -/
structure FunctionHistory extends PrevWireBits where
  lastAction : SoftwareAction := .endPass
  memory : SoftwareMemory := {}
  deriving DecidableEq, Repr

/-- The history after a state with these values of the wires. -/
def FunctionHistory.next (kind : DesignKind) (g : FunctionHistory) (call : SoftwareAction) (cbit result rbit : Bool) : FunctionHistory :=
  let fn := if g.softwareActed cbit then call else g.lastAction
  let st := if g.softwareActed cbit then g.memory.afterCall kind call else g.memory
  { hasPrev := true
    prevCbit := cbit
    prevRbit := rbit
    lastAction := fn
    memory := if g.driverReturned rbit then st.afterReturn fn result else st }

/-- The history of the calls against the clock: a history of Herlihy and
Wing, "Linearizability" (1990), section 2.1, with only what the statements
read. An invocation is a change of `cbit`, and a response is a change of
`rbit`. The return of an entry function is a change of `cbit` with `endPass`,
and the next tick ends it. **Difference:** the source keeps
the sequence of the events. This record keeps the pending call and the calls
of the present pass. Reason: the update of a ghost reads one state, and no
statement reads more.

- `hasPrev`, `prevCbit`, `prevRbit`: the fields of `PrevWireBits`. `period`: the wire of the
  clock in the state before.
- `pending`: a call of a driver function is pending, or no entry function is
  open (the action `finish` is pending). `fn` is the function, or `endPass`.
- `calledSensor`, `calledRadar`, `calledCutoff`: this pass has a call of `read_sensor`, of
  `below_40m`, of `engine_cutoff`. A pass ends at the return of an entry function.
- `repeatedCall`: this pass has two calls of one driver function. -/
structure TimingHistory extends PrevWireBits where
  period : Bool := false
  pending : Bool := false
  lastAction : SoftwareAction := .endPass
  calledSensor : Bool := false
  calledRadar : Bool := false
  calledCutoff : Bool := false
  repeatedCall : Bool := false
  deriving DecidableEq, Repr

namespace TimingHistory

/-- The step to this state is a tick. -/
def ticked (g : TimingHistory) (period : Bool) : Bool := g.hasPrev && (period != g.period)

/-- No entry function is open: the software returned, and no tick came
after. -/
def waiting (g : TimingHistory) : Bool := g.pending && decide (g.lastAction = .endPass)

/-- A call of a driver function is pending. -/
def busy (g : TimingHistory) : Bool := g.pending && !decide (g.lastAction = .endPass)

/-- This pass has a call of the function before. -/
def alreadyCalled (g : TimingHistory) : SoftwareAction → Bool
  | .endPass => false
  | .read_sensor => g.calledSensor
  | .below_40m => g.calledRadar
  | .engine_cutoff => g.calledCutoff

/-- The history after a state with these values. A return of the drivers
ends a call that they answer. A tick ends the time with no open entry
function: the platform calls `step`. -/
def next (g : TimingHistory) (call : SoftwareAction) (cbit rbit period : Bool) : TimingHistory :=
  { hasPrev := true
    prevCbit := cbit
    prevRbit := rbit
    period := period
    pending :=
      if g.softwareActed cbit then true
      else if (g.driverReturned rbit && !decide (g.lastAction = .endPass)) ||
          (g.ticked period && decide (g.lastAction = .endPass)) then false
      else g.pending
    lastAction := if g.softwareActed cbit then call else g.lastAction
    calledSensor :=
      if g.softwareActed cbit then (decide (call ≠ .endPass) && (g.calledSensor || decide (call = .read_sensor)))
      else g.calledSensor
    calledRadar :=
      if g.softwareActed cbit then (decide (call ≠ .endPass) && (g.calledRadar || decide (call = .below_40m)))
      else g.calledRadar
    calledCutoff :=
      if g.softwareActed cbit then (decide (call ≠ .endPass) && (g.calledCutoff || decide (call = .engine_cutoff)))
      else g.calledCutoff
    repeatedCall :=
      if g.softwareActed cbit then (decide (call ≠ .endPass) && (g.repeatedCall || g.alreadyCalled call))
      else g.repeatedCall }

end TimingHistory

/-- The calls of the present pass, with no clock: the fields of `TimingHistory` that
the function part can keep. Its update reads `call` and `cbit` only.

- `hasPrev`, `prevCbit`: the fields of `PrevCallBit`.
- `calledSensor`, `calledRadar`, `calledCutoff`: this pass has a call of `read_sensor`, of
  `below_40m`, of `engine_cutoff`. A pass ends at the return of an entry function.

`Architecture/Statements.lean` proves that these fields are equal to those of `TimingHistory` at
each instant (`passRun_eq`). -/
structure CallsThisPass extends PrevCallBit where
  calledSensor : Bool := false
  calledRadar : Bool := false
  calledCutoff : Bool := false
  deriving DecidableEq, Repr

namespace CallsThisPass

/-- This pass has a call of the function before. -/
def alreadyCalled (g : CallsThisPass) : SoftwareAction → Bool
  | .endPass => false
  | .read_sensor => g.calledSensor
  | .below_40m => g.calledRadar
  | .engine_cutoff => g.calledCutoff

/-- The history after a state with these values. -/
def next (g : CallsThisPass) (call : SoftwareAction) (cbit : Bool) : CallsThisPass :=
  { hasPrev := true
    prevCbit := cbit
    calledSensor :=
      if g.softwareActed cbit then (decide (call ≠ .endPass) && (g.calledSensor || decide (call = .read_sensor)))
      else g.calledSensor
    calledRadar :=
      if g.softwareActed cbit then (decide (call ≠ .endPass) && (g.calledRadar || decide (call = .below_40m)))
      else g.calledRadar
    calledCutoff :=
      if g.softwareActed cbit then (decide (call ≠ .endPass) && (g.calledCutoff || decide (call = .engine_cutoff)))
      else g.calledCutoff }

end CallsThisPass

/-! # The machine of the program

The specification of the C program as a `Machine` of
`DarkCorners.ContractVerifier.Machine`: an automaton on the calls and returns
of the program. A person wrote it. The header for VeriFast is printed from
it, and `Architecture/Statements.lean` proves that a program that follows the machine
satisfies the statements of the function part. -/

/-- The driver functions: the functions of C with no body. -/
inductive Driver where
  | read_sensor
  | below_40m
  | engine_cutoff
  deriving DecidableEq, Repr

/-- The action of the software that is a call of this driver function. -/
def Driver.action : Driver → SoftwareAction
  | .read_sensor => .read_sensor
  | .below_40m => .below_40m
  | .engine_cutoff => .engine_cutoff

/-- The driver function of an action. `endPass` is the return of an entry
function, and it has none. -/
def SoftwareAction.driver? : SoftwareAction → Option Driver
  | .endPass => none
  | .read_sensor => some .read_sensor
  | .below_40m => some .below_40m
  | .engine_cutoff => some .engine_cutoff

/-- The read of one driver function in the present pass.

- `optional`: no call, and the pass needs no read. Only the pass of `init`
  starts with this value.
- `pending`: no call, and the pass needs the read.
- `open`: a call, and no return.
- `done`: a call, and the pass needs no more.

A pass has at most one call: a call is possible from `optional` and from
`pending` only. A pass is complete with `optional` or `done`. -/
inductive ReadStage where
  | optional
  | pending
  | open
  | done
  deriving DecidableEq, Repr, Fintype

/-- This pass has a call of the function. -/
def ReadStage.called : ReadStage → Bool
  | .open | .done => true
  | .optional | .pending => false

/-- The pass does not need a return of the function. -/
def ReadStage.complete : ReadStage → Bool
  | .optional | .done => true
  | .pending | .open => false

/-- The value after a call. -/
def ReadStage.afterCall : ReadStage → ReadStage
  | .optional => .done
  | .pending => .open
  | r => r

/-- The value after a return. -/
def ReadStage.afterReturn : ReadStage → ReadStage
  | .pending => .optional
  | .open => .done
  | r => r

@[simp] theorem ReadStage.pending_called : ReadStage.pending.called = false := rfl
@[simp] theorem ReadStage.pending_complete : ReadStage.pending.complete = false := rfl
@[simp] theorem ReadStage.afterCall_called (r : ReadStage) : r.afterCall.called = true := by cases r <;> rfl
@[simp] theorem ReadStage.afterCall_complete (r : ReadStage) : r.afterCall.complete = r.complete := by cases r <;> rfl
@[simp] theorem ReadStage.afterReturn_called (r : ReadStage) : r.afterReturn.called = r.called := by cases r <;> rfl
@[simp] theorem ReadStage.afterReturn_complete (r : ReadStage) : r.afterReturn.complete = true := by cases r <;> rfl

/-- The ghost of the machine: what the software has read and done.

- `sawContact`: a call of `read_sensor` returned true.
- `sawLow`: the last call of `below_40m` returned true.
- `cutThisPass`: this pass has a call of `engine_cutoff`.
- `sensor`, `radar`: the read of `read_sensor` and of `below_40m` in this
  pass.

`machRun_eq` in `Architecture/Statements.lean` proves that these fields say the same
as the ghosts of the statements of the function part (`SoftwareMemory`, `CallsThisPass`). -/
structure MachineState where
  sawContact : Bool := false
  sawLow : Bool := false
  cutThisPass : Bool := false
  sensor : ReadStage := .optional
  radar : ReadStage := .optional
  deriving DecidableEq, Repr

/-- The ghost of the machine at the start of the next pass. -/
def MachineState.nextPass : DesignKind → MachineState → MachineState
  | .latching, g => { sawContact := g.sawContact, sawLow := g.sawLow, sensor := .pending, radar := .pending }
  | .filtering, _ => { sensor := .pending, radar := .pending }

open DarkCorners.ContractVerifier in
/-- **The machine of the program**, for a design.
The program has one entry function after `init`, so the type of the entry
functions is `Unit`.

- At the return of an entry function, the pass ends (`leave`) and the next
  pass starts (`MachineState.nextPass`): the filtering design forgets `sawContact` and
  `sawLow`. The context has no phenomenon for the call of `step`, so the
  machine has this update at the return, and no update at the call
  (`enter`).
- A call of a driver function needs that the pass has no call of it before.
  A call of `engine_cutoff` needs `sawContact` and `sawLow` too.
- The return of an entry function needs a complete pass. -/
def machine (kind : DesignKind) : Machine Driver Unit Bool MachineState where
  first := {}
  leave g := g.nextPass kind
  call
    | .read_sensor, g => { g with sensor := g.sensor.afterCall }
    | .below_40m, g => { g with radar := g.radar.afterCall }
    | .engine_cutoff, g => { g with cutThisPass := true }
  ret
    | .read_sensor, r, g => { g with sawContact := g.sawContact || r, sensor := g.sensor.afterReturn }
    | .below_40m, r, g => { g with sawLow := r, radar := g.radar.afterReturn }
    | .engine_cutoff, _, g => g
  pre
    | .read_sensor, g => !g.sensor.called
    | .below_40m, g => !g.radar.called
    | .engine_cutoff, g => g.sawContact && g.sawLow && !g.cutThisPass
  done _ g := g.sensor.complete && g.radar.complete && (!(g.sawContact && g.sawLow) || g.cutThisPass)

/-- An entry function of the program. -/
inductive EntryFunction where
  | init
  | step
  deriving DecidableEq, Repr

/-- What the machine statement keeps: the two wires in the state before,
the function of the last action, the entry function of the present pass
(`init` until its return, then `step`), and the ghost of the machine.

All the fields, in the order in which a report prints the value:

| Field | From | Meaning |
|---|---|---|
| `hasPrev` | `PrevCallBit` | a state is before this one |
| `prevCbit` | `PrevCallBit` | the wire of the software in the state before |
| `prevRbit` | `PrevWireBits` | the wire of the drivers in the state before |
| `lastAction` | | the last action of the software |
| `entry` | | the entry function of the present pass |
| `state.sawContact` | `MachineState` | a call of `read_sensor` returned true |
| `state.sawLow` | `MachineState` | the last call of `below_40m` returned true |
| `state.cutThisPass` | `MachineState` | this pass has a call of `engine_cutoff` |
| `state.sensor` | `MachineState` | the read of `read_sensor` in this pass |
| `state.radar` | `MachineState` | the read of `below_40m` in this pass | -/
structure MachineHistory extends PrevWireBits where
  lastAction : SoftwareAction := .endPass
  entry : EntryFunction := .init
  state : MachineState := {}
  deriving DecidableEq, Repr

namespace MachineHistory

open DarkCorners.ContractVerifier

/-- The event of the machine for an action of the software: a call of a
driver function, or the return of the open entry function. -/
def machineEvent (g : MachineHistory) (call : SoftwareAction) : Event Driver Unit Bool :=
  match call.driver? with
  | some d => .call d
  | none => .leave (match g.entry with | .init => none | .step => some ())

/-- The events of the machine in the step to a state with these values of
the wires. The call of `step` is not here: no wire of this context has it. -/
def events (g : MachineHistory) (call : SoftwareAction) (cbit result rbit : Bool) : List (Event Driver Unit Bool) :=
  let fn := if g.softwareActed cbit then call else g.lastAction
  (if g.softwareActed cbit then [g.machineEvent call] else []) ++
    (if g.driverReturned rbit then
      match fn.driver? with
      | some d => [.ret d result]
      | none => []
    else [])

/-- The history after a state with these values of the wires. -/
def next (kind : DesignKind) (g : MachineHistory) (call : SoftwareAction) (cbit result rbit : Bool) : MachineHistory :=
  { hasPrev := true
    prevCbit := cbit
    prevRbit := rbit
    lastAction := if g.softwareActed cbit then call else g.lastAction
    entry := if g.softwareActed cbit && decide (call = .endPass) then .step else g.entry
    state := (machine kind).steps g.state (g.events call cbit result rbit) }

end MachineHistory

open DarkCorners.ContractVerifier in
/-- **The machine for the printer.** The ghost of VeriFast has Booleans
only: `sawContact`, `sawLow` and `cutThisPass`, and two for each read (the pass needs no
return of it, the pass has a call of it). Each expression has a proof
that it has the value of the function of `machine`. The header
`vf/gen_latch.h` or `vf/gen_filter.h` is printed from this value, and the
certificate of VeriFast is made from it. -/
def presentation (kind : DesignKind) : Presentation (machine kind) where
  module := match kind with | .latching => "latch" | .filtering => "filter"
  fields := [("sawContact", .bool), ("sawLow", .bool), ("readSensor", .bool), ("readRadar", .bool),
    ("cutThisPass", .bool), ("calledSensor", .bool), ("calledRadar", .bool)]
  values g := [g.sawContact, g.sawLow, g.sensor.complete, g.radar.complete, g.cutThisPass,
    g.sensor.called, g.radar.called]
  result r := .bool r
  entries := [()]
  drivers := [.read_sensor, .below_40m, .engine_cutoff]
  entry _ := "step"
  driver
    | .read_sensor => {
        name := "read_sensor"
        returns := some .bool
        pre := .not (.var 5)
        after := [.or (.var 0) .result, .var 1, .tt, .var 3, .var 4, .tt, .var 6]
        source := "this pass has no call of read_sensor before" }
    | .below_40m => {
        name := "below_40m"
        returns := some .bool
        pre := .not (.var 6)
        after := [.var 0, .result, .var 2, .tt, .var 4, .var 5, .tt]
        source := "this pass has no call of below_40m before" }
    | .engine_cutoff => {
        name := "engine_cutoff"
        pre := .and (.and (.var 0) (.var 1)) (.not (.var 4))
        after := [.var 0, .var 1, .var 2, .var 3, .tt, .var 5, .var 6]
        source := "seen and low, and this pass has no call of engine_cutoff before" }
  done _ := .and (.var 2) (.and (.var 3) (.imp (.and (.var 0) (.var 1)) (.var 4)))
  doneSource _ := "the pass is complete"
  enter _ :=
    match kind with
    | .latching => [.var 0, .var 1, .ff, .ff, .ff, .ff, .ff]
    | .filtering => [.ff, .ff, .ff, .ff, .ff, .ff, .ff]
  results := [true, false]
  pre_agrees := by
    cases kind <;> rintro (_ | _ | _) ⟨_ | _, _ | _, _ | _, _ | _ | _ | _, _ | _ | _ | _⟩ <;>
      rfl
  after_agrees := by
    cases kind <;>
      rintro (_ | _ | _) (_ | _) ⟨_ | _, _ | _, _ | _, _ | _ | _ | _, _ | _ | _ | _⟩ <;> rfl
  done_agrees := by
    cases kind <;> rintro (_ | _) ⟨_ | _, _ | _, _ | _, _ | _ | _ | _, _ | _ | _ | _⟩ <;> rfl
  enter_agrees := by
    cases kind <;> rintro _ ⟨_ | _, _ | _, _ | _, _ | _ | _ | _, _ | _ | _ | _⟩ <;> rfl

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
    g.driverReturned (s rbit) = true ∧ g.lastAction = SoftwareAction.read_sensor → s result = s sensor

/-- A return of `below_40m` has the value of `low`. -/
def returnsLow : Ltl Sig TimingHistory :=
  □ atom% fun g s =>
    g.driverReturned (s rbit) = true ∧ g.lastAction = SoftwareAction.below_40m → s result = s low

/-- At a return of `engine_cutoff`, the engines are shut down. -/
def returnsAfterCutoff : Ltl Sig TimingHistory :=
  □ atom% fun g s =>
    g.driverReturned (s rbit) = true ∧ g.lastAction = SoftwareAction.engine_cutoff → s cutoff = true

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
      g.1.pending = true ∧ g.1.lastAction = SoftwareAction.engine_cutoff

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

/-- The period ends only while no entry function is open, or in a
pass that has two calls of one driver function.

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
2. The statement is only for a pass with at most one call of each driver
   function. Reason: the processor is not fast for each program. The
   software must show that its passes have this form (`Function.pass_short`).
   A statement about the environment that holds while the machine keeps a
   statement is the assumption/guarantee form of Abadi and Lamport,
   "Conjoining Specifications" (1995). Here it is an ordinary statement of
   `W`, not the operator of that paper. -/
def passFits : Ltl TimingPart.Sig TimingHistory :=
  □ atom% fun g s =>
    g.ticked (s TimingPart.period) = true → g.waiting = true ∨ g.repeatedCall = true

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
      (cited "A period ends only while no entry function is open, or in a pass that has two calls of one driver function: a pass with at most one call of each driver function is inside one period."
        "Not from the report: an assumption of the example. It is the synchrony hypothesis of Benveniste and Berry (1991), for a pass with at most one call of each driver function: the pass is inside one cycle of the clock. The period is 10 ms (JPL D-18709, p. 118: 'sampled at 100-Hz rate'). A timing analysis of the binary supports it.")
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
    FunctionHistory.next .latching g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The history of the function part, for the filtering design. -/
def filterStep : GStep FunctionPart.Sig FunctionHistory :=
  gstep% (init := {}) fun g s _ =>
    FunctionHistory.next .filtering g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- A call of `engine_cutoff` needs `sawContact` and `sawLow`. -/
def prohibition : Ltl FunctionPart.Sig FunctionHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true ∧ s FunctionPart.call = SoftwareAction.engine_cutoff →
      g.memory.sawContact = true ∧ g.memory.sawLow = true

/-- The return of an entry function needs a complete pass: the two reads,
and the command if `seen` and `low` are true. The first ghost has the two
reads, so `init` needs no call. -/
def passComplete : Ltl FunctionPart.Sig FunctionHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true ∧ s FunctionPart.call = SoftwareAction.endPass →
      g.memory.readSensor = true ∧ g.memory.readRadar = true ∧
        (g.memory.sawContact = true ∧ g.memory.sawLow = true → g.memory.cutThisPass = true)

/-- The calls of the present pass, in the context of the function part. -/
def passStep : GStep FunctionPart.Sig CallsThisPass :=
  gstep% (init := {}) fun g s _ => CallsThisPass.next g (s FunctionPart.call) (s FunctionPart.cbit)

/-- A pass has at most one call of each driver function: a call of a driver
function needs that this pass has no call of it before. -/
def passShort : Ltl FunctionPart.Sig CallsThisPass :=
  □ atom% fun g s =>
    (g.softwareActed (s FunctionPart.cbit) = true ∧ s FunctionPart.call = SoftwareAction.read_sensor →
      g.calledSensor = false) ∧
    (g.softwareActed (s FunctionPart.cbit) = true ∧ s FunctionPart.call = SoftwareAction.below_40m →
      g.calledRadar = false) ∧
    (g.softwareActed (s FunctionPart.cbit) = true ∧ s FunctionPart.call = SoftwareAction.engine_cutoff →
      g.calledCutoff = false)

/-- The history of the machine statement, for the latching design. -/
def latchMachineStep : GStep FunctionPart.Sig MachineHistory :=
  gstep% (init := {}) fun g s _ =>
    MachineHistory.next .latching g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The history of the machine statement, for the filtering design. -/
def filterMachineStep : GStep FunctionPart.Sig MachineHistory :=
  gstep% (init := {}) fun g s _ =>
    MachineHistory.next .filtering g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The program follows the machine of the latching design: each action of
the software has the guard of the machine. -/
def latchFollows : Ltl FunctionPart.Sig MachineHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true →
      (machine .latching).allows g.state (g.machineEvent (s FunctionPart.call)) = true

/-- The program follows the machine of the filtering design. -/
def filterFollows : Ltl FunctionPart.Sig MachineHistory :=
  □ atom% fun g s =>
    g.softwareActed (s FunctionPart.cbit) = true →
      (machine .filtering).allows g.state (g.machineEvent (s FunctionPart.call)) = true

/-- The statements of the function part. `pass_short` is for the two
designs. The others are for one design each. `latch_machine` and
`filter_machine` are the machine statements: the specification of the C
program. `Architecture/Statements.lean` proves that each one gives the three statements
of its design. -/
inductive Function where
  | latch_cut_needs_reading
  | latch_pass_complete
  | filter_cut_needs_reading
  | filter_pass_complete
  | pass_short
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
  | .pass_short => .formal
      (cited "In one pass, the software calls each of read_sensor, below_40m and engine_cutoff at most one time."
        "Not from the report: an assumption of the example about the form of an entry function. Schedule.pass_fits is about a pass of this form.")
      (.ghosted passStep passShort)
  | .latch_machine => .formal
      (cited "The program follows the machine of the latching design (machine latching): each call of a driver function and each return of an entry function has the guard of the machine, for the ghost of the machine after the events before."
        "Not from the report: it is the specification of the C program latch.c. The header gen_latch.h has it as contracts.")
      (.ghosted latchMachineStep latchFollows)
  | .filter_machine => .formal
      (cited "The program follows the machine of the filtering design (machine filtering): each call of a driver function and each return of an entry function has the guard of the machine, for the ghost of the machine after the events before."
        "Not from the report: it is the specification of the C program filter.c. The header gen_filter.h has it as contracts.")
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
  /-- How the C program and the ghost state of VeriFast are a behavior. -/
  | harness
  /-- The tool has the correct model of the language. -/
  | c_semantics
  /-- The contracts of the generated header say the machine statement. -/
  | contracts
  deriving DecidableEq, Repr, Fintype

/-- The platform statements, in the context of the function part. -/
def FunctionPart.toolStmt : Table Tool (Stmt FunctionPart.Sig (Temporal FunctionPart.Sig))
  | .harness => .informal
      (cited "The platform calls the function init of the generated header one time, with the global variables of the program at their first values. This call is the first state. After the return of init, the platform calls the function step again and again, each call after the return of the call before. Nothing changes the variables of the program from a return of an entry function to the next call. The return of an entry function by the program is one step that changes cbit, with endPass as call. Each call of a driver function by the program is one step that changes cbit, with that function as call, in the order of the program. The value that the call returns in the program is result at the step that changes rbit. The software changes cbit in no other step. At each call of an entry function, at each call of a driver function and after each return, the ghost predicate st of the generated header has the values of the ghost of the machine."
      "Not from the report: it describes the generated header of this example. The form init, then step again and again, is that of Erbsen and others (PLDI 2021), section 5.2.")
      "harness" "the generated header gen_latch.h or gen_filter.h"
      {FunctionPart.call, FunctionPart.cbit, FunctionPart.result, FunctionPart.rbit}
  | .c_semantics => .informal
      (cited "The platform runs C as VeriFast models it."
      "Not from the report: it is the trust in VeriFast.")
      "c_semantics" "VeriFast 26.10, symbolic execution of C"
      {FunctionPart.call, FunctionPart.cbit}
  | .contracts => .informal
      (cited "The contracts of the generated header say the machine statement: if a program has these contracts and the platform calls its entry functions as the harness statement says, then at each call of a driver function and at each return of an entry function the guard of the machine is true, for the ghost of the machine after the events before."
      "Not from the report: it is the trust in the printer of the header (DarkCorners.ContractVerifier.Presentation.header) and in the form of the contracts. Lean proves that each printed expression has the value of the function of the machine (Architecture.presentation). No proof connects the text of the header and the machine.")
      "contracts" "the generated header gen_latch.h or gen_filter.h, and Architecture.presentation"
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

private theorem FunctionHistory.next_settles (kind : DesignKind) (g : FunctionHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    FunctionHistory.next kind (FunctionHistory.next kind g call cbit result rbit) call cbit result rbit =
      FunctionHistory.next kind g call cbit result rbit := by
  simp [FunctionHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned]

private theorem CallsThisPass.next_settles (g : CallsThisPass) (call : SoftwareAction) (cbit : Bool) :
    (g.next call cbit).next call cbit = g.next call cbit := by
  simp [CallsThisPass.next, PrevCallBit.softwareActed]

private theorem hist_settles : hist.OneState ∧ hist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => TimingHistory.next_settles g _ _ _ _⟩

private theorem engineHist_settles : engineHist.OneState ∧ engineHist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Prod.ext (TimingHistory.next_settles g.1 _ _ _ _) rfl⟩

private theorem TimingPart.hist_settles : TimingPart.hist.OneState ∧ TimingPart.hist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => TimingHistory.next_settles g _ _ _ _⟩

private theorem latchStep_settles : latchStep.OneState ∧ latchStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => FunctionHistory.next_settles .latching g _ _ _ _⟩

private theorem filterStep_settles : filterStep.OneState ∧ filterStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => FunctionHistory.next_settles .filtering g _ _ _ _⟩

private theorem MachineHistory.next_settles (kind : DesignKind) (g : MachineHistory) (call : SoftwareAction) (cbit result rbit : Bool) :
    MachineHistory.next kind (MachineHistory.next kind g call cbit result rbit) call cbit result rbit =
      MachineHistory.next kind g call cbit result rbit := by
  simp [MachineHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned, MachineHistory.events]

private theorem latchMachineStep_settles : latchMachineStep.OneState ∧ latchMachineStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => MachineHistory.next_settles .latching g _ _ _ _⟩

private theorem filterMachineStep_settles : filterMachineStep.OneState ∧ filterMachineStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => MachineHistory.next_settles .filtering g _ _ _ _⟩

private theorem passStep_settles : passStep.OneState ∧ passStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => CallsThisPass.next_settles g _ _⟩

/-- Proves `Action.Quiet st a`: after the update with the same state, the
ghost sees no event. -/
macro "quiet" : tactic =>
  `(tactic| (intro g s _; simp [hist, engineHist, TimingPart.hist, latchStep, filterStep,
    passStep, latchMachineStep, filterMachineStep, TimingHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned,
    TimingHistory.ticked, FunctionHistory.next, PrevCallBit.softwareActed, PrevWireBits.driverReturned, CallsThisPass.next, PrevCallBit.softwareActed, MachineHistory.next,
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
  · stutter_closed passStep_settles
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
give the design. `Schedule.pass_fits` is used there, with
`Function.pass_short`. -/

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
  R := {↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete,
    ↑Function.pass_short}

/-- Its specification: the three statements. The machine problem has them
as its requirements. -/
def Architecture.FunctionPart.reviewed.solution : Solution FunctionPart.ctx.K where
  name := "reviewed_function"
  S := {↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete,
    ↑Function.pass_short}

/-- The function part of the latching design, in its context. The naive
development uses it. With the reviewed domain knowledge it is not adequate:
see `latch_not_adequate`. -/
def Architecture.FunctionPart.latch : Problem FunctionPart.ctx where
  name := "latch_function"
  machine := {.software}
  W := ∅
  R := {↑Function.latch_cut_needs_reading, ↑Function.latch_pass_complete,
    ↑Function.pass_short}

/-- Its specification: the three statements. The machine problem has them
as its requirements. -/
def Architecture.FunctionPart.latch.solution : Solution FunctionPart.ctx.K where
  name := "latch_function"
  S := {↑Function.latch_cut_needs_reading, ↑Function.latch_pass_complete,
    ↑Function.pass_short}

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
