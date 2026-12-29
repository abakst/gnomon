module

public import DarkCorners.ContractVerifier.Presentation
public import Examples.LanderSteps.Architecture.Phenomena

/-!
# lander with steps: the ghosts of the software, and what the two designs share

The types of the ghosts, and the definitions that the shared proofs use. The
two designs are in `Architecture/Designs/`: each one has its own start of a
pass, its own machine and its own histories, with no parameter.

`Architecture/Model.lean` has the statements. It selects the definitions of
one design for each statement.
-/

@[expose] public section

open DarkCorners

namespace LanderSteps.Architecture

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

/-- **What the shared proofs need from a design.** The two designs differ in
one thing: what the software has at the start of a pass (`nextPass`). The
proofs that are the same for the two designs are about the definitions of
this file, which have a design as a parameter: `SoftwareMemory.afterCall`,
`FunctionHistory.next`, `machine` and `MachineHistory.next`.

No statement of the example has a definition with this parameter. Each
design has its own definitions, with no parameter, in
`Architecture/Designs/Filtering.lean` and `Architecture/Designs/Latching.lean`.
A reviewer reads those. Each one has a proof that it is equal to the
definition of this file for its design.

- `nextPass`: the ghost at the start of the next pass.
- `sensor`, `radar`, `cut`: a pass starts with no return of `read_sensor`, no
  return of `below_40m`, and no call of `engine_cutoff`. -/
structure Design where
  nextPass : SoftwareMemory → SoftwareMemory
  sensor : ∀ g, (nextPass g).readSensor = false
  radar : ∀ g, (nextPass g).readRadar = false
  cut : ∀ g, (nextPass g).cutThisPass = false

/-- No pass starts with a return of `read_sensor`. -/
@[simp] theorem Design.nextPass_readSensor (design : Design) (g : SoftwareMemory) :
    (design.nextPass g).readSensor = false := design.sensor g

/-- No pass starts with a return of `below_40m`. -/
@[simp] theorem Design.nextPass_readRadar (design : Design) (g : SoftwareMemory) :
    (design.nextPass g).readRadar = false := design.radar g

/-- No pass starts with a call of `engine_cutoff`. -/
@[simp] theorem Design.nextPass_cut (design : Design) (g : SoftwareMemory) :
    (design.nextPass g).cutThisPass = false := design.cut g

/-- The ghost after the step of a call. At the return of an entry function
(`endPass`) the next pass starts. -/
def SoftwareMemory.afterCall (design : Design) (g : SoftwareMemory) : SoftwareAction → SoftwareMemory
  | .endPass => design.nextPass g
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
def FunctionHistory.next (design : Design) (g : FunctionHistory) (call : SoftwareAction) (cbit result rbit : Bool) : FunctionHistory :=
  let fn := if g.softwareActed cbit then call else g.lastAction
  let st := if g.softwareActed cbit then g.memory.afterCall design call else g.memory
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
the sequence of the events. This record keeps the pending call. Reason: the update of a ghost reads one state, and no
statement reads more.

- `hasPrev`, `prevCbit`, `prevRbit`: the fields of `PrevWireBits`. `period`: the wire of the
  clock in the state before.
- `pending`: a call of a driver function is pending, or no entry function is
  open (the action `finish` is pending). `fn` is the function, or `endPass`.
  A pass ends at the return of an entry function. -/
structure TimingHistory extends PrevWireBits where
  period : Bool := false
  pending : Bool := false
  lastAction : SoftwareAction := .endPass
  deriving DecidableEq, Repr

namespace TimingHistory

/-- The step to this state is a tick. -/
def ticked (g : TimingHistory) (period : Bool) : Bool := g.hasPrev && (period != g.period)

/-- No entry function is open: the software returned, and no tick came
after. -/
def waiting (g : TimingHistory) : Bool := g.pending && decide (g.lastAction = .endPass)

/-- A call of a driver function is pending. -/
def busy (g : TimingHistory) : Bool := g.pending && !decide (g.lastAction = .endPass)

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
    lastAction := if g.softwareActed cbit then call else g.lastAction }

end TimingHistory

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

open DarkCorners.ContractVerifier in
/-- **The machine of the program**, for a design. The proofs use it. The
machine that a reviewer reads is `Filtering.machine` or `Latching.machine`.
The program has one entry function after `init`, so the type of the entry
functions is `Unit`.

- The ghost of the machine is the ghost of the function part:
  `SoftwareMemory`.
- At the return of an entry function, the pass ends (`leave`) and the next
  pass starts (`Design.nextPass`): the filtering design forgets
  `sawContact` and `sawLow`. The context has no phenomenon for the call of
  `step`, so the machine has this update at the return, and no update at the
  call (`enter`).
- A call of `engine_cutoff` needs `sawContact` and `sawLow`. A call of a
  read function needs nothing: the machine does not count the calls of a
  pass.
- The return of an entry function needs a complete pass. -/
def machine (design : Design) : Machine Driver Unit Bool SoftwareMemory where
  first := {}
  leave g := design.nextPass g
  call d g := g.afterCall design d.action
  ret d r g := g.afterReturn d.action r
  pre
    | .engine_cutoff, g => g.sawContact && g.sawLow
    | _, _ => true
  done _ g := g.readSensor && g.readRadar && (!(g.sawContact && g.sawLow) || g.cutThisPass)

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
| `state.sawContact` | `SoftwareMemory` | a call of `read_sensor` returned true |
| `state.sawLow` | `SoftwareMemory` | the last call of `below_40m` returned true |
| `state.readSensor` | `SoftwareMemory` | this pass has a return of `read_sensor` |
| `state.readRadar` | `SoftwareMemory` | this pass has a return of `below_40m` |
| `state.cutThisPass` | `SoftwareMemory` | this pass has a call of `engine_cutoff` | -/
structure MachineHistory extends PrevWireBits where
  lastAction : SoftwareAction := .endPass
  entry : EntryFunction := .init
  state : SoftwareMemory := {}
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
def next (design : Design) (g : MachineHistory) (call : SoftwareAction) (cbit result rbit : Bool) : MachineHistory :=
  { hasPrev := true
    prevCbit := cbit
    prevRbit := rbit
    lastAction := if g.softwareActed cbit then call else g.lastAction
    entry := if g.softwareActed cbit && decide (call = .endPass) then .step else g.entry
    state := (machine design).steps g.state (g.events call cbit result rbit) }

end MachineHistory

end LanderSteps.Architecture
