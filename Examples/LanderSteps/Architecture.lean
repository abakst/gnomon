import DarkCorners.ContractVerifier.Presentation
import Examples.LanderSteps.Model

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
| an entry function returns | the software | a change of `cbit`, with `finish` as `call` |
| the software calls a driver function | the software | a change of `cbit`, with the function as `call` |
| a driver function returns | the drivers | a change of `rbit`, with the value as `result` |

The first state is inside `init`: the platform has called it, and it has not
returned. So the call of `init` is no step.

The interface is the procedure interface of Abadi, Lamport and Merz, "A TLA
Solution to the RPC-Memory Specification Problem" (1996), section 1: a
channel with four wires.

| Wire | Controlled by | In the source |
|---|---|---|
| `call` | the software | `arg`: the function, or `finish` |
| `cbit` | the software | `cbit`: the software changes it to issue a call or to return |
| `result` | the drivers | `res`: the value that the call returns |
| `rbit` | the drivers | `rbit`: the drivers change it to return |

**Differences from the source.**

1. The software also returns on the channel: the value `finish` of `call` is
   the return of the open entry function. The platform answers it at the next
   tick, with the next call of `step`. Reason: the source has one direction
   of calls. Here the platform calls the software, and the software calls the
   drivers. This example has one entry function after `init`, so the channel
   needs no wire for the name of the entry function.
2. There a call is pending when `cbit` and `rbit` are different, and the
   first state has no pending call. In the game the environment selects the
   first state, and no statement that a rule introduces can limit it. So here
   a call is pending by the history of the steps (`Hist`): a call is a change
   of `cbit`, and a return is a change of `rbit`. The first state has an
   empty history. This is "pending" of Herlihy and Wing, "Linearizability"
   (1990), section 2.1: an invocation with no matching response after it. A
   change of `call` or of `result` alone is no event.

**No entry function is open** from a return of an entry function to the next
tick. The history has this as "the action `finish` is pending" (`Hist.waiting`).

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

A statement about calls has a ghost: `Calls` and `Pass` for the function
part, `Hist` for the others. A ghost is not a phenomenon.

**The function part is an automaton on the events of the software.** The
ghost is the state. Each event has an update of the ghost (`St.call`,
`St.ret`, `Pass.next`), and each event of the software has a guard: what the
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
(`timing_design` in `Adequacy.lean`). So the platform calls `step` only after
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
  deriving DecidableEq, Repr

instance : Fintype Dom :=
  ⟨{.body, .legs, .radar, .engine, .drivers, .clock, .software}, by intro d; cases d <;> decide⟩

instance : KeyName Dom := .ofRepr

/-- An action of the software on the channel: the return of the open entry
function (`finish`), or a call of a driver function. -/
inductive Fn where
  /-- The return of the open entry function, `init` or `step`. The pass
  ends. The platform answers at the next tick, with a call of `step`. -/
  | finish
  /-- `read_sensor()`: it returns the value of `sensor`. -/
  | read_sensor
  /-- `below_40m()`: it returns the value of `low`. -/
  | below_40m
  /-- `engine_cutoff()`: the command to shut the engines down. -/
  | engine_cutoff
  deriving DecidableEq, Repr

inductive EnginePhen where
  | cutoff
  deriving DecidableEq, Repr

inductive DriversPhen where
  | result
  | rbit
  deriving DecidableEq, Repr

inductive ClockPhen where
  | period
  deriving DecidableEq, Repr

inductive SoftwarePhen where
  | call
  | cbit
  deriving DecidableEq, Repr

instance : Fintype EnginePhen := ⟨{.cutoff}, by intro p; cases p; decide⟩
instance : Fintype DriversPhen := ⟨{.result, .rbit}, by intro p; cases p <;> decide⟩
instance : Fintype ClockPhen := ⟨{.period}, by intro p; cases p; decide⟩
instance : Fintype SoftwarePhen := ⟨{.call, .cbit}, by intro p; cases p <;> decide⟩

/-- The phenomena that a domain controls. -/
abbrev PhenOf : Dom → Type
  | .body => BodyPhen
  | .legs => LegsPhen
  | .radar => RadarPhen
  | .engine => EnginePhen
  | .drivers => DriversPhen
  | .clock => ClockPhen
  | .software => SoftwarePhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype BodyPhen)
  | .legs => inferInstanceAs (Fintype LegsPhen)
  | .radar => inferInstanceAs (Fintype RadarPhen)
  | .engine => inferInstanceAs (Fintype EnginePhen)
  | .drivers => inferInstanceAs (Fintype DriversPhen)
  | .clock => inferInstanceAs (Fintype ClockPhen)
  | .software => inferInstanceAs (Fintype SoftwarePhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq BodyPhen)
  | .legs => inferInstanceAs (DecidableEq LegsPhen)
  | .radar => inferInstanceAs (DecidableEq RadarPhen)
  | .engine => inferInstanceAs (DecidableEq EnginePhen)
  | .drivers => inferInstanceAs (DecidableEq DriversPhen)
  | .clock => inferInstanceAs (DecidableEq ClockPhen)
  | .software => inferInstanceAs (DecidableEq SoftwarePhen)

/-- The type of the values of each phenomenon: `call` is a driver function,
and each other phenomenon is a Boolean. -/
abbrev Val : (d : Dom) → PhenOf d → Type
  | .software, .call => Fn
  | .software, .cbit => Bool
  | .body, _ => Bool
  | .legs, _ => Bool
  | .radar, _ => Bool
  | .engine, _ => Bool
  | .drivers, _ => Bool
  | .clock, _ => Bool

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .software, .call => ⟨.finish⟩
  | .software, .cbit => ⟨false⟩
  | .body, _ => ⟨false⟩
  | .legs, _ => ⟨false⟩
  | .radar, _ => ⟨false⟩
  | .engine, _ => ⟨false⟩
  | .drivers, _ => ⟨false⟩
  | .clock, _ => ⟨false⟩

def phenName : (d : Dom) → PhenOf d → String
  | .body, p => LanderSteps.phenName .body p
  | .legs, p => LanderSteps.phenName .legs p
  | .radar, p => LanderSteps.phenName .radar p
  | .engine, .cutoff => "cutoff"
  | .drivers, .result => "result"
  | .drivers, .rbit => "rbit"
  | .clock, .period => "period"
  | .software, .call => "call"
  | .software, .cbit => "cbit"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .body, p => LanderSteps.phenDesignation .body p
  | .legs, p => LanderSteps.phenDesignation .legs p
  | .radar, p => LanderSteps.phenDesignation .radar p
  | .engine, .cutoff => ⟨"the descent engines are shut down"⟩
  | .drivers, .result => ⟨"the value that the last call of a driver function returned"⟩
  | .drivers, .rbit => ⟨"the return wire: the drivers change the value to return from a call"⟩
  | .clock, .period => ⟨"the period of the control cycle: the value changes when a period ends (a tick). At a tick the platform calls the entry function step"⟩
  | .software, .call => ⟨"the last action of the flight software on the channel: the driver function that it called, or finish for the return of the entry function"⟩
  | .software, .cbit => ⟨"the call wire: the flight software changes the value to call a driver function or to return from the entry function"⟩

/-- The signature of each domain. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := Val d
    designation := phenDesignation d }

/-- The context diagram.

    legs ──sensor──┐
    radar ──low────┤
                   drivers ══ call, cbit, result, rbit ══ software
    body ──cutoff── engine                 clock ──period── software

The software sees `result`, `rbit` and `period`. It does not see `sensor`,
`low` and `cutoff`. The drivers, the clock and the engines see the calls. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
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

- `seen`: a call of `read_sensor` returned true. The filtering design
  forgets it at the return of an entry function.
- `low`: the last call of `below_40m` returned true. The filtering design
  forgets it at the return of an entry function.
- `readSensor`, `readRadar`: this pass has a return of `read_sensor`, of
  `below_40m`.
- `cut`: this pass has a call of `engine_cutoff`.

At the first moment `init` is open, and the ghost has the two reads: `init`
needs no call of a driver function before its return. -/
structure St where
  seen : Bool := false
  low : Bool := false
  readSensor : Bool := true
  readRadar : Bool := true
  cut : Bool := false
  deriving DecidableEq, Repr

/-- The ghost after the step of a call. `keep` is true for the latching
design: it keeps `seen` and `low` from one pass to the next. -/
def St.call (keep : Bool) (g : St) : Fn → St
  | .finish => ⟨keep && g.seen, keep && g.low, false, false, false⟩
  | .read_sensor => g
  | .below_40m => g
  | .engine_cutoff => { g with cut := true }

/-- The ghost after the step of a return, with the returned value. -/
def St.ret (g : St) (f : Fn) (result : Bool) : St :=
  match f with
  | .finish => g
  | .read_sensor => { g with seen := g.seen || result, readSensor := true }
  | .below_40m => { g with low := result, readRadar := true }
  | .engine_cutoff => g

/-- The history that the function part keeps: the two wires in the state
before, the function of the last call, and the ghost `St`. `started` is false
at the first state only: no step is before it. -/
structure Calls where
  started : Bool := false
  cbit : Bool := false
  rbit : Bool := false
  fn : Fn := .finish
  st : St := {}
  deriving DecidableEq, Repr

/-- The step to this state is a call: `cbit` changed. -/
def Calls.called (g : Calls) (cbit : Bool) : Bool := g.started && (cbit != g.cbit)

/-- The step to this state is a return: `rbit` changed. -/
def Calls.returned (g : Calls) (rbit : Bool) : Bool := g.started && (rbit != g.rbit)

/-- The history after a state with these values of the wires. -/
def Calls.next (keep : Bool) (g : Calls) (call : Fn) (cbit result rbit : Bool) : Calls :=
  let fn := if g.called cbit then call else g.fn
  let st := if g.called cbit then g.st.call keep call else g.st
  { started := true
    cbit := cbit
    rbit := rbit
    fn := fn
    st := if g.returned rbit then st.ret fn result else st }

/-- The history of the calls against the clock: a history of Herlihy and
Wing, "Linearizability" (1990), section 2.1, with only what the statements
read. An invocation is a change of `cbit`, and a response is a change of
`rbit`. The return of an entry function is a change of `cbit` with `finish`,
and the next tick ends it. **Difference:** the source keeps
the sequence of the events. This record keeps the pending call and the calls
of the present pass. Reason: the update of a ghost reads one state, and no
statement reads more.

- `started`, `cbit`, `rbit`, `period`: as for `Calls`.
- `pending`: a call of a driver function is pending, or no entry function is
  open (the action `finish` is pending). `fn` is the function, or `finish`.
- `sensorRead`, `radarRead`, `cut`: this pass has a call of `read_sensor`, of
  `below_40m`, of `engine_cutoff`. A pass ends at the return of an entry function.
- `long`: this pass has two calls of one driver function. -/
structure Hist where
  started : Bool := false
  cbit : Bool := false
  rbit : Bool := false
  period : Bool := false
  pending : Bool := false
  fn : Fn := .finish
  sensorRead : Bool := false
  radarRead : Bool := false
  cut : Bool := false
  long : Bool := false
  deriving DecidableEq, Repr

namespace Hist

/-- The step to this state is a call. -/
def called (g : Hist) (cbit : Bool) : Bool := g.started && (cbit != g.cbit)

/-- The step to this state is a return of the drivers. -/
def returned (g : Hist) (rbit : Bool) : Bool := g.started && (rbit != g.rbit)

/-- The step to this state is a tick. -/
def ticked (g : Hist) (period : Bool) : Bool := g.started && (period != g.period)

/-- No entry function is open: the software returned, and no tick came
after. -/
def waiting (g : Hist) : Bool := g.pending && decide (g.fn = .finish)

/-- A call of a driver function is pending. -/
def busy (g : Hist) : Bool := g.pending && !decide (g.fn = .finish)

/-- This pass has a call of the function before. -/
def repeats (g : Hist) : Fn → Bool
  | .finish => false
  | .read_sensor => g.sensorRead
  | .below_40m => g.radarRead
  | .engine_cutoff => g.cut

/-- The history after a state with these values. A return of the drivers
ends a call that they answer. A tick ends the time with no open entry
function: the platform calls `step`. -/
def next (g : Hist) (call : Fn) (cbit rbit period : Bool) : Hist :=
  { started := true
    cbit := cbit
    rbit := rbit
    period := period
    pending :=
      if g.called cbit then true
      else if (g.returned rbit && !decide (g.fn = .finish)) ||
          (g.ticked period && decide (g.fn = .finish)) then false
      else g.pending
    fn := if g.called cbit then call else g.fn
    sensorRead :=
      if g.called cbit then (decide (call ≠ .finish) && (g.sensorRead || decide (call = .read_sensor)))
      else g.sensorRead
    radarRead :=
      if g.called cbit then (decide (call ≠ .finish) && (g.radarRead || decide (call = .below_40m)))
      else g.radarRead
    cut :=
      if g.called cbit then (decide (call ≠ .finish) && (g.cut || decide (call = .engine_cutoff)))
      else g.cut
    long :=
      if g.called cbit then (decide (call ≠ .finish) && (g.long || g.repeats call))
      else g.long }

end Hist

/-- The calls of the present pass, with no clock: the fields of `Hist` that
the function part can keep. Its update reads `call` and `cbit` only.

- `started`, `cbit`: as for `Calls`.
- `sensor`, `radar`, `cut`: this pass has a call of `read_sensor`, of
  `below_40m`, of `engine_cutoff`. A pass ends at the return of an entry function.

`Statements.lean` proves that these fields are equal to those of `Hist` at
each instant (`passRun_eq`). -/
structure Pass where
  started : Bool := false
  cbit : Bool := false
  sensor : Bool := false
  radar : Bool := false
  cut : Bool := false
  deriving DecidableEq, Repr

namespace Pass

/-- The step to this state is a call. -/
def called (g : Pass) (cbit : Bool) : Bool := g.started && (cbit != g.cbit)

/-- This pass has a call of the function before. -/
def repeats (g : Pass) : Fn → Bool
  | .finish => false
  | .read_sensor => g.sensor
  | .below_40m => g.radar
  | .engine_cutoff => g.cut

/-- The history after a state with these values. -/
def next (g : Pass) (call : Fn) (cbit : Bool) : Pass :=
  { started := true
    cbit := cbit
    sensor :=
      if g.called cbit then (decide (call ≠ .finish) && (g.sensor || decide (call = .read_sensor)))
      else g.sensor
    radar :=
      if g.called cbit then (decide (call ≠ .finish) && (g.radar || decide (call = .below_40m)))
      else g.radar
    cut :=
      if g.called cbit then (decide (call ≠ .finish) && (g.cut || decide (call = .engine_cutoff)))
      else g.cut }

end Pass

/-! # The machine of the program

The specification of the C program as a `Machine` of
`DarkCorners.ContractVerifier.Machine`: an automaton on the calls and returns
of the program. A person wrote it. The header for VeriFast is printed from
it, and `Statements.lean` proves that a program that follows the machine
satisfies the statements of the function part. -/

/-- The driver functions: the functions of C with no body. -/
inductive Driver where
  | read_sensor
  | below_40m
  | engine_cutoff
  deriving DecidableEq, Repr

/-- The action of the software that is a call of this driver function. -/
def Driver.fn : Driver → Fn
  | .read_sensor => .read_sensor
  | .below_40m => .below_40m
  | .engine_cutoff => .engine_cutoff

/-- The driver function of an action. `finish` is the return of an entry
function, and it has none. -/
def Fn.driver? : Fn → Option Driver
  | .finish => none
  | .read_sensor => some .read_sensor
  | .below_40m => some .below_40m
  | .engine_cutoff => some .engine_cutoff

/-- The ghost of the machine: `St`, and the calls of the present pass
(`sensor`, `radar`, `cut`: this pass has a call of `read_sensor`, of
`below_40m`, of `engine_cutoff`). -/
structure Run where
  st : St := {}
  sensor : Bool := false
  radar : Bool := false
  cut : Bool := false
  deriving DecidableEq, Repr

open DarkCorners.ContractVerifier in
/-- **The machine of the program.** `keep` is true for the latching design.
The program has one entry function after `init`, so the type of the entry
functions is `Unit`.

- At the return of an entry function, the pass ends (`leave`): the ghost has
  no read and no call, and the filtering design forgets `seen` and `low`.
  The context has no phenomenon for the call of `step`, so the machine has
  this update at the return, and no update at the call (`enter`).
- A call of a driver function needs that the pass has no call of it before.
  A call of `engine_cutoff` needs `seen` and `low` too.
- The return of an entry function needs a complete pass. -/
def machine (keep : Bool) : Machine Driver Unit Bool Run where
  first := {}
  leave g := { st := g.st.call keep .finish }
  call
    | .read_sensor, g => { g with sensor := true }
    | .below_40m, g => { g with radar := true }
    | .engine_cutoff, g => { g with st := g.st.call keep .engine_cutoff, cut := true }
  ret d r g := { g with st := g.st.ret d.fn r }
  pre
    | .read_sensor, g => !g.sensor
    | .below_40m, g => !g.radar
    | .engine_cutoff, g => g.st.seen && g.st.low && !g.cut
  done _ g := g.st.readSensor && g.st.readRadar && (!(g.st.seen && g.st.low) || g.st.cut)

/-- What the machine statement keeps: the two wires in the state before,
the function of the last action, if `init` is open, and the ghost of the
machine. `started` is false at the first state only. -/
structure MHist where
  started : Bool := false
  cbit : Bool := false
  rbit : Bool := false
  fn : Fn := .finish
  inInit : Bool := true
  run : Run := {}
  deriving DecidableEq, Repr

namespace MHist

open DarkCorners.ContractVerifier

/-- The step to this state has an action of the software: `cbit` changed. -/
def called (g : MHist) (cbit : Bool) : Bool := g.started && (cbit != g.cbit)

/-- The step to this state has a return of the drivers: `rbit` changed. -/
def returned (g : MHist) (rbit : Bool) : Bool := g.started && (rbit != g.rbit)

/-- The event of the machine for an action of the software: a call of a
driver function, or the return of the open entry function. -/
def act (g : MHist) (call : Fn) : Event Driver Unit Bool :=
  match call.driver? with
  | some d => .call d
  | none => .leave (if g.inInit then none else some ())

/-- The events of the machine in the step to a state with these values of
the wires. The call of `step` is not here: no wire of this context has it. -/
def events (g : MHist) (call : Fn) (cbit result rbit : Bool) : List (Event Driver Unit Bool) :=
  let fn := if g.called cbit then call else g.fn
  (if g.called cbit then [g.act call] else []) ++
    (if g.returned rbit then
      match fn.driver? with
      | some d => [.ret d result]
      | none => []
    else [])

/-- The history after a state with these values of the wires. -/
def next (keep : Bool) (g : MHist) (call : Fn) (cbit result rbit : Bool) : MHist :=
  { started := true
    cbit := cbit
    rbit := rbit
    fn := if g.called cbit then call else g.fn
    inInit := g.inInit && !(g.called cbit && decide (call = .finish))
    run := (machine keep).steps g.run (g.events call cbit result rbit) }

end MHist

open DarkCorners.ContractVerifier in
/-- **The machine for the printer.** The ghost of VeriFast has the five
fields of `St` and the three calls of the pass. Each expression has a proof
that it has the value of the function of `machine`. The header
`vf/gen_latch.h` or `vf/gen_filter.h` is printed from this value, and the
certificate of VeriFast is made from it. -/
def presentation (keep : Bool) : Presentation (machine keep) where
  module := if keep then "latch" else "filter"
  fields := [("seen", .bool), ("low", .bool), ("readSensor", .bool), ("readRadar", .bool),
    ("cut", .bool), ("calledSensor", .bool), ("calledRadar", .bool), ("calledCutoff", .bool)]
  values g := [g.st.seen, g.st.low, g.st.readSensor, g.st.readRadar, g.st.cut,
    g.sensor, g.radar, g.cut]
  result r := .bool r
  entries := [()]
  drivers := [.read_sensor, .below_40m, .engine_cutoff]
  entry _ := "step"
  driver
    | .read_sensor => {
        name := "read_sensor"
        returns := some .bool
        pre := .not (.var 5)
        after := [.or (.var 0) .result, .var 1, .tt, .var 3, .var 4, .tt, .var 6, .var 7]
        source := "this pass has no call of read_sensor before" }
    | .below_40m => {
        name := "below_40m"
        returns := some .bool
        pre := .not (.var 6)
        after := [.var 0, .result, .var 2, .tt, .var 4, .var 5, .tt, .var 7]
        source := "this pass has no call of below_40m before" }
    | .engine_cutoff => {
        name := "engine_cutoff"
        pre := .and (.and (.var 0) (.var 1)) (.not (.var 7))
        after := [.var 0, .var 1, .var 2, .var 3, .tt, .var 5, .var 6, .tt]
        source := "seen and low, and this pass has no call of engine_cutoff before" }
  done _ := .and (.var 2) (.and (.var 3) (.imp (.and (.var 0) (.var 1)) (.var 4)))
  doneSource _ := "the pass is complete"
  enter _ :=
    if keep then [.var 0, .var 1, .ff, .ff, .ff, .ff, .ff, .ff]
    else [.ff, .ff, .ff, .ff, .ff, .ff, .ff, .ff]
  results := [true, false]
  pre_agrees := by
    cases keep <;> rintro (_ | _ | _) ⟨⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩, _ | _, _ | _, _ | _⟩ <;>
      rfl
  after_agrees := by
    cases keep <;>
      rintro (_ | _ | _) (_ | _) ⟨⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩, _ | _, _ | _, _ | _⟩ <;> rfl
  done_agrees := by
    cases keep <;> rintro (_ | _) ⟨⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩, _ | _, _ | _, _ | _⟩ <;> rfl
  enter_agrees := by
    cases keep <;> rintro _ ⟨⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩, _ | _, _ | _, _ | _⟩ <;> rfl

/-- A statement that is a formula with no ghost. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Temporal Sig) :=
  ⟨text, .atom (.formal (.ofLtl φ))⟩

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

/-- The phenomena of each domain in the context of the function part. -/
abbrev PhenOf : Dom → Type
  | .body => Empty
  | .legs => Empty
  | .radar => Empty
  | .engine => Empty
  | .drivers => DriversPhen
  | .clock => Empty
  | .software => SoftwarePhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype Empty)
  | .legs => inferInstanceAs (Fintype Empty)
  | .radar => inferInstanceAs (Fintype Empty)
  | .engine => inferInstanceAs (Fintype Empty)
  | .drivers => inferInstanceAs (Fintype DriversPhen)
  | .clock => inferInstanceAs (Fintype Empty)
  | .software => inferInstanceAs (Fintype SoftwarePhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq Empty)
  | .legs => inferInstanceAs (DecidableEq Empty)
  | .radar => inferInstanceAs (DecidableEq Empty)
  | .engine => inferInstanceAs (DecidableEq Empty)
  | .drivers => inferInstanceAs (DecidableEq DriversPhen)
  | .clock => inferInstanceAs (DecidableEq Empty)
  | .software => inferInstanceAs (DecidableEq SoftwarePhen)

abbrev Val : (d : Dom) → PhenOf d → Type
  | .software, .call => Fn
  | .software, .cbit => Bool
  | .drivers, _ => Bool

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .software, .call => ⟨.finish⟩
  | .software, .cbit => ⟨false⟩
  | .drivers, _ => ⟨false⟩

def phenName : (d : Dom) → PhenOf d → String
  | .drivers, p => Architecture.phenName .drivers p
  | .software, p => Architecture.phenName .software p

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .drivers, p => Architecture.phenDesignation .drivers p
  | .software, p => Architecture.phenDesignation .software p

/-- The context diagram of the function part: the diagram of this level
without the phenomena that the part forgets. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := fun d =>
    { Phenomenon := PhenOf d
      phenomenonName := phenName d
      denotation := Val d
      designation := phenDesignation d }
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
  deriving DecidableEq, Repr

instance : Fintype DriversPhen := ⟨{.rbit}, by intro p; cases p; decide⟩

/-- The phenomena of each domain in the context of the timing part. -/
abbrev PhenOf : Dom → Type
  | .body => Empty
  | .legs => Empty
  | .radar => Empty
  | .engine => Empty
  | .drivers => DriversPhen
  | .clock => ClockPhen
  | .software => SoftwarePhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype Empty)
  | .legs => inferInstanceAs (Fintype Empty)
  | .radar => inferInstanceAs (Fintype Empty)
  | .engine => inferInstanceAs (Fintype Empty)
  | .drivers => inferInstanceAs (Fintype DriversPhen)
  | .clock => inferInstanceAs (Fintype ClockPhen)
  | .software => inferInstanceAs (Fintype SoftwarePhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq Empty)
  | .legs => inferInstanceAs (DecidableEq Empty)
  | .radar => inferInstanceAs (DecidableEq Empty)
  | .engine => inferInstanceAs (DecidableEq Empty)
  | .drivers => inferInstanceAs (DecidableEq DriversPhen)
  | .clock => inferInstanceAs (DecidableEq ClockPhen)
  | .software => inferInstanceAs (DecidableEq SoftwarePhen)

abbrev Val : (d : Dom) → PhenOf d → Type
  | .software, .call => Fn
  | .software, .cbit => Bool
  | .drivers, _ => Bool
  | .clock, _ => Bool

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .software, .call => ⟨.finish⟩
  | .software, .cbit => ⟨false⟩
  | .drivers, _ => ⟨false⟩
  | .clock, _ => ⟨false⟩

def phenName : (d : Dom) → PhenOf d → String
  | .drivers, .rbit => Architecture.phenName .drivers .rbit
  | .clock, p => Architecture.phenName .clock p
  | .software, p => Architecture.phenName .software p

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .drivers, .rbit => Architecture.phenDesignation .drivers .rbit
  | .clock, p => Architecture.phenDesignation .clock p
  | .software, p => Architecture.phenDesignation .software p

/-- The context diagram of the timing part: the diagram of this level
without the phenomena that the part forgets. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := fun d =>
    { Phenomenon := PhenOf d
      phenomenonName := phenName d
      denotation := Val d
      designation := phenDesignation d }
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
def hist : GStep Sig Hist :=
  gstep% (init := {}) fun g s _ => Hist.next g (s call) (s cbit) (s rbit) (s period)

/-- The drivers return only from a call that they answer: `LegalReturner` of
Abadi, Lamport and Merz (1996), section 1, with "pending" from the
history. -/
def legalReturner : Ltl Sig Hist :=
  .always (.action (atom% fun g s => g.returned (s rbit) = true → g.busy = true))

/-- A return of `read_sensor` has the value of `sensor`. -/
def returnsSensor : Ltl Sig Hist :=
  .always (.action (atom% fun g s =>
    g.returned (s rbit) = true ∧ g.fn = Fn.read_sensor → s result = s sensor))

/-- A return of `below_40m` has the value of `low`. -/
def returnsLow : Ltl Sig Hist :=
  .always (.action (atom% fun g s =>
    g.returned (s rbit) = true ∧ g.fn = Fn.below_40m → s result = s low))

/-- At a return of `engine_cutoff`, the engines are shut down. -/
def returnsAfterCutoff : Ltl Sig Hist :=
  .always (.action (atom% fun g s =>
    g.returned (s rbit) = true ∧ g.fn = Fn.engine_cutoff → s cutoff = true))

/-- The driver functions. A person who knows the drivers reviews these
statements. -/
inductive Drivers where
  | legal_returner
  | returns_sensor
  | returns_low
  | returns_after_cutoff
  deriving DecidableEq, Repr

instance : KeyName Drivers := .ofRepr
instance : Fintype Drivers :=
  ⟨{.legal_returner, .returns_sensor, .returns_low, .returns_after_cutoff},
    by intro k; cases k <;> decide⟩

def Drivers.stmt : Table Drivers (Stmt Sig (Temporal Sig))
  | .legal_returner =>
      ⟨cited "The drivers return only when a call of read_sensor, below_40m or engine_cutoff is pending."
        "Not from the report: it describes the driver functions. It is LegalReturner of Abadi, Lamport and Merz (1996).",
       .atom (.formal (.ghosted hist legalReturner))⟩
  | .returns_sensor =>
      ⟨cited "A return of read_sensor has the value of sensor in the moment of the return."
        "Not from the report: it describes the driver function. The report says that the software reads the sensors from the input/output card (p. 116).",
       .atom (.formal (.ghosted hist returnsSensor))⟩
  | .returns_low =>
      ⟨cited "A return of below_40m has the value of low in the moment of the return."
        "Not from the report: it describes the driver function.",
       .atom (.formal (.ghosted hist returnsLow))⟩
  | .returns_after_cutoff =>
      ⟨cited "At a return of engine_cutoff, the engines are shut down."
        "JPL D-18709, p. 114: 'The descent engines are shut down by a command initiated by the flight software'. That the function returns after the shutdown is an assumption of the example.",
       .atom (.formal (.ghosted hist returnsAfterCutoff))⟩

/-- The history of the calls, and `cutoff` in the state before. -/
def engineHist : GStep Sig (Hist × Bool) :=
  gstep% (init := ({}, false)) fun g s _ =>
    (Hist.next g.1 (s call) (s cbit) (s rbit) (s period), s cutoff)

/-- The engines shut down only while a call of `engine_cutoff` is
pending. -/
def cutoffOnlyOnCall : Ltl Sig (Hist × Bool) :=
  .always (.action (atom% fun g s =>
    g.1.started = true ∧ g.2 = false ∧ s cutoff = true →
      g.1.pending = true ∧ g.1.fn = Fn.engine_cutoff))

/-- The engines. A person who knows the propulsion system reviews this
statement. -/
inductive Engine where
  | cutoff_only_on_call
  deriving DecidableEq, Repr

instance : KeyName Engine := .ofRepr
instance : Fintype Engine := ⟨{.cutoff_only_on_call}, by intro k; cases k; decide⟩

def Engine.stmt : Table Engine (Stmt Sig (Temporal Sig))
  | .cutoff_only_on_call =>
      ⟨cited "The engines shut down only while a call of engine_cutoff is pending."
        "Not from the report: an assumption of the example. The report names other ways to lose thrust; this statement excludes them.",
       .atom (.formal (.ghosted engineHist cutoffOnlyOnCall))⟩

/-! # The clock, and the returns, against the calls

These statements are in the context of the timing part. -/

/-- The history of the calls, in the context of the timing part. -/
def TimingPart.hist : GStep TimingPart.Sig Hist :=
  gstep% (init := {}) fun g s _ =>
    Hist.next g (s TimingPart.call) (s TimingPart.cbit) (s TimingPart.rbit) (s TimingPart.period)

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
def passFits : Ltl TimingPart.Sig Hist :=
  .always (.action (atom% fun g s =>
    g.ticked (s TimingPart.period) = true → g.waiting = true ∨ g.long = true))

/-- The clock does not stop: the time with no open entry function has an end. -/
def clockRuns : Ltl TimingPart.Sig Hist :=
  .always (.eventually (.action (atom% fun g _ => g.waiting = false)))

/-- The processor against the clock: the speed of the software and the
length of the period together. It is not a statement about the clock alone.
A person who knows the timing of the flight computer reviews this
statement. -/
inductive Schedule where
  | pass_fits
  deriving DecidableEq, Repr

instance : KeyName Schedule := .ofRepr
instance : Fintype Schedule := ⟨{.pass_fits}, by intro k; cases k; decide⟩

def TimingPart.scheduleStmt : Table Schedule (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .pass_fits =>
      ⟨cited "A period ends only while no entry function is open, or in a pass that has two calls of one driver function: a pass with at most one call of each driver function is inside one period."
        "Not from the report: an assumption of the example. It is the synchrony hypothesis of Benveniste and Berry (1991), for a pass with at most one call of each driver function: the pass is inside one cycle of the clock. The period is 10 ms (JPL D-18709, p. 118: 'sampled at 100-Hz rate'). A timing analysis of the binary supports it.",
       .atom (.formal (.ghosted TimingPart.hist passFits))⟩

/-- The clock of the control cycle. A person who knows the flight computer
reviews this statement. -/
inductive Clock where
  | clock_runs
  deriving DecidableEq, Repr

instance : KeyName Clock := .ofRepr
instance : Fintype Clock := ⟨{.clock_runs}, by intro k; cases k; decide⟩

def TimingPart.clockStmt : Table Clock (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .clock_runs =>
      ⟨cited "The time with no open entry function has an end: the period ends, and the platform calls step."
        "JPL D-18709, p. 118: 'The touchdown sensors shall be sampled at 100-Hz rate.' The statement says only that the cycle does not stop.",
       .atom (.formal (.ghosted TimingPart.hist clockRuns))⟩

/-- A call that the drivers answer does not stay pending. -/
def driversReturn : Ltl TimingPart.Sig Hist :=
  .always (.eventually (.action (atom% fun g _ => g.busy = false)))

/-- Each call returns. A person who knows the drivers reviews this
statement. -/
inductive Reply where
  | drivers_return
  deriving DecidableEq, Repr

instance : KeyName Reply := .ofRepr
instance : Fintype Reply := ⟨{.drivers_return}, by intro k; cases k; decide⟩

def TimingPart.replyStmt : Table Reply (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .drivers_return =>
      ⟨cited "A call of read_sensor, below_40m or engine_cutoff does not stay pending: the drivers return."
        "Not from the report: it describes the driver functions.",
       .atom (.formal (.ghosted TimingPart.hist driversReturn))⟩

/-! # The function part

The ghost `St` is what the software has read and done. Each statement of the
function part says what an action of the software needs from the ghost: a
call of a driver function, or the return of an entry function. The machine
of the program (`machine`) has the same ghost and the same guards
(`machineB_iff` in `Statements.lean`), and the header for VeriFast is
printed from the machine. -/

/-- The history of the function part, for the latching design. -/
def latchStep : GStep FunctionPart.Sig Calls :=
  gstep% (init := {}) fun g s _ =>
    Calls.next true g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The history of the function part, for the filtering design. -/
def filterStep : GStep FunctionPart.Sig Calls :=
  gstep% (init := {}) fun g s _ =>
    Calls.next false g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- A call of `engine_cutoff` needs `seen` and `low`. -/
def prohibition : Ltl FunctionPart.Sig Calls :=
  .always (.action (atom% fun g s =>
    g.called (s FunctionPart.cbit) = true ∧ s FunctionPart.call = Fn.engine_cutoff →
      g.st.seen = true ∧ g.st.low = true))

/-- The return of an entry function needs a complete pass: the two reads,
and the command if `seen` and `low` are true. The first ghost has the two
reads, so `init` needs no call. -/
def passComplete : Ltl FunctionPart.Sig Calls :=
  .always (.action (atom% fun g s =>
    g.called (s FunctionPart.cbit) = true ∧ s FunctionPart.call = Fn.finish →
      g.st.readSensor = true ∧ g.st.readRadar = true ∧
        (g.st.seen = true ∧ g.st.low = true → g.st.cut = true)))

/-- The calls of the present pass, in the context of the function part. -/
def passStep : GStep FunctionPart.Sig Pass :=
  gstep% (init := {}) fun g s _ => Pass.next g (s FunctionPart.call) (s FunctionPart.cbit)

/-- A pass has at most one call of each driver function: a call of a driver
function needs that this pass has no call of it before. -/
def passShort : Ltl FunctionPart.Sig Pass :=
  .always (.action (atom% fun g s =>
    (g.called (s FunctionPart.cbit) = true ∧ s FunctionPart.call = Fn.read_sensor →
      g.sensor = false) ∧
    (g.called (s FunctionPart.cbit) = true ∧ s FunctionPart.call = Fn.below_40m →
      g.radar = false) ∧
    (g.called (s FunctionPart.cbit) = true ∧ s FunctionPart.call = Fn.engine_cutoff →
      g.cut = false)))

/-- The history of the machine statement, for the latching design. -/
def latchMachineStep : GStep FunctionPart.Sig MHist :=
  gstep% (init := {}) fun g s _ =>
    MHist.next true g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The history of the machine statement, for the filtering design. -/
def filterMachineStep : GStep FunctionPart.Sig MHist :=
  gstep% (init := {}) fun g s _ =>
    MHist.next false g (s FunctionPart.call) (s FunctionPart.cbit) (s FunctionPart.result)
      (s FunctionPart.rbit)

/-- The program follows the machine of the latching design: each action of
the software has the guard of the machine. -/
def latchFollows : Ltl FunctionPart.Sig MHist :=
  .always (.action (atom% fun g s =>
    g.called (s FunctionPart.cbit) = true →
      (machine true).allows g.run (g.act (s FunctionPart.call)) = true))

/-- The program follows the machine of the filtering design. -/
def filterFollows : Ltl FunctionPart.Sig MHist :=
  .always (.action (atom% fun g s =>
    g.called (s FunctionPart.cbit) = true →
      (machine false).allows g.run (g.act (s FunctionPart.call)) = true))

/-- The statements of the function part. `pass_short` is for the two
designs. The others are for one design each. `latch_machine` and
`filter_machine` are the machine statements: the specification of the C
program. `Statements.lean` proves that each one gives the three statements
of its design. -/
inductive Function where
  | latch_cut_needs_reading
  | latch_pass_complete
  | filter_cut_needs_reading
  | filter_pass_complete
  | pass_short
  | latch_machine
  | filter_machine
  deriving DecidableEq, Repr

instance : KeyName Function := .ofRepr
instance : Fintype Function :=
  ⟨{.latch_cut_needs_reading, .latch_pass_complete, .filter_cut_needs_reading,
    .filter_pass_complete, .pass_short, .latch_machine, .filter_machine},
    by intro k; cases k <;> decide⟩

/-- The statements of the function part, in its context. -/
def FunctionPart.functionStmt :
    Table Function (Stmt FunctionPart.Sig (Temporal FunctionPart.Sig))
  | .latch_cut_needs_reading =>
      ⟨cited "The software calls engine_cutoff only if a call of read_sensor returned true before, in this pass or in an earlier one, and the last call of below_40m returned true."
        "JPL D-18709, p. 117: 'the flight software does not reset the Indicator State to False: instead, the indicator remains as True', and the command needs 'Event Enabled'.",
       .atom (.formal (.ghosted latchStep prohibition))⟩
  | .latch_pass_complete =>
      ⟨cited "At the return of step, this pass has a return of read_sensor and a return of below_40m. At the return of init or of step: if a call of read_sensor returned true before and the last call of below_40m returned true, this pass has a call of engine_cutoff. The function init needs no call of read_sensor or below_40m."
        "JPL D-18709, p. 116: 'If the Indicator State is True, the Indicator Health is Good, and the Touchdown Event is Enabled, the command to terminate thrust of the descent engines will be issued.' This statement does not have the health test.",
       .atom (.formal (.ghosted latchStep passComplete))⟩
  | .filter_cut_needs_reading =>
      ⟨cited "The software calls engine_cutoff only if a call of read_sensor returned true in this pass, and the last call of below_40m in this pass returned true."
        "JPL D-18709, p. 116: 'a line of code (Indicator State = False) that the Mars 2001 program added to correct the logic'. With that line, the Indicator State is from the samples of the current cycle.",
       .atom (.formal (.ghosted filterStep prohibition))⟩
  | .filter_pass_complete =>
      ⟨cited "At the return of step, this pass has a return of read_sensor and a return of below_40m. At the return of init or of step: if a call of read_sensor returned true in this pass and the last call of below_40m in this pass returned true, this pass has a call of engine_cutoff. The function init needs no call of read_sensor or below_40m."
        "JPL D-18709, p. 117: 'The correction provided by the 2001 flight software would prevent descent engine shutdown until the real touchdown occurs.'",
       .atom (.formal (.ghosted filterStep passComplete))⟩
  | .pass_short =>
      ⟨cited "In one pass, the software calls each of read_sensor, below_40m and engine_cutoff at most one time."
        "Not from the report: an assumption of the example about the form of an entry function. Schedule.pass_fits is about a pass of this form.",
       .atom (.formal (.ghosted passStep passShort))⟩
  | .latch_machine =>
      ⟨cited "The program follows the machine of the latching design (machine true): each call of a driver function and each return of an entry function has the guard of the machine, for the ghost of the machine after the events before."
        "Not from the report: it is the specification of the C program latch.c. The header gen_latch.h has it as contracts.",
       .atom (.formal (.ghosted latchMachineStep latchFollows))⟩
  | .filter_machine =>
      ⟨cited "The program follows the machine of the filtering design (machine false): each call of a driver function and each return of an entry function has the guard of the machine, for the ghost of the machine after the events before."
        "Not from the report: it is the specification of the C program filter.c. The header gen_filter.h has it as contracts.",
       .atom (.formal (.ghosted filterMachineStep filterFollows))⟩

/-! # The timing part -/

/-- The software issues no call and no return while a call is pending or no
entry function is open: `LegalCaller` of
Abadi, Lamport and Merz (1996), section 1, and a well-formed history of
Herlihy and Wing (1990), section 2.1. **Difference:** "pending" is from the
history, not from the two wires (see the header). -/
def legalCaller : Ltl TimingPart.Sig Hist :=
  .always (.action (atom% fun g s => g.called (s TimingPart.cbit) = true → g.pending = false))

/-- No entry function is open, again and again: each call of an entry
function returns. -/
def passesRecur : Ltl TimingPart.Sig Hist :=
  .always (.eventually (.action (atom% fun g _ => g.waiting = true)))

/-- The statements of the timing part: its specification, which is also its
designed behavior. Their ghost reads `period`: no entry function is open
from a return to the next tick. -/
inductive Timing where
  | legal_caller
  | passes_recur
  deriving DecidableEq, Repr

instance : KeyName Timing := .ofRepr
instance : Fintype Timing :=
  ⟨{.legal_caller, .passes_recur}, by intro k; cases k <;> decide⟩

/-- The statements of the timing part, in its context. -/
def TimingPart.timingStmt : Table Timing (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .legal_caller =>
      ⟨cited "The software issues no call of a driver function and no return of an entry function while a call of a driver function is pending or no entry function is open: the history of the calls is well-formed."
        "Not from the report. It is LegalCaller of Abadi, Lamport and Merz (1996), and a well-formed history of Herlihy and Wing (1990). A sequential C program satisfies it, on a platform that runs one call at a time: a call does not return before the step of its return. So it is a platform statement of the implementation (timingImplementation), and no tool proves it.",
       .atom (.formal (.ghosted TimingPart.hist legalCaller))⟩
  | .passes_recur =>
      ⟨"After each moment, no entry function is open again: each call of an entry function returns.",
       .atom (.formal (.ghosted TimingPart.hist passesRecur))⟩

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
  deriving DecidableEq, Repr

instance : KeyName Tool := .ofRepr
instance : Fintype Tool :=
  ⟨{.harness, .c_semantics, .contracts}, by intro k; cases k <;> decide⟩

/-- The platform statements, in the context of the function part. -/
def FunctionPart.toolStmt : Table Tool (Stmt FunctionPart.Sig (Temporal FunctionPart.Sig))
  | .harness =>
    ⟨(cited "The platform calls the function init of the generated header one time, with the global variables of the program at their first values. This call is the first state. After the return of init, the platform calls the function step again and again, each call after the return of the call before. Nothing changes the variables of the program from a return of an entry function to the next call. The return of an entry function by the program is one step that changes cbit, with finish as call. Each call of a driver function by the program is one step that changes cbit, with that function as call, in the order of the program. The value that the call returns in the program is result at the step that changes rbit. The software changes cbit in no other step. At each call of an entry function, at each call of a driver function and after each return, the ghost predicate st of the generated header has the values of the ghost of the machine."
      "Not from the report: it describes the generated header of this example. The form init, then step again and again, is that of Erbsen and others (PLDI 2021), section 5.2."),
     .atom (.informal ⟨"harness", ⟨"the generated header gen_latch.h or gen_filter.h"⟩,
       {FunctionPart.call, FunctionPart.cbit, FunctionPart.result, FunctionPart.rbit}⟩)⟩
  | .c_semantics =>
    ⟨(cited "The platform runs C as VeriFast models it."
      "Not from the report: it is the trust in VeriFast."),
     .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩,
       {FunctionPart.call, FunctionPart.cbit}⟩)⟩
  | .contracts =>
    ⟨(cited "The contracts of the generated header say the machine statement: if a program has these contracts and the platform calls its entry functions as the harness statement says, then at each call of a driver function and at each return of an entry function the guard of the machine is true, for the ghost of the machine after the events before."
      "Not from the report: it is the trust in the printer of the header (DarkCorners.ContractVerifier.Presentation.header) and in the form of the contracts. Lean proves that each printed expression has the value of the function of the machine (Architecture.presentation). No proof connects the text of the header and the machine."),
     .atom (.informal ⟨"contracts", ⟨"the generated header gen_latch.h or gen_filter.h, and Architecture.presentation"⟩,
       {FunctionPart.call, FunctionPart.cbit, FunctionPart.result, FunctionPart.rbit}⟩)⟩

/-! # The contexts of the parts -/

namespace FunctionPart

/-- The keys of the function part: its statements, and the platform of its
program. -/
abbrev K : Type := Function ⊕ Tool

instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Temporal Sig)) := functionStmt ⊕ₜ toolStmt

/-- The context of the function part. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := K
  stmts := stmts

end FunctionPart

namespace TimingPart

/-- The keys of the timing part: the schedule, the clock, the returns, and
its statements. -/
abbrev K : Type := Schedule ⊕ Clock ⊕ Reply ⊕ Timing

instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Temporal Sig)) :=
  scheduleStmt ⊕ₜ clockStmt ⊕ₜ replyStmt ⊕ₜ timingStmt

/-- The context of the timing part. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := K
  stmts := stmts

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

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq New := KeyEq.dec

/-- The keys: those of the system level, and those of the new statements. -/
abbrev K : Type := LanderSteps.K ⊕ New

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

/-- The new statements. -/
abbrev newStmts : Table New (Stmt Sig (Temporal Sig)) :=
  Drivers.stmt ⊕ₜ Engine.stmt ⊕ₜ Schedule.stmt ⊕ₜ Clock.stmt ⊕ₜ Reply.stmt ⊕ₜ Function.stmt ⊕ₜ
    Timing.stmt ⊕ₜ Tool.stmt

/-- The statements of the system level after substitution, and the new
statements. -/
abbrev stmts : Table K (Stmt Sig (Temporal Sig)) :=
  (Stmt.subst (F := Temporal) diagramRefinement.hom ∘ LanderSteps.stmts) ⊕ₜ newStmts

/-- The context of the architecture level: the context diagram and the
table. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := K
  stmts := stmts

/-- This level refines the system level. Each statement of the system level
is in the table, after substitution. -/
abbrev refinement : Context.Refinement LanderSteps.ctx ctx where
  diagram := diagramRefinement

/-- This level has each phenomenon and each statement of the function
part. -/
abbrev FunctionPart.refinement : Context.Refinement FunctionPart.ctx Architecture.ctx where
  diagram := FunctionPart.diagramRefinement
  key := ⟨Sum.elim (fun k => (KeyIn.lift k : Architecture.K))
    (fun k => (KeyIn.lift k : Architecture.K)), by decide⟩
  stmts := fun k => by rcases k with k | k <;> rfl

/-- This level has each phenomenon and each statement of the timing
part. -/
abbrev TimingPart.refinement : Context.Refinement TimingPart.ctx Architecture.ctx where
  diagram := TimingPart.diagramRefinement
  key := ⟨Sum.elim (fun k => (KeyIn.lift k : Architecture.K))
    (Sum.elim (fun k => (KeyIn.lift k : Architecture.K))
      (Sum.elim (fun k => (KeyIn.lift k : Architecture.K))
        (fun k => (KeyIn.lift k : Architecture.K)))), by decide⟩
  stmts := fun k => by rcases k with k | k | k | k <;> rfl

/-! # The check for steps -/

/-- Each new statement passes the check: it has no `○`, no action of it
reads the next state, and the update of its ghost reads one state. -/
theorem stutterFree : ∀ k : New, (newStmts k).stutterFree = true := by
  decide

/-! # Closed under stuttering

`DarkCorners.Trace.StutterClosed` has the condition and the theorems. Each
statement with a ghost has one of two forms:

- `□ a`, where `a` says something only at a call, a return, a tick or a
  shutdown. After the update of the ghost with the same state, the ghost has
  the value of each wire, so the ghost sees no such event.
- `□◇ a`, where `a` reads only the ghost.

For each ghost: the update reads one state, and a second update with the
same state changes nothing. -/

theorem Hist.next_settles (g : Hist) (call : Fn) (cbit rbit period : Bool) :
    (g.next call cbit rbit period).next call cbit rbit period = g.next call cbit rbit period := by
  simp [Hist.next, Hist.called, Hist.returned, Hist.ticked]

theorem Calls.next_settles (keep : Bool) (g : Calls) (call : Fn) (cbit result rbit : Bool) :
    Calls.next keep (Calls.next keep g call cbit result rbit) call cbit result rbit =
      Calls.next keep g call cbit result rbit := by
  simp [Calls.next, Calls.called, Calls.returned]

theorem Pass.next_settles (g : Pass) (call : Fn) (cbit : Bool) :
    (g.next call cbit).next call cbit = g.next call cbit := by
  simp [Pass.next, Pass.called]

theorem hist_settles : hist.OneState ∧ hist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Hist.next_settles g _ _ _ _⟩

theorem engineHist_settles : engineHist.OneState ∧ engineHist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Prod.ext (Hist.next_settles g.1 _ _ _ _) rfl⟩

theorem TimingPart.hist_settles : TimingPart.hist.OneState ∧ TimingPart.hist.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Hist.next_settles g _ _ _ _⟩

theorem latchStep_settles : latchStep.OneState ∧ latchStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Calls.next_settles true g _ _ _ _⟩

theorem filterStep_settles : filterStep.OneState ∧ filterStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Calls.next_settles false g _ _ _ _⟩

theorem MHist.next_settles (keep : Bool) (g : MHist) (call : Fn) (cbit result rbit : Bool) :
    MHist.next keep (MHist.next keep g call cbit result rbit) call cbit result rbit =
      MHist.next keep g call cbit result rbit := by
  simp [MHist.next, MHist.called, MHist.returned, MHist.events]

theorem latchMachineStep_settles : latchMachineStep.OneState ∧ latchMachineStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => MHist.next_settles true g _ _ _ _⟩

theorem filterMachineStep_settles : filterMachineStep.OneState ∧ filterMachineStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => MHist.next_settles false g _ _ _ _⟩

theorem passStep_settles : passStep.OneState ∧ passStep.Settles :=
  ⟨fun _ _ _ _ => rfl, fun g _ => Pass.next_settles g _ _⟩

/-- Proves `Action.Quiet st a`: after the update with the same state, the
ghost sees no event. -/
macro "quiet" : tactic =>
  `(tactic| (intro g s _; simp [hist, engineHist, TimingPart.hist, latchStep, filterStep,
    passStep, latchMachineStep, filterMachineStep, Hist.next, Hist.called, Hist.returned,
    Hist.ticked, Calls.next, Calls.called, Calls.returned, Pass.next, Pass.called, MHist.next,
    MHist.called]))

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
theorem FunctionPart.stutterClosed : ∀ k : FunctionPart.K, (FunctionPart.stmts k).StutterClosed := by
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
theorem TimingPart.stutterClosed : ∀ k : TimingPart.K, (TimingPart.stmts k).StutterClosed := by
  intro k
  rcases k with k | k | k | k <;> cases k <;> stutter_closed TimingPart.hist_settles

/-- **Each formal statement of the architecture level is closed under
stuttering.** The statements of the system level and of the two parts are
here after substitution, which keeps the condition. -/
theorem stutterClosed : ∀ k : K, (stmts k).StutterClosed := by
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

/-- **The two properties of the game form are closed under stuttering**, for
each problem and each specification of this level: `W ⇒ S`, and `W` apart
from its condition on the first state. The condition on `i` is about the
informal statements: the reading of each one does not count steps. -/
theorem game_stutterClosed (P : Problem ctx) (Sol : Solution K)
    {i : Interpretation Sig (Trace Sig)} (hi : i.StutterClosed) :
    StutterClosed {t | t ∈ P.knowledge i → t ∈ Sol.traces (Γ := ctx) i} ∧
      StutterClosed (Game.fromInit (P.knowledge i)) :=
  Solution.game_stutterClosed P Sol stutterClosed hi

/-! # The machines -/

/-- The machine of the system level, in this context. -/
abbrev controlMachine : Finset Dom := {.software, .drivers, .clock, .engine}

/-- Lean calculates it from the refinement. -/
theorem controlMachine_eq :
    diagramRefinement.fiber LanderSteps.controlMachine = controlMachine := by
  decide

/-- The classes that the context gives for the descent control. -/
def controlClass : Phen → Class
  | landed => .eh
  | deploying => .eh
  | low => .ev
  | sensor => .ev
  | cutoff => .sv
  | period => .sv
  | result => .sh
  | rbit => .sh
  | call => .sh
  | cbit => .sh

/-- Lean calculates the classes from the context. They are those of the
table. -/
theorem controlClass_eq : diagram.classOf controlMachine = controlClass := by
  decide

/-- The smaller machine: the flight software. The drivers, the clock and the
engines are in its environment. -/
abbrev softwareMachine : Finset Dom := controlMachine \ {.engine, .drivers, .clock}

/-- The classes that the context gives for the flight software. It sees
`result`, `rbit` and `period`. It does not see `sensor`, `low` and
`cutoff`. -/
def softwareClass : Phen → Class
  | landed => .eh
  | deploying => .eh
  | low => .eh
  | sensor => .eh
  | cutoff => .eh
  | period => .ev
  | result => .ev
  | rbit => .ev
  | call => .sv
  | cbit => .sv

/-- Lean calculates the classes from the context. They are those of the
table. -/
theorem softwareClass_eq : diagram.classOf softwareMachine = softwareClass := by
  decide

/-! # Evidence -/

abbrev Cert : Type → Type := VerifierCertificate

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J (Γ : Context Temporal) : Justification (Claim (.game) Γ) :=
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
def Architecture.TimingPart.timing.solution : Solution TimingPart.K where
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
def Architecture.FunctionPart.reviewed.solution : Solution FunctionPart.K where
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
def Architecture.FunctionPart.latch.solution : Solution FunctionPart.K where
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
def Architecture.FunctionPart.reviewedMachine.solution : Solution FunctionPart.K where
  name := "reviewed_machine"
  S := {↑Function.filter_machine}

/-- The machine problem of the latching design. -/
abbrev Architecture.FunctionPart.latchMachine : Problem FunctionPart.ctx :=
  FunctionPart.latch.narrow FunctionPart.latch.solution ∅ "latch_machine" ∅

/-- Its specification: the program follows the machine. -/
def Architecture.FunctionPart.latchMachine.solution : Solution FunctionPart.K where
  name := "latch_machine"
  S := {↑Function.latch_machine}

/-- The timing part at this level: the lifted problem. The rule `project`
goes from it to `TimingPart.timing`. -/
abbrev timing : Problem Architecture.ctx := TimingPart.timing.lift TimingPart.refinement

/-- The specification of the timing part at this level. -/
abbrev timing.solution : Solution Architecture.K :=
  TimingPart.timing.solution.lift TimingPart.refinement

/-- What the software knows about the drivers, the engines and the clock.
The rule `refineNarrow` introduces these statements. -/
abbrev insideControl : Finset Architecture.K :=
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
abbrev function.solution : Solution Architecture.K :=
  FunctionPart.reviewed.solution.lift FunctionPart.refinement

/-- The machine problem at this level. -/
abbrev functionMachine : Problem Architecture.ctx :=
  FunctionPart.reviewedMachine.lift FunctionPart.refinement

/-- Its specification at this level. -/
abbrev functionMachine.solution : Solution Architecture.K :=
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
abbrev function.solution : Solution Architecture.K :=
  FunctionPart.latch.solution.lift FunctionPart.refinement

/-- The machine problem of the latching design at this level. -/
abbrev functionMachine : Problem Architecture.ctx :=
  FunctionPart.latchMachine.lift FunctionPart.refinement

/-- Its specification at this level. -/
abbrev functionMachine.solution : Solution Architecture.K :=
  FunctionPart.latchMachine.solution.lift FunctionPart.refinement

/-- The two parts of `Naive.software`. The timing part is that of the
reviewed development. -/
abbrev parts : Fin 2 → Problem Architecture.ctx := ![function, timing]

end Naive

end LanderSteps
