import DarkCorners.ContractVerifier
import Examples.LanderCalls.Model

/-!
# lander with calls: the architecture level

The descent control of the system level is four domains here: the flight
software, the drivers, the clock, and the descent engines.

## The call model

Time is `Nat`. One moment is one move of one party.

- `call` is what the software does in a moment: nothing (`none`), or one call
  of a driver function: `wait_period`, `read_sensor`, `below_40m` or
  `engine_cutoff`. The software controls `call`.
- A call returns in its moment. `read_sensor` returns the value of `sensor`
  in that moment, and `below_40m` returns the value of `low`. There is no
  phenomenon for the returned value: see "Why no `result`" below.
- `tick` is true in the moment in which a period of the clock starts. The
  clock controls it, and the software sees it. There is no numeric time. A
  tick is what an instant is in `Examples/Lander`: one control cycle.
- A **pass** is the calls from one call of `wait_period` to the next.

No statement but `Clock.room` counts moments. Time is told by `tick`: "before
the next tick". The check is `stutterFree`.

## The statements

| Table | About | Use |
|---|---|---|
| `Engine` | the engines and their driver | domain knowledge of the software |
| `Clock` | the clock | domain knowledge of the software |
| `World` | the lander against the clock | domain knowledge, reviewed development |
| `Function` | which calls the software makes, in which order | designed behavior and specification of the function part |
| `Timing` | the calls of the software against the tick | designed behavior and specification of the timing part |
| `Tool` | what the program runs on | platform of an implementation |

A statement of `Function` has a ghost (`St`): what the software has read and
done. The ghost is not a phenomenon. It is the state of the contracts of the
driver functions in the header for VeriFast.

## Why no `result`

Relative consistency takes the visible behavior of the environment first, and
then asks what the machine can do. A phenomenon "the value that the last call
returned" is an answer of the environment to the machine. A statement "when
`call = read_sensor`, `result = sensor`" is then false when the machine calls
in another moment, and the machine can "make `W` false". So a call reads the
phenomenon. That the C function returns that value is a platform statement
(`Tool.drivers`), as in the first example.

## Why `Clock.room` counts moments

`Timing.waits_at_tick` says that the software has ended its pass at each
tick. No software can do this if the clock ticks in each moment. So the
software can satisfy it only with a statement about the clock: after a tick,
three moments have no tick. It is the speed of the processor against the
period. It is the one statement that the check `stutterFree` refuses.

## What the diagram cannot say

The rule `narrow` needs that the software sees each phenomenon of the
environment that the descent control sees. So `sensor` and `low` are shared
with the software, not only with the drivers. No statement of the function
part reads them outside a call.

This file has the definitions that a reviewer must read. It has no proofs.
-/

open DarkCorners

namespace LanderCalls.Architecture

open Lander (BodyPhen LegsPhen RadarPhen cited)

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

/-- What the software does in a moment. -/
inductive Call where
  /-- No call. -/
  | none
  /-- `wait_period()`: the software waits for the next period. -/
  | wait_period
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

inductive ClockPhen where
  | tick
  deriving DecidableEq, Repr

inductive SoftwarePhen where
  | call
  deriving DecidableEq, Repr

instance : Fintype EnginePhen := ⟨{.cutoff}, by intro p; cases p; decide⟩
instance : Fintype ClockPhen := ⟨{.tick}, by intro p; cases p; decide⟩
instance : Fintype SoftwarePhen := ⟨{.call}, by intro p; cases p; decide⟩

/-- The phenomena that a domain controls. The drivers control none: a call
returns in its moment. -/
abbrev PhenOf : Dom → Type
  | .body => BodyPhen
  | .legs => LegsPhen
  | .radar => RadarPhen
  | .engine => EnginePhen
  | .drivers => Empty
  | .clock => ClockPhen
  | .software => SoftwarePhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype BodyPhen)
  | .legs => inferInstanceAs (Fintype LegsPhen)
  | .radar => inferInstanceAs (Fintype RadarPhen)
  | .engine => inferInstanceAs (Fintype EnginePhen)
  | .drivers => inferInstanceAs (Fintype Empty)
  | .clock => inferInstanceAs (Fintype ClockPhen)
  | .software => inferInstanceAs (Fintype SoftwarePhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq BodyPhen)
  | .legs => inferInstanceAs (DecidableEq LegsPhen)
  | .radar => inferInstanceAs (DecidableEq RadarPhen)
  | .engine => inferInstanceAs (DecidableEq EnginePhen)
  | .drivers => inferInstanceAs (DecidableEq Empty)
  | .clock => inferInstanceAs (DecidableEq ClockPhen)
  | .software => inferInstanceAs (DecidableEq SoftwarePhen)

/-- The type of the values of each phenomenon: `call` is a `Call`, and each
other phenomenon is a Boolean. -/
abbrev Val : (d : Dom) → PhenOf d → Type
  | .software, .call => Call
  | .body, _ => Bool
  | .legs, _ => Bool
  | .radar, _ => Bool
  | .engine, _ => Bool
  | .clock, _ => Bool

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .software, .call => ⟨.none⟩
  | .body, _ => ⟨false⟩
  | .legs, _ => ⟨false⟩
  | .radar, _ => ⟨false⟩
  | .engine, _ => ⟨false⟩
  | .clock, _ => ⟨false⟩

def phenName : (d : Dom) → PhenOf d → String
  | .body, p => Lander.phenName .body p
  | .legs, p => Lander.phenName .legs p
  | .radar, p => Lander.phenName .radar p
  | .engine, .cutoff => "cutoff"
  | .clock, .tick => "tick"
  | .software, .call => "call"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .body, p => Lander.phenDesignation .body p
  | .legs, p => Lander.phenDesignation .legs p
  | .radar, p => Lander.phenDesignation .radar p
  | .engine, .cutoff => ⟨"the descent engines are shut down"⟩
  | .clock, .tick => ⟨"a period of the control cycle starts in this moment"⟩
  | .software, .call => ⟨"the driver function that the flight software calls in this moment, or none; the call returns in this moment"⟩

/-- The signature of each domain. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := Val d
    designation := phenDesignation d }

/-- The context diagram. Each interface gives the domains that it connects
and the phenomena that they share.

    legs ──sensor──┐
    radar ──low────┤
                   drivers ══ software ──tick── clock
    body ──cutoff── engine ──cutoff──┘ (drivers)

The software shares `call` with the drivers. It also sees `sensor`, `low` and
`tick`. It does not see `cutoff`. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.legs, .drivers, .software}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .drivers, .software}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.software, .drivers}, phenomena := {⟨.software, .call⟩} },
    { domains := {.clock, .software}, phenomena := {⟨.clock, .tick⟩} },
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
@[match_pattern] abbrev tick : Phen := ⟨.clock, .tick⟩
@[match_pattern] abbrev call : Phen := ⟨.software, .call⟩

/-! ## The refinement of the diagram -/

/-- From the system level to this level. `control` became `software`,
`drivers`, `clock` and `engine`. The engine controls `cutoff`. The calls and
the tick are new. -/
abbrev diagramRefinement : ContextDiagram.Refinement Lander.diagram diagram where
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
      denotation := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  phenomenon_inj := by decide
  owner := by decide
  shared := by decide

/-- A statement that is a formula with no ghost. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Temporal Sig) :=
  ⟨text, .atom (.formal (.ofLtl φ))⟩

/-! # A context for each part of the software problem

The software problem has two parts (rule `join`). Each part has its own
context, with only what the part is about. The domains are the same. A
domain has fewer phenomena, or none.

| Context | Phenomena | It forgets |
|---|---|---|
| `FunctionPart` | `sensor`, `low`, `call` | `landed`, `deploying`, `cutoff`, `tick` |
| `TimingPart` | `tick`, `call` | `landed`, `deploying`, `sensor`, `low`, `cutoff` |

The statements of a part are written in its context. The table of this level
has them after substitution, as it has the statements of the system level.
So a statement of the function part cannot read `tick`: its context has no
name for it. The timing part keeps `call` whole: `Timing.in_period` names the
calls of a pass. -/

namespace FunctionPart

inductive LegsPhen where
  | sensor
  deriving DecidableEq, Repr

instance : Fintype LegsPhen := ⟨{.sensor}, by intro p; cases p; decide⟩

/-- The phenomena of each domain in the context of the function part. -/
abbrev PhenOf : Dom → Type
  | .body => Empty
  | .legs => LegsPhen
  | .radar => RadarPhen
  | .engine => Empty
  | .drivers => Empty
  | .clock => Empty
  | .software => SoftwarePhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype Empty)
  | .legs => inferInstanceAs (Fintype LegsPhen)
  | .radar => inferInstanceAs (Fintype RadarPhen)
  | .engine => inferInstanceAs (Fintype Empty)
  | .drivers => inferInstanceAs (Fintype Empty)
  | .clock => inferInstanceAs (Fintype Empty)
  | .software => inferInstanceAs (Fintype SoftwarePhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq Empty)
  | .legs => inferInstanceAs (DecidableEq LegsPhen)
  | .radar => inferInstanceAs (DecidableEq RadarPhen)
  | .engine => inferInstanceAs (DecidableEq Empty)
  | .drivers => inferInstanceAs (DecidableEq Empty)
  | .clock => inferInstanceAs (DecidableEq Empty)
  | .software => inferInstanceAs (DecidableEq SoftwarePhen)

abbrev Val : (d : Dom) → PhenOf d → Type
  | .software, .call => Call
  | .legs, _ => Bool
  | .radar, _ => Bool

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .software, .call => ⟨.none⟩
  | .legs, _ => ⟨false⟩
  | .radar, _ => ⟨false⟩

def phenName : (d : Dom) → PhenOf d → String
  | .legs, .sensor => Architecture.phenName .legs .sensor
  | .radar, p => Architecture.phenName .radar p
  | .software, p => Architecture.phenName .software p

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .legs, .sensor => Architecture.phenDesignation .legs .sensor
  | .radar, p => Architecture.phenDesignation .radar p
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
    { domains := {.legs, .drivers, .software}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .drivers, .software}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.software, .drivers}, phenomena := {⟨.software, .call⟩} }]

abbrev Sig : Signature := diagram.signature

abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev sensor : Phen := ⟨.legs, .sensor⟩
@[match_pattern] abbrev low : Phen := ⟨.radar, .low⟩
@[match_pattern] abbrev call : Phen := ⟨.software, .call⟩

/-- The diagram of this level has each phenomenon of the function part, with
the same domains around it. -/
abbrev diagramRefinement : ContextDiagram.Refinement diagram Architecture.diagram where
  parent := id
  hom :=
    { map := fun
        | ⟨.legs, .sensor⟩ => Architecture.sensor
        | ⟨.radar, p⟩ => ⟨.radar, p⟩
        | ⟨.software, p⟩ => ⟨.software, p⟩
      denotation := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  phenomenon_inj := by decide
  owner := by decide
  shared := by decide

/-- A statement that is a formula with no ghost. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Temporal Sig) :=
  ⟨text, .atom (.formal (.ofLtl φ))⟩

end FunctionPart

namespace TimingPart

/-- The phenomena of each domain in the context of the timing part. -/
abbrev PhenOf : Dom → Type
  | .body => Empty
  | .legs => Empty
  | .radar => Empty
  | .engine => Empty
  | .drivers => Empty
  | .clock => ClockPhen
  | .software => SoftwarePhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype Empty)
  | .legs => inferInstanceAs (Fintype Empty)
  | .radar => inferInstanceAs (Fintype Empty)
  | .engine => inferInstanceAs (Fintype Empty)
  | .drivers => inferInstanceAs (Fintype Empty)
  | .clock => inferInstanceAs (Fintype ClockPhen)
  | .software => inferInstanceAs (Fintype SoftwarePhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq Empty)
  | .legs => inferInstanceAs (DecidableEq Empty)
  | .radar => inferInstanceAs (DecidableEq Empty)
  | .engine => inferInstanceAs (DecidableEq Empty)
  | .drivers => inferInstanceAs (DecidableEq Empty)
  | .clock => inferInstanceAs (DecidableEq ClockPhen)
  | .software => inferInstanceAs (DecidableEq SoftwarePhen)

abbrev Val : (d : Dom) → PhenOf d → Type
  | .software, .call => Call
  | .clock, _ => Bool

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .software, .call => ⟨.none⟩
  | .clock, _ => ⟨false⟩

def phenName : (d : Dom) → PhenOf d → String
  | .clock, p => Architecture.phenName .clock p
  | .software, p => Architecture.phenName .software p

def phenDesignation : (d : Dom) → PhenOf d → Designation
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
    { domains := {.software, .drivers}, phenomena := {⟨.software, .call⟩} },
    { domains := {.clock, .software}, phenomena := {⟨.clock, .tick⟩} }]

abbrev Sig : Signature := diagram.signature

abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev tick : Phen := ⟨.clock, .tick⟩
@[match_pattern] abbrev call : Phen := ⟨.software, .call⟩

/-- The diagram of this level has each phenomenon of the timing part, with
the same domains around it. -/
abbrev diagramRefinement : ContextDiagram.Refinement diagram Architecture.diagram where
  parent := id
  hom :=
    { map := fun
        | ⟨.clock, p⟩ => ⟨.clock, p⟩
        | ⟨.software, p⟩ => ⟨.software, p⟩
      denotation := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  phenomenon_inj := by decide
  owner := by decide
  shared := by decide

/-- A statement that is a formula with no ghost. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Temporal Sig) :=
  ⟨text, .atom (.formal (.ofLtl φ))⟩

end TimingPart

/-! ## The engines -/

/-- From a call of `engine_cutoff`, the engines are shut down. -/
def cutoffOnCall : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s call = Call.engine_cutoff))
    (.always (.action (atom% fun s => s cutoff = true))))

/-- The engines are not shut down before the first call of
`engine_cutoff`. -/
def cutoffOnlyOnCall : Ltl Sig :=
  .weakUntil (.action (atom% fun s => s cutoff = false))
    (.action (atom% fun s => s call = Call.engine_cutoff))

/-- The engines and the driver that commands them. A person who knows the
propulsion system reviews these statements. They replace `Engine.valve` of
the first example. -/
inductive Engine where
  | cutoff_on_call
  | cutoff_only_on_call
  deriving DecidableEq, Repr

instance : KeyName Engine := .ofRepr
instance : Fintype Engine :=
  ⟨{.cutoff_on_call, .cutoff_only_on_call}, by intro k; cases k <;> decide⟩

def Engine.stmt : Table Engine (Stmt Sig (Temporal Sig))
  | .cutoff_on_call => Architecture.stmt cutoffOnCall
      (cited "From the moment in which the software calls engine_cutoff, the engines are shut down."
        "JPL D-18709, p. 114: 'The descent engines are shut down by a command initiated by the flight software'. The report does not give the delay of the valves: 'from that moment' is an assumption of the example.")
  | .cutoff_only_on_call => Architecture.stmt cutoffOnlyOnCall
      (cited "The engines are not shut down before the software calls engine_cutoff."
        "Not from the report: an assumption of the example. The report names other ways to lose thrust; this statement excludes them.")

/-! ## The clock -/

/-- The clock does not stop. -/
def ticksRecur : Ltl TimingPart.Sig :=
  .always (.eventually (.action (atom% fun s => s TimingPart.tick = true)))

/-- After a tick, three moments have no tick: a period has room for the
calls of one pass. -/
def room : Ltl TimingPart.Sig :=
  .always (.implies (.action (atom% fun s => s TimingPart.tick = true))
    (.next (.and (.action (atom% fun s => s TimingPart.tick = false))
      (.next (.and (.action (atom% fun s => s TimingPart.tick = false))
        (.next (.action (atom% fun s => s TimingPart.tick = false))))))))

/-- The clock of the control cycle. A person who knows the flight computer
reviews these statements. -/
inductive Clock where
  | ticks_recur
  | room
  deriving DecidableEq, Repr

instance : KeyName Clock := .ofRepr
instance : Fintype Clock := ⟨{.ticks_recur, .room}, by intro k; cases k <;> decide⟩

/-- The statements about the clock, in the context of the timing part. -/
def TimingPart.clockStmt : Table Clock (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .ticks_recur => TimingPart.stmt Architecture.ticksRecur
      (cited "After each moment there is a tick."
        "JPL D-18709, p. 118: 'The touchdown sensors shall be sampled at 100-Hz rate.' The statement says only that the cycle does not stop.")
  | .room => TimingPart.stmt Architecture.room
      (cited "After a tick, the next three moments have no tick: a period has room for the three calls of one pass."
        "Not from the report: an assumption of the example. It is the speed of the processor against the period of 10 ms. A timing analysis of the binary supports it. It is the one statement that counts moments.")

/-- The statements about the clock at this level: those of the timing part,
after substitution. -/
def Clock.stmt : Table Clock (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) TimingPart.diagramRefinement.hom ∘ TimingPart.clockStmt

/-! ## The lander against the clock -/

/-- From a moment in which the sensor reports contact and the radar has not
sensed 40 m, the radar does not sense 40 m before the next tick.

Such a report is a false report at the deployment of the legs: the lander is
high then, and it does not come down to 40 m in one period. The statement
does not name the deployment, because the descent control cannot see it: a
statement that the rule `refineNarrow` introduces can read only what the
descent control sees or controls (`platformScope`). -/
def slowDescent : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s sensor = true ∧ s low = false))
    (.weakUntil (.action (atom% fun s => s low = false))
      (.action (atom% fun s => s tick = true))))

/-- The world is slow against the clock. A person who knows the descent
reviews this statement. It is in the reviewed development only. -/
inductive World where
  | slow_descent
  deriving DecidableEq, Repr

instance : KeyName World := .ofRepr
instance : Fintype World := ⟨{.slow_descent}, by intro k; cases k; decide⟩

def World.stmt : Table World (Stmt Sig (Temporal Sig))
  | .slow_descent => Architecture.stmt slowDescent
      (cited "From a moment in which the touchdown sensor reports contact and the radar has not sensed 40 m, the radar does not sense 40 m before the next tick."
        "JPL D-18709, p. 117: the deployments 'are complete at entry plus 4 minutes 13 seconds', and the lander is at the 40-meter gate at 'entry plus 5 minutes 16 seconds'. A report above 40 m is a false report at a deployment. The statement needs much less than the report gives: not in the same period of 10 ms.")

/-! # The function part

The ghost `St` is what the software has read and done. Each statement of the
function part says what a call needs from the ghost. The header for VeriFast
has the same ghost as the predicate `st`, and each statement as a
precondition. -/

/-- The ghost of the function part.

- `seen`: a call of `read_sensor` returned true. The filtering design
  forgets it at `wait_period`.
- `low`: the last call of `below_40m` returned true. The filtering design
  forgets it at `wait_period`.
- `readSensor`, `readRadar`: this pass has a call of `read_sensor`, of
  `below_40m`.
- `cut`: this pass has a call of `engine_cutoff`.

At the first moment, no pass is open: the first call of `wait_period` has
nothing to check. -/
structure St where
  seen : Bool := false
  low : Bool := false
  readSensor : Bool := true
  readRadar : Bool := true
  cut : Bool := false
  deriving DecidableEq, Repr

/-- The ghost after a call. `keep` is true for the latching design: it keeps
`seen` and `low` from one pass to the next. `sensor` and `low` are the values
of the phenomena in the moment of the call. -/
def St.next (keep : Bool) (g : St) (c : Call) (sensor low : Bool) : St :=
  match c with
  | .none => g
  | .wait_period => ⟨keep && g.seen, keep && g.low, false, false, false⟩
  | .read_sensor => { g with seen := g.seen || sensor, readSensor := true }
  | .below_40m => { g with low := low, readRadar := true }
  | .engine_cutoff => { g with cut := true }

/-- A moment with no call does not change the ghost. -/
theorem St.next_none (keep : Bool) (g : St) (sensor low : Bool) :
    St.next keep g .none sensor low = g := rfl

/-- The ghost of the latching design. -/
def latchStep : GStep FunctionPart.Sig St :=
  gstep% (init := {}) fun g s _ =>
    St.next true g (s FunctionPart.call) (s FunctionPart.sensor) (s FunctionPart.low)

/-- The ghost of the filtering design. -/
def filterStep : GStep FunctionPart.Sig St :=
  gstep% (init := {}) fun g s _ =>
    St.next false g (s FunctionPart.call) (s FunctionPart.sensor) (s FunctionPart.low)

/-- A call of `engine_cutoff` needs `seen` and `low`. -/
def prohibition : Ltl FunctionPart.Sig St :=
  .always (.action (atom% fun g s =>
    s FunctionPart.call = Call.engine_cutoff → g.seen = true ∧ g.low = true))

/-- A call of `wait_period` needs a complete pass: the two reads, and the
command if `seen` and `low` are true. -/
def passComplete : Ltl FunctionPart.Sig St :=
  .always (.action (atom% fun g s =>
    s FunctionPart.call = Call.wait_period →
      g.readSensor = true ∧ g.readRadar = true ∧ (g.seen = true ∧ g.low = true → g.cut = true)))

/-- The statements of the function part, for each design. A person compares
each one with the contract of a driver function in the generated header. -/
inductive Function where
  | latch_cut_needs_reading
  | latch_pass_complete
  | filter_cut_needs_reading
  | filter_pass_complete
  deriving DecidableEq, Repr

instance : KeyName Function := .ofRepr
instance : Fintype Function :=
  ⟨{.latch_cut_needs_reading, .latch_pass_complete, .filter_cut_needs_reading,
    .filter_pass_complete}, by intro k; cases k <;> decide⟩

/-- The statements of the function part, in its context. -/
def FunctionPart.functionStmt :
    Table Function (Stmt FunctionPart.Sig (Temporal FunctionPart.Sig))
  | .latch_cut_needs_reading =>
      ⟨cited "The software calls engine_cutoff only if a call of read_sensor returned true before, in this pass or in an earlier one, and the last call of below_40m returned true."
        "JPL D-18709, p. 117: 'the flight software does not reset the Indicator State to False: instead, the indicator remains as True', and the command needs 'Event Enabled'.",
       .atom (.formal (.ghosted latchStep prohibition))⟩
  | .latch_pass_complete =>
      ⟨cited "When the software calls wait_period, this pass has a call of read_sensor and a call of below_40m. If a call of read_sensor returned true before and the last call of below_40m returned true, this pass also has a call of engine_cutoff."
        "JPL D-18709, p. 116: 'If the Indicator State is True, the Indicator Health is Good, and the Touchdown Event is Enabled, the command to terminate thrust of the descent engines will be issued.' This statement does not have the health test.",
       .atom (.formal (.ghosted latchStep passComplete))⟩
  | .filter_cut_needs_reading =>
      ⟨cited "The software calls engine_cutoff only if a call of read_sensor returned true in this pass, and the last call of below_40m in this pass returned true."
        "JPL D-18709, p. 116: 'a line of code (Indicator State = False) that the Mars 2001 program added to correct the logic'. With that line, the Indicator State is from the samples of the current cycle.",
       .atom (.formal (.ghosted filterStep prohibition))⟩
  | .filter_pass_complete =>
      ⟨cited "When the software calls wait_period, this pass has a call of read_sensor and a call of below_40m. If a call of read_sensor returned true in this pass and the last call of below_40m in this pass returned true, this pass also has a call of engine_cutoff."
        "JPL D-18709, p. 117: 'The correction provided by the 2001 flight software would prevent descent engine shutdown until the real touchdown occurs.'",
       .atom (.formal (.ghosted filterStep passComplete))⟩

/-- The statements of the function part at this level: after substitution. -/
def Function.stmt : Table Function (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) FunctionPart.diagramRefinement.hom ∘ FunctionPart.functionStmt

/-! # The timing part -/

/-- At each tick, the software calls `wait_period`: it has ended its pass. -/
def waitsAtTick : Ltl TimingPart.Sig :=
  .always (.action (atom% fun s =>
    s TimingPart.tick = true → s TimingPart.call = Call.wait_period))

/-- From a call of a pass to the next call of `wait_period`, there is no
tick. -/
def inPeriod : Ltl TimingPart.Sig :=
  .always (.implies
    (.action (atom% fun s => s TimingPart.call = Call.read_sensor ∨
      s TimingPart.call = Call.below_40m ∨ s TimingPart.call = Call.engine_cutoff))
    (.weakUntil (.action (atom% fun s => s TimingPart.tick = false))
      (.action (atom% fun s => s TimingPart.call = Call.wait_period))))

/-- The software calls `wait_period` again and again. -/
def passesRecur : Ltl TimingPart.Sig :=
  .always (.eventually (.action (atom% fun s => s TimingPart.call = Call.wait_period)))

/-- The statements of the timing part. `waits_at_tick` is the specification.
`in_period` and `passes_recur` are the designed behavior. -/
inductive Timing where
  | waits_at_tick
  | in_period
  | passes_recur
  deriving DecidableEq, Repr

instance : KeyName Timing := .ofRepr
instance : Fintype Timing :=
  ⟨{.waits_at_tick, .in_period, .passes_recur}, by intro k; cases k <;> decide⟩

/-- The statements of the timing part, in its context. -/
def TimingPart.timingStmt : Table Timing (Stmt TimingPart.Sig (Temporal TimingPart.Sig))
  | .waits_at_tick => TimingPart.stmt waitsAtTick
      (cited "In each moment with a tick, the software calls wait_period: it ended its pass before the tick."
        "JPL D-18709, p. 118: 'The touchdown sensors shall be sampled at 100-Hz rate.' That the software ends each pass in its period is an assumption of the example. A bound from a timing analysis of the binary, less than the period, supports it. No tool of this example gives it.")
  | .in_period => TimingPart.stmt inPeriod
      "From each call of read_sensor, below_40m or engine_cutoff to the next call of wait_period, there is no tick: each pass is inside one period."
  | .passes_recur => TimingPart.stmt passesRecur
      "After each moment, the software calls wait_period again."

/-- The statements of the timing part at this level: after substitution. -/
def Timing.stmt : Table Timing (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) TimingPart.diagramRefinement.hom ∘ TimingPart.timingStmt

/-! ## A statement that the timing part cannot have -/

/-- A report of the sensor stays to the next tick. It is about the world,
not about the software: see `Wrong.world_waits`. -/
def worldWaits : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s sensor = true))
    (.weakUntil (.action (atom% fun s => s sensor = true))
      (.action (atom% fun s => s tick = true))))

/-- A wrong way to write the timing part: "the world waits for the software".
At this level the statement is in the scope of a specification, and the
software cannot satisfy it (`world_waits_not_consistent`). The context of the
timing part has no `sensor`, so the statement has no form there. No problem
uses it. -/
inductive Wrong where
  | world_waits
  deriving DecidableEq, Repr

instance : KeyName Wrong := .ofRepr
instance : Fintype Wrong := ⟨{.world_waits}, by intro k; cases k; decide⟩

def Wrong.stmt : Table Wrong (Stmt Sig (Temporal Sig))
  | .world_waits => Architecture.stmt worldWaits
      "From a moment in which the touchdown sensor reports contact, it reports contact at each moment before the next tick. (A test: not a specification of the software.)"

/-! ## The platform -/

/-- The platform: what the program runs on, as VeriFast assumed it. The
statements are informal. They are not domain knowledge about the lander, so
they are in no `W`. They are in the platform of an implementation. -/
inductive Tool where
  /-- How the C program and the ghost state of VeriFast are a behavior. -/
  | harness
  /-- What the functions that read the hardware return. -/
  | drivers
  /-- The tool has the correct model of the language. -/
  | c_semantics
  deriving DecidableEq, Repr

instance : KeyName Tool := .ofRepr
instance : Fintype Tool := ⟨{.harness, .drivers, .c_semantics}, by intro k; cases k <;> decide⟩

/-- The platform statements, in the context of the function part. -/
def FunctionPart.toolStmt : Table Tool (Stmt FunctionPart.Sig (Temporal FunctionPart.Sig))
  | .harness =>
    ⟨(cited "The platform starts one function of the type entry of the generated header. Each call of a driver function by the program is one moment with that value of call, in the order of the program, and each other moment has no call. At each call, the ghost predicate st of the generated header has the value of the ghost of the function part."
      "Not from the report: it describes the generated header of this example."),
     .atom (.informal ⟨"harness", ⟨"the generated header gen_latch.h or gen_filter.h"⟩, {FunctionPart.call}⟩)⟩
  | .drivers =>
    ⟨(cited "A call of read_sensor() returns the value of sensor in the moment of the call, and a call of below_40m() returns the value of low in the moment of the call."
      "Not from the report: it describes the two driver functions. The report says that the software reads the sensors from the input/output card (p. 116)."),
     .atom (.informal ⟨"drivers", ⟨"read_sensor and below_40m in the generated header"⟩, {FunctionPart.call, FunctionPart.sensor, FunctionPart.low}⟩)⟩
  | .c_semantics =>
    ⟨(cited "The platform runs C as VeriFast models it."
      "Not from the report: it is the trust in VeriFast."),
     .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩, {FunctionPart.call}⟩)⟩

/-- The platform statements at this level: after substitution. -/
def Tool.stmt : Table Tool (Stmt Sig (Temporal Sig)) :=
  Stmt.subst (F := Temporal) FunctionPart.diagramRefinement.hom ∘ FunctionPart.toolStmt

/-! # The table of the architecture level -/

/-- The keys of the new statements. -/
abbrev New : Type := Engine ⊕ Clock ⊕ World ⊕ Function ⊕ Timing ⊕ Tool ⊕ Wrong

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq New := KeyEq.dec

/-- The keys: those of the system level, and those of the new statements. -/
abbrev K : Type := LanderCalls.K ⊕ New

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

/-- The new statements. -/
abbrev newStmts : Table New (Stmt Sig (Temporal Sig)) :=
  Engine.stmt ⊕ₜ Clock.stmt ⊕ₜ World.stmt ⊕ₜ Function.stmt ⊕ₜ Timing.stmt ⊕ₜ Tool.stmt ⊕ₜ
    Wrong.stmt

/-- The statements of the system level after substitution, and the new
statements. -/
abbrev stmts : Table K (Stmt Sig (Temporal Sig)) :=
  (Stmt.subst (F := Temporal) diagramRefinement.hom ∘ LanderCalls.stmts) ⊕ₜ newStmts

/-- The context of the architecture level: the context diagram and the
table. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := K
  stmts := stmts

/-- This level refines the system level. Each statement of the system level
is in the table, after substitution. -/
abbrev refinement : Context.Refinement LanderCalls.ctx ctx where
  diagram := diagramRefinement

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

/-- This level has each phenomenon and each statement of the function
part. -/
abbrev refinement : Context.Refinement ctx Architecture.ctx where
  diagram := diagramRefinement
  key := ⟨Sum.elim (fun k => (KeyIn.lift k : Architecture.K))
    (fun k => (KeyIn.lift k : Architecture.K)), by decide⟩
  stmts := fun k => by rcases k with k | k <;> rfl

end FunctionPart

namespace TimingPart

/-- The keys of the timing part: the clock, and its statements. -/
abbrev K : Type := Clock ⊕ Timing

instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Temporal Sig)) := clockStmt ⊕ₜ timingStmt

/-- The context of the timing part. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := K
  stmts := stmts

/-- This level has each phenomenon and each statement of the timing
part. -/
abbrev refinement : Context.Refinement ctx Architecture.ctx where
  diagram := diagramRefinement
  key := ⟨Sum.elim (fun k => (KeyIn.lift k : Architecture.K))
    (fun k => (KeyIn.lift k : Architecture.K)), by decide⟩
  stmts := fun k => by rcases k with k | k <;> rfl

end TimingPart

/-! # The check for moments -/

/-- Each new statement but `Clock.room` passes the check: it has no `○`, no
action of it reads the next state, and the update of its ghost reads one
state. `St.next_none` says that a moment with no call does not change the
ghost. The statements of the system level pass it too
(`LanderCalls.stutterFree`). -/
theorem stutterFree : ∀ k : New, k ≠ ↑Clock.room → (newStmts k).stutterFree = true := by
  native_decide

/-- `Clock.room` does not pass: it counts moments. -/
theorem room_counts_moments : (Clock.stmt .room).stutterFree = false := by
  native_decide

/-! # The machines -/

/-- The machine of the system level, in this context. -/
abbrev controlMachine : Finset Dom := {.software, .drivers, .clock, .engine}

/-- Lean calculates it from the refinement. -/
theorem controlMachine_eq :
    diagramRefinement.fiber Lander.controlMachine = controlMachine := by
  decide

/-- The classes that the context gives for the descent control. -/
def controlClass : Phen → Class
  | landed => .eh
  | deploying => .eh
  | low => .ev
  | sensor => .ev
  | cutoff => .sv
  | tick => .sh
  | call => .sh

/-- Lean calculates the classes from the context. They are those of the
table. -/
theorem controlClass_eq : diagram.classOf controlMachine = controlClass := by
  decide

/-- The smaller machine: the flight software. The drivers, the clock and the
engines are in its environment. It sees the sensor, the radar and the tick,
and it controls the calls. It cannot see that the engines are shut down. -/
abbrev softwareMachine : Finset Dom := controlMachine \ {.engine, .drivers, .clock}

/-- The classes that the context gives for the flight software. -/
def softwareClass : Phen → Class
  | landed => .eh
  | deploying => .eh
  | low => .ev
  | sensor => .ev
  | cutoff => .eh
  | tick => .ev
  | call => .sv

/-- Lean calculates the classes from the context. They are those of the
table. -/
theorem softwareClass_eq : diagram.classOf softwareMachine = softwareClass := by
  decide

end LanderCalls.Architecture

/-! # Evidence -/

namespace LanderCalls.Architecture

abbrev Cert : Type → Type := VerifierCertificate

abbrev Trust : Type := ToolResult ctx Cert

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J (Γ : Context Temporal) : Justification (Claim Γ) :=
  fun c => ByProof (Γ.Interp Trace) c

end LanderCalls.Architecture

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
| timing | the clock | `Timing.in_period`, `Timing.passes_recur` | `Timing.waits_at_tick` | none |

No statement of the function part reads `tick`. No statement of the timing
part reads `sensor` or `low`. Obligation 1 of the join is where the two meet:
with the domain knowledge of `software`, the two designed behaviors give the
design. -/

namespace LanderCalls

open Architecture

/-- The timing part, in its context. It is the same in the two
developments. -/
def Architecture.TimingPart.timing : Problem TimingPart.ctx where
  name := "timing"
  machine := {.software}
  W := {↑Clock.ticks_recur, ↑Clock.room}
  R := {↑Timing.in_period, ↑Timing.passes_recur}

/-- The specification of the timing part. No program implements it in this
example. -/
def Architecture.TimingPart.timing.solution : Solution TimingPart.K where
  name := "timing"
  S := {↑Timing.waits_at_tick}

/-- The function part of the latching design, in its context. -/
def Architecture.FunctionPart.naive : Problem FunctionPart.ctx where
  name := "naive_function"
  machine := {.software}
  W := ∅
  R := {↑Function.latch_cut_needs_reading, ↑Function.latch_pass_complete}

/-- Its specification: the contracts of the driver functions. -/
def Architecture.FunctionPart.naive.solution : Solution FunctionPart.K where
  name := "naive_function"
  S := {↑Function.latch_cut_needs_reading, ↑Function.latch_pass_complete}

/-- The function part of the filtering design, in its context. -/
def Architecture.FunctionPart.reviewed : Problem FunctionPart.ctx where
  name := "reviewed_function"
  machine := {.software}
  W := ∅
  R := {↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete}

/-- Its specification: the contracts of the driver functions. -/
def Architecture.FunctionPart.reviewed.solution : Solution FunctionPart.K where
  name := "reviewed_function"
  S := {↑Function.filter_cut_needs_reading, ↑Function.filter_pass_complete}

/-- The timing part at this level: the lifted problem. The rule `project`
goes from it to `TimingPart.timing`. -/
abbrev timing : Problem Architecture.ctx := TimingPart.timing.lift TimingPart.refinement

/-- The specification of the timing part at this level. -/
abbrev timing.solution : Solution Architecture.K :=
  TimingPart.timing.solution.lift TimingPart.refinement

/-- What the software knows about the engines and the clock. The rule
`refineNarrow` introduces these statements. -/
abbrev insideControl : Finset Architecture.K :=
  {↑Engine.cutoff_on_call, ↑Engine.cutoff_only_on_call, ↑Clock.ticks_recur, ↑Clock.room}

namespace Naive

/-- `endToEnd` in the finer context, with the drivers, the clock and the
engines in the environment. The machine is the flight software. The domain
knowledge is that of `endToEnd`, the engines, and the clock. The requirement
is the latching design. -/
abbrev software : Problem Architecture.ctx :=
  endToEnd.refineNarrow refinement design {.engine, .drivers, .clock} "naive_software"
    (endToEnd.W.map refinement.key ∪ insideControl)

/-- The function part at this level: the lifted problem. The rule `project`
goes from it to `FunctionPart.naive`. -/
abbrev function : Problem Architecture.ctx := FunctionPart.naive.lift FunctionPart.refinement

/-- The specification of the function part at this level. -/
abbrev function.solution : Solution Architecture.K :=
  FunctionPart.naive.solution.lift FunctionPart.refinement

/-- The two parts of `software`. -/
abbrev parts : Fin 2 → Problem Architecture.ctx := ![function, timing]

end Naive

namespace Reviewed

/-- `endToEnd` in the finer context, with the drivers, the clock and the
engines in the environment. The domain knowledge also has
`World.slow_descent`: the lander against the clock. The requirement is the
filtering design. -/
abbrev software : Problem Architecture.ctx :=
  endToEnd.refineNarrow refinement design {.engine, .drivers, .clock} "reviewed_software"
    (endToEnd.W.map refinement.key ∪ insideControl ∪ {↑World.slow_descent})

/-- The function part at this level: the lifted problem. The rule `project`
goes from it to `FunctionPart.reviewed`. -/
abbrev function : Problem Architecture.ctx := FunctionPart.reviewed.lift FunctionPart.refinement

/-- The specification of the function part at this level. -/
abbrev function.solution : Solution Architecture.K :=
  FunctionPart.reviewed.solution.lift FunctionPart.refinement

/-- The two parts of `software`. -/
abbrev parts : Fin 2 → Problem Architecture.ctx := ![function, timing]

end Reviewed

end LanderCalls
