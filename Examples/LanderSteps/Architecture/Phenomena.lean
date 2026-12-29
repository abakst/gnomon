module

public import DarkCorners.ContractVerifier.Presentation
public import Examples.LanderSteps.System.Model
public import Mathlib.Data.Fintype.Sum

/-!
# lander with steps: the phenomena of the architecture level

The domains, the phenomena and the diagram of the architecture level. See
`Architecture/Model.lean` for what they mean.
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

/-- The driver functions: the functions of C with no body. -/
inductive Driver where
  /-- `read_sensor()`: it returns the value of `sensor`. -/
  | read_sensor
  /-- `below_40m()`: it returns the value of `low`. -/
  | below_40m
  /-- `engine_cutoff()`: the command to shut the engines down. -/
  | engine_cutoff
  deriving DecidableEq, Repr, Fintype

/-- An action of the software on the channel: the return of the open entry
function (`endPass`), or a call of a driver function. -/
inductive SoftwareAction where
  /-- The return of the open entry function, `init` or `step`. The pass
  ends. The platform answers at the next tick, with a call of `step`. -/
  | endPass
  /-- The call of a driver function. -/
  | call (d : Driver)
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

end LanderSteps.Architecture
