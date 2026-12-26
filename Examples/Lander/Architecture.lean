import DarkCorners.ContractVerifier
import Examples.Lander.Model

/-!
# lander: the architecture level

The system level (`Model.lean`) has one domain `control`, the descent
control. This file says what is inside it: the flight software and the
descent engines.

- `diagram`: the finer context diagram.
- `refinement`: which domain and which phenomenon of the system level became
  which. `control` became `software` and `engine`, and `cutoff` is now a
  phenomenon of the engine.
- `ctx`: the finer diagram with its table: the statements of the system
  level, about the phenomena of the finer diagram, and the new statements: the
  valve of the engines, the platform of the program, and the contracts of the
  function `step`.
- `Naive.software` and `Reviewed.software`: the problem of the flight
  software in each development.

The rule `refineNarrow` goes from the problem of the system level to the
problem of the software. The machine is the flight software only. The engine
valve is its domain knowledge (`W`), and the design is its requirement (`R`).
Its specification is the contract of the function `step` of the C file: the
postcondition of `step`, as formulas. It says what the software commands in
each cycle.

The C file is not a level, and it is not a statement. It is in the
implementation of the contract (`Examples/Lander.lean`): the program, the
platform that VeriFast assumed (`Tool`), and the certificate of VeriFast,
which names the contract as what the tool proved.

`Engine.valve` is not from the report of the review board. It is an
assumption of the example.

This file has the definitions that a reviewer must read. It has no proofs.
-/

open DarkCorners

namespace Lander.Architecture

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
  /-- The flight software: the function `step`. -/
  | software
  deriving DecidableEq, Repr, Fintype

inductive EnginePhen where
  | cutoff
  deriving DecidableEq, Repr, Fintype

inductive SoftwarePhen where
  | cmd
  | indicated
  deriving DecidableEq, Repr, Fintype

/-- The phenomena that the engines control. -/
abbrev engineSig : Signature where
  Phenomenon := EnginePhen
  phenomenonName := KeyName.name
  denotation := fun _ => Bool
  designation
    | .cutoff => ⟨"the descent engines are shut down"⟩

/-- The phenomena that the flight software controls. -/
abbrev softwareSig : Signature where
  Phenomenon := SoftwarePhen
  phenomenonName := KeyName.name
  denotation := fun _ => Bool
  designation
    | .cmd => ⟨"the flight software commands the shutdown of the descent engines in this cycle"⟩
    | .indicated => ⟨"the global variable indicated of latch.c is true at the end of this cycle"⟩

/-- The context diagram. Each interface gives the domains that it connects
and the phenomena that they share.

    body ──cutoff── engine ──cmd── software ──sensor── legs
                                         └──low── radar
-/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain
    | .body => bodySig
    | .legs => legsSig
    | .radar => radarSig
    | .engine => engineSig
    | .software => softwareSig
  interfaces := [
    { domains := {.legs, .software}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .software}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.software, .engine}, phenomena := {⟨.software, .cmd⟩} },
    { domains := {.engine, .body}, phenomena := {⟨.engine, .cutoff⟩} }]

/-- The signature of the architecture level: calculated from the domains. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev landed : Phen := ⟨.body, .landed⟩
@[match_pattern] abbrev deploying : Phen := ⟨.legs, .deploying⟩
@[match_pattern] abbrev low : Phen := ⟨.radar, .low⟩
@[match_pattern] abbrev sensor : Phen := ⟨.legs, .sensor⟩
@[match_pattern] abbrev cutoff : Phen := ⟨.engine, .cutoff⟩
@[match_pattern] abbrev cmd : Phen := ⟨.software, .cmd⟩
/-- The latch of `latch.c`. No interface has it: it is inside the software. -/
@[match_pattern] abbrev indicated : Phen := ⟨.software, .indicated⟩

/-! ## The refinement of the diagram -/

/-- From the system level to this level. `control` became `software` and
`engine`. The engine controls `cutoff`. The command and the latch of the
software are new. -/
abbrev diagramRefinement : ContextDiagram.Refinement Lander.diagram diagram where
  parent := fun
    | .body => .body
    | .legs => .legs
    | .radar => .radar
    | .engine | .software => .control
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

/-! ## The engine valve -/

/-- The engine valve. A person who knows the propulsion system reviews it. -/
inductive Engine where
  | valve
  deriving DecidableEq, Repr

def Engine.stmt : Table Engine (Stmt Sig (Ltl Sig))
  | .valve => .formal
      (cited "The engines are shut down in a cycle exactly when the software commands the shutdown in that cycle."
        "JPL D-18709, p. 114: 'The descent engines are shut down by a command initiated by the flight software'. The report does not give the delay of the valves: 'in that cycle' is an assumption of the example.")
      (□ atom% fun s => s cutoff = true ↔ s cmd = true)

/-! ## The platform -/

/-- The platform: what the program runs on, as VeriFast assumed it. The
statements are informal. They are not domain knowledge about the lander, so
they are in no `W`. They are in the platform of an implementation. -/
inductive Tool where
  /-- How the C program and the ghost state of VeriFast are an instant. -/
  | harness
  /-- What the functions that read the hardware return. -/
  | drivers
  /-- The initial value of the latch of `latch.c`. -/
  | latch_init
  /-- The tool has the correct model of the language. -/
  | c_semantics
  deriving DecidableEq, Repr

def Tool.stmt : Table Tool (Stmt Sig (Ltl Sig))
  | .harness => .informal
      (cited "The platform calls step one time in each control cycle, and nothing else. In the call for instant n, the ghost predicate cycle(n, c) holds the value c of cmd at instant n, and sensor_at(n) and low_at(n) are the values of sensor and low at instant n."
        "Not from the report: it describes harness.h of this example. The report gives the rate: p. 118, 'The touchdown sensors shall be sampled at 100-Hz rate.'")
      "harness" "harness.h" {cmd, sensor, low}
  | .drivers => .informal
      (cited "In a control cycle, read_sensor() returns the value of sensor, and below_40m() returns the value of low."
        "Not from the report: it describes the two driver functions of harness.h. The report says that the software reads the sensors from the input/output card (p. 116).")
      "drivers" "read_sensor and below_40m in harness.h" {sensor, low}
  | .latch_init => .informal
      (cited "At the first call of step, the global variable indicated of latch.c is false, and only step writes it."
        "Not from the report: it describes latch.c of this example. It agrees with the report, p. 116: at the start of the sequence 'Indicator State is set to False'.")
      "latch_init" "the global indicated in latch.c" {indicated}
  | .c_semantics => .informal
      (cited "The platform runs C as VeriFast models it."
        "Not from the report: it is the trust in VeriFast.")
      "c_semantics" "VeriFast 26.10, symbolic execution of C" {cmd}

/-! # The software, its specification

`S` of `software` is the contract of `step`: its postcondition, as formulas.
Each formula is a transcription of a line of `Examples/Lander/vf/spec.gh`. The certificate names these
statements as what VeriFast proved.

In `spec.gh`, the command of `step` in `latch.c` at instant `n` is
`latch_cmd(n) = low_at(n) && seen_upto(n)`: the radar has sensed 40 m, and the
sensor has reported contact at instant `n` or before. The three statements of
the latch say this about the command, and about nothing else. The global
variable `indicated` of `latch.c` is inside the software: a specification
cannot read it (`Lander.latch_state_is_not_a_spec`). `Latching.eq` and `latching_of_eq` show that the three statements
and the line of `spec.gh` say the same.

The statements have the form of the latching design, with the command in the
place of the shutdown of the engines. -/

/-- What `latch.c` does with its latch: `seen_upto(succ(m)) =
sensor_at(succ(m)) || seen_upto(m)`. It is not a statement of the contract:
it reads `indicated`, and `indicated` is inside the machine. -/
def latchState : Ltl Sig :=
  □ action% fun s s' =>
    s' indicated = true ↔ (s' sensor = true ∨ s indicated = true)

/-- The contracts of `step`. A person compares each one with `spec.gh` and
with the annotation of `step` in the C file. -/
inductive Contract where
  | latch_after_reading
  | latch_only_low
  | latch_waits_for_reading
  | filter_cmd
  deriving DecidableEq, Repr

def Contract.stmt : Table Contract (Stmt Sig (Ltl Sig))
  -- `latch_cmd(n)` if `low_at(n)` and `sensor_at(k)` for some `k ≤ n`.
  | .latch_after_reading => .formal
      "After the touchdown sensor has reported contact, the software commands the shutdown in each cycle in which the radar has sensed 40 m. (latch.c: cycle(n, latch_cmd(n)), with seen_upto(n))"
      (□ (.implies (atom% fun s => s sensor = true)
         (□ atom% fun s => s low = true → s cmd = true)))
  -- `latch_cmd(n)` only if `low_at(n)`.
  | .latch_only_low => .formal
      "The software commands the shutdown only in a cycle in which the radar has sensed 40 m. (latch.c: cycle(n, latch_cmd(n)), with low_at(n))"
      (□ atom% fun s => s cmd = true → s low = true)
  -- `latch_cmd(n)` only if `seen_upto(n)`.
  | .latch_waits_for_reading => .formal
      "The software does not command the shutdown before the touchdown sensor has reported contact. (latch.c: cycle(n, latch_cmd(n)), with seen_upto(n))"
      (.weakUntil (atom% fun s => s cmd = false) (atom% fun s => s sensor = true))
  -- `filter_cmd(n) = low_at(n) && sensor_at(n)`.
  | .filter_cmd => .formal
      "In each cycle, the software commands the shutdown exactly when the radar has sensed 40 m and the touchdown sensor reports contact. (filter.c: cycle(n, filter_cmd(n)))"
      (□ atom% fun s => s cmd = true ↔ (s low = true ∧ s sensor = true))

/-! # The table of the architecture level -/

/-- The context of the architecture level: the finer diagram, the statements
of the system level after substitution, and the new statements. The keys are
those of the system level and those of the new statements. -/
abbrev ctx : Context Ltl :=
  Lander.ctx.extend diagramRefinement (Engine.stmt ⊕ₜ Tool.stmt ⊕ₜ Contract.stmt)

/-- This level refines the system level. Each statement of the system level
is in the table, after substitution. -/
abbrev refinement : Context.Refinement Lander.ctx ctx where
  diagram := diagramRefinement

/-! # The machines -/

/-- The machine of the system level, in this context: the flight software
with the engines. The command of the software to the engines is inside it. -/
abbrev controlMachine : Finset Dom := {.software, .engine}

/-- Lean calculates it from the refinement. -/
theorem controlMachine_eq : diagramRefinement.fiber Lander.controlMachine = controlMachine := by
  decide

/-- The classes that the context gives for the descent control. -/
def controlClass : Phen → Class
  | landed => .eh
  | deploying => .eh
  | low => .ev
  | sensor => .ev
  | cutoff => .sv
  | cmd => .sh
  | indicated => .sh

/-- Lean calculates the classes from the context. They are those of the
table. -/
theorem controlClass_eq : diagram.classOf controlMachine = controlClass := by
  decide

/-- The smaller machine: the flight software, the function `step`. The
engines are in its environment. It sees the sensor and the radar, and it
controls the command. It cannot see that the engines are shut down. The latch
`indicated` is inside it: the environment does not see it. -/
abbrev softwareMachine : Finset Dom := controlMachine \ {.engine}

/-- The classes that the context gives for the flight software. -/
def softwareClass : Phen → Class
  | landed => .eh
  | deploying => .eh
  | low => .ev
  | sensor => .ev
  | cutoff => .eh
  | cmd => .sv
  | indicated => .sh

/-- Lean calculates the classes from the context. They are those of the
table. -/
theorem softwareClass_eq : diagram.classOf softwareMachine = softwareClass := by
  decide

/-! # Evidence -/

abbrev Cert : Type → Type := VerifierCertificate

abbrev Trust : Type := ToolResult ctx Cert

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J (Γ : Context Ltl) : Justification (Claim (.relative Trace) Γ) :=
  fun c => ByProof (Γ.Interp Trace) c

/-- The evidence for a claim of a development that starts from the informal statements:
a proof in Lean, or a text. A reading of a sentence has a text only. -/
abbrev JInformal (Γ : Context Ltl) : Justification (Claim (.relative Trace) Γ) :=
  fun c => ByProof (Γ.Interp Trace) c ⊕ ByText c

end Lander.Architecture

namespace Lander

open Architecture

/-! # The naive development -/

namespace Naive

/-- `endToEnd` in the finer context, with the engines in the environment: the
result of the rule `refineNarrow`. The machine is the flight software, the
valve is the domain knowledge (`W`), and the design is the requirement
(`R`). -/
abbrev software : Problem Architecture.ctx :=
  endToEnd.refineNarrow refinement design {.engine} "naive_software" {↑Engine.valve}

/-- The specification of `software`: the contract of `step`. -/
def software.solution : Solution Architecture.ctx.K where
  name := "naive_software"
  S := {↑Contract.latch_after_reading, ↑Contract.latch_only_low,
    ↑Contract.latch_waits_for_reading}

/-- The certificate of VeriFast for `latch.c`, with the contract as the
reading of `step`. What the tool proved is the postcondition, not a
consequence of it. -/
def vf : Cert Architecture.ctx.K where
  entry_proved := [
    ⟨"step", [Tool.latch_init],
      [Contract.latch_after_reading, Contract.latch_only_low,
        Contract.latch_waits_for_reading]⟩]
  extern_assumed := [
    ⟨"read_sensor", [], [Tool.drivers]⟩,
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on latch.c, with harness.h and spec.gh"

end Naive

/-! # The reviewed development -/

namespace Reviewed

/-- `endToEnd` in the finer context, with the engines in the environment: the
result of the rule `refineNarrow`. The machine is the flight software, the
valve is the domain knowledge (`W`), and the design is the requirement
(`R`). -/
abbrev software : Problem Architecture.ctx :=
  endToEnd.refineNarrow refinement design {.engine} "reviewed_software" {↑Engine.valve}

/-- The specification of `software`: the contract of `step`. -/
def software.solution : Solution Architecture.ctx.K where
  name := "reviewed_software"
  S := {↑Contract.filter_cmd}

/-- The certificate of VeriFast for `filter.c`, with the contract as the
reading of `step`. -/
def vf : Cert Architecture.ctx.K where
  entry_proved := [
    ⟨"step", [], [Contract.filter_cmd]⟩]
  extern_assumed := [
    ⟨"read_sensor", [], [Tool.drivers]⟩,
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on filter.c, with harness.h and spec.gh"

end Reviewed

end Lander
