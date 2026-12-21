import DarkCorners.Problems
import DarkCorners.Trace
import DarkCorners.ContractVerifier

/-!
# lander: the model

The touchdown monitor of a Mars lander, after the loss of Mars Polar Lander
in December 1999.

During the powered descent, the descent engines fire. They must stop when the
lander is on the surface, and not before. The flight software cannot see
that the lander is on the surface. It sees a touchdown sensor on a leg, and a
radar altimeter.

The most probable cause of the loss, as the JPL Special Review Board reported
it (JPL D-18709, 22 March 2000, section 7.7.2): when the legs deploy, at about
1500 m, the touchdown sensors can give a short false signal. Tests of the
legs showed it. The system requirements said that the software must not use
the sensors above 40 m, but not why, and the software requirements left that
sentence out. No flight data confirms the cause: the board says that other
failure modes cannot be ruled out. The software kept
("latched") a touchdown indication that it read at deployment. At 40 m it
began to use the indication, and it shut the engines down. The lander fell
about 40 m.

## Two developments

The example has two developments of the same requirements. They differ in
the domain knowledge `W` about the touchdown sensor.

- **naive**: "the sensor reports contact only when the lander is on the
  surface" (`Landing.reads_only_on_contact`). With this `W`, a design that
  latches the indication is correct, and its code verifies.
- **reviewed**: a person who knows the legs reads the `W` of the naive
  development and rejects that statement. The test of the legs is a
  falsifier for it (`Observation.deploy_test`). The reviewed `W` says what the
  test showed: a false report happens only while the legs deploy
  (`Landing.spurious_at_deploy`), and the legs deploy above 40 m
  (`Landing.deploys_high`). With this `W`, the latching design is not
  adequate (`Candidate.latchReviewed`). A design that uses the reading of
  the current cycle only is adequate.

## The problem and its cut

Each development starts from one problem, `endToEnd`: the lander, its legs,
its radar and the engine valve (`W`), and the requirements of the mission
(`R`). The machine is the flight software.

A cut divides the problem at a design for the engines (`system.solution`):

- `system`, the higher step: the lander, its legs and its radar (`W`), with
  the design for the engines, give the requirements of the mission.
- `software`, the lower problem: the engine valve (`W`), the contract of the
  function `step` of the C file (`S`), and the design for the engines (`R`).
  The contract is the postcondition of `step`, as formulas. It says what the
  software commands in each cycle.

Each claim of the two has a proof in Lean.

## The implementation

The C file is not a level, and it is not a statement. It is in the
implementation of the contract (`Examples/Lander.lean`): the program, the
platform that VeriFast assumed (`Tool`), and the certificate of VeriFast,
which names the contract as what the tool proved.

## Simplifications

The model is smaller than the lander that the report describes. A reviewer
must know these differences.

- **One sensor.** The lander has three legs, with one sensor each. The first
  one that senses touchdown shuts the engines down. `sensor` is "one of the
  three".
- **Two samples.** The software accepts a reading only after two consecutive
  samples that are on. `sensor` is that accepted reading, not one sample. A
  transient shorter than 10 ms is thus not a report.
- **The radar.** The radar is powered off at 40 m. The software keeps a flag
  that the radar sensed 40 m. `low` is that event, not a reading of the radar
  at each instant. `Landing.low_stays` says that the event stays.
- **No health check.** At the 40 m gate, the software that flew tests each
  sensor one time: a sensor that reads contact there is marked as failed and
  ignored after that. The latching design of the model does not have this
  test. The software that flew thus does not satisfy `Latch.cuts_after_reading`
  when a sensor reads contact at the gate. The loss does not depend on the
  test: the false report is at deployment, and the sensor reads "no contact"
  at the gate.
- **`Landing.spurious_at_deploy` and `Landing.contact_reads` are stronger than
  the report.** The report gives the deployment as the known cause of a false
  report. It also names failed sensors, in the two directions, and it says
  that the magnetic field at the sensor can fluctuate. The two statements
  exclude these.
- **`Mission.cutoff_after_landing` is weaker than the real requirement.** The
  report says that the thrust must end within 50 ms after touchdown. The
  model says "at that instant or later".
- **`Engine.valve` is not from the report.** It is an assumption of the
  example.

This file has the definitions that a reviewer must read. It has no proofs.
-/

open DarkCorners

namespace Lander

/-! ## Phenomena

An instant is one control cycle of the flight software (10 ms). Each
phenomenon is a Boolean. -/

/-- The domains of the lander. A domain controls its phenomena. -/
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
  deriving DecidableEq, Repr

instance : Fintype Dom :=
  ⟨{.body, .legs, .radar, .engine, .software}, by intro d; cases d <;> decide⟩

instance : KeyName Dom := .ofRepr

inductive BodyPhen where
  | landed
  deriving DecidableEq, Repr

inductive LegsPhen where
  | deploying
  | sensor
  deriving DecidableEq, Repr

inductive RadarPhen where
  | low
  deriving DecidableEq, Repr

inductive EnginePhen where
  | cutoff
  deriving DecidableEq, Repr

inductive SoftwarePhen where
  | cmd
  | indicated
  deriving DecidableEq, Repr

instance : Fintype BodyPhen := ⟨{.landed}, by intro p; cases p; decide⟩
instance : Fintype LegsPhen := ⟨{.deploying, .sensor}, by intro p; cases p <;> decide⟩
instance : Fintype RadarPhen := ⟨{.low}, by intro p; cases p; decide⟩
instance : Fintype EnginePhen := ⟨{.cutoff}, by intro p; cases p; decide⟩
instance : Fintype SoftwarePhen := ⟨{.cmd, .indicated}, by intro p; cases p <;> decide⟩

/-- The phenomena that a domain controls. -/
abbrev PhenOf : Dom → Type
  | .body => BodyPhen
  | .legs => LegsPhen
  | .radar => RadarPhen
  | .engine => EnginePhen
  | .software => SoftwarePhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype BodyPhen)
  | .legs => inferInstanceAs (Fintype LegsPhen)
  | .radar => inferInstanceAs (Fintype RadarPhen)
  | .engine => inferInstanceAs (Fintype EnginePhen)
  | .software => inferInstanceAs (Fintype SoftwarePhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq BodyPhen)
  | .legs => inferInstanceAs (DecidableEq LegsPhen)
  | .radar => inferInstanceAs (DecidableEq RadarPhen)
  | .engine => inferInstanceAs (DecidableEq EnginePhen)
  | .software => inferInstanceAs (DecidableEq SoftwarePhen)

def phenName : (d : Dom) → PhenOf d → String
  | .body, .landed => "landed"
  | .legs, .deploying => "deploying"
  | .legs, .sensor => "sensor"
  | .radar, .low => "low"
  | .engine, .cutoff => "cutoff"
  | .software, .cmd => "cmd"
  | .software, .indicated => "indicated"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .body, .landed => ⟨"the lander rests on the surface of Mars, on its legs"⟩
  | .legs, .deploying => ⟨"the landing legs move from the stowed position to the deployed position"⟩
  | .legs, .sensor => ⟨"the touchdown sensor of one of the three legs (a Hall-effect switch) reads contact in this cycle and in the cycle before"⟩
  | .radar, .low => ⟨"the radar altimeter has sensed an altitude of 40 m, in this cycle or before (the radar is powered off then, and the software keeps the event)"⟩
  | .engine, .cutoff => ⟨"the descent engines are shut down"⟩
  | .software, .cmd => ⟨"the flight software commands the shutdown of the descent engines in this cycle"⟩
  | .software, .indicated => ⟨"the global variable indicated of latch.c is true at the end of this cycle"⟩

/-- The signature of each domain. Each phenomenon is a Boolean. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := fun _ => Bool
    designation := phenDesignation d }

/-- The context diagram. Each interface gives the domains that it connects
and the phenomena that they share.

    body ──cutoff── engine ──cmd── software ──sensor── legs
                                         └──low── radar
-/
abbrev ctx : Context where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.legs, .software}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .software}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.software, .engine}, phenomena := {⟨.software, .cmd⟩} },
    { domains := {.engine, .body}, phenomena := {⟨.engine, .cutoff⟩} }]

/-- The signature of the development: calculated from the domains. -/
abbrev Sig : Signature := ctx.signature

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

/-- The text of a statement, with the place in the report that is the reason
for the statement. "JPL D-18709" is the report of the JPL Special Review
Board, and the pages are its own page numbers. If the report is not the
source, the text says so. -/
def cited (text source : String) : String :=
  text ++ " [Source: " ++ source ++ "]"

/-- A statement that is a formula. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨text, .atom (.formal φ)⟩

/-! # Level 1: the higher step of the cut -/

/-! ## W: the lander, its legs and its radar -/

/-- At contact, the sensor reports contact. -/
def contactReads : Ltl Sig :=
  .always (.action (atom% fun s => s landed = true → s sensor = true))

/-- On the surface, the radar has sensed 40 m. -/
def landedIsLow : Ltl Sig :=
  .always (.action (atom% fun s => s landed = true → s low = true))

/-- The lander does not leave the surface. -/
def staysLanded : Ltl Sig :=
  .always (.action (action% fun s s' => s landed = true → s' landed = true))

/-- The radar does not sense 40 m a second time: the event stays. -/
def lowStays : Ltl Sig :=
  .always (.action (action% fun s s' => s low = true → s' low = true))

/-- **Naive.** The sensor reports contact only at contact. -/
def readsOnlyOnContact : Ltl Sig :=
  .always (.action (atom% fun s => s sensor = true → s landed = true))

/-- **Reviewed.** A report without contact happens only while the legs
deploy. -/
def spuriousAtDeploy : Ltl Sig :=
  .always (.action (atom% fun s => s sensor = true ∧ s landed = false → s deploying = true))

/-- **Reviewed.** The legs deploy above 40 m. -/
def deploysHigh : Ltl Sig :=
  .always (.action (atom% fun s => s deploying = true → s low = false))

/-! ## R: the requirements of the mission -/

/-- The engines are not shut down before the lander is on the surface. -/
def noEarlyCutoff : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true → s landed = true))

/-- When the lander is on the surface, the engines are shut down at some
instant. -/
def cutoffAfterLanding : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s landed = true))
    (.eventually (.action (atom% fun s => s cutoff = true))))

/-! ## S, latching design: what the flight software does

The design that flew. The software keeps each report of the sensor, and uses
it below 40 m. -/

/-- After a report of the sensor, the engines are shut down at each instant
below 40 m. -/
def cutsAfterReading : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s sensor = true))
    (.always (.action (atom% fun s => s low = true → s cutoff = true))))

/-- The engines are shut down only below 40 m. -/
def cutsOnlyLow : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true → s low = true))

/-- The engines are not shut down until the sensor reports contact. -/
def waitsForReading : Ltl Sig :=
  .weakUntil (.action (atom% fun s => s cutoff = false)) (.action (atom% fun s => s sensor = true))

/-! ## S, filtering design

The design after the review. The software uses the report of the current
cycle only, and only below 40 m. -/

/-- Below 40 m, a report of the sensor shuts the engines down. -/
def cutsOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s low = true ∧ s sensor = true → s cutoff = true))

/-- The engines are shut down only below 40 m and with a report of the
sensor in the same cycle. -/
def cutsOnlyOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true → s low = true ∧ s sensor = true))

/-! # Level 2: the lower problem, the software -/

/-! ## W: the engine valve -/

/-- The engines are shut down in the cycle in which the software commands it,
and only then. -/
def valve : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true ↔ s cmd = true))

/-! # Observations -/

/-- The test of the legs: at some instant the legs deploy, the sensor reports
contact, and the lander is not on the surface. -/
def deployTest : Ltl Sig :=
  .eventually (.action (atom% fun s =>
    s deploying = true ∧ s sensor = true ∧ s landed = false))

/-! # The statements -/

/-- The lander, its legs and its radar. A person who knows the hardware
reviews these statements. `reads_only_on_contact` is in the naive
development only. `spurious_at_deploy` and `deploys_high` are in the
reviewed development only. -/
inductive Landing where
  | contact_reads
  | landed_is_low
  | stays_landed
  | low_stays
  | reads_only_on_contact
  | spurious_at_deploy
  | deploys_high
  deriving DecidableEq, Repr

instance : KeyName Landing := .ofRepr

def Landing.stmt : Table Landing (Stmt Sig (Ltl Sig))
  | .contact_reads => Lander.stmt contactReads
      (cited "When the lander is on the surface, the touchdown sensor reports contact."
        "JPL D-18709, p. 114: 'Each leg is fitted with a Hall Effect magnetic sensor that generates a voltage when its leg contacts the surface of Mars.' The report also permits a sensor that 'fails to detect the touchdown'; this statement excludes it.")
  | .landed_is_low => Lander.stmt landedIsLow
      (cited "When the lander is on the surface, the radar has sensed 40 m."
        "JPL D-18709, p. 116: the enable flag 'is set to Enabled when the Radar senses 40 meters altitude'. The report does not say this statement directly: a lander on the surface has passed 40 m, and the statement assumes that the radar sensed it.")
  | .stays_landed => Lander.stmt staysLanded
      (cited "When the lander is on the surface, it is on the surface at the next instant."
        "Not from the report: an assumption of the example. The report does not discuss a lander that leaves the surface after contact.")
  | .low_stays => Lander.stmt lowStays
      (cited "When the radar has sensed 40 m, it has sensed 40 m at the next instant."
        "JPL D-18709, p. 116: the enable flag 'is initially set at Disabled when the sequence begins and then is set to Enabled when the Radar senses 40 meters altitude'. The logic that the report describes does not clear it.")
  | .reads_only_on_contact => Lander.stmt readsOnlyOnContact
      (cited "The touchdown sensor reports contact only when the lander is on the surface."
        "JPL D-18709, p. 119: 'the software designers and systems engineers were not aware of the transient behavior from the Hall Effect sensors'. This statement is what they believed. The report shows that it is false.")
  | .spurious_at_deploy => Lander.stmt spuriousAtDeploy
      (cited "If the touchdown sensor reports contact and the lander is not on the surface, the legs are deploying."
        "JPL D-18709, p. 114: 'The touchdown sensors characteristically generate a false momentary signal at leg deployment.' p. 117: 'When the transient dynamics have damped out ... the sensor will not provide an indication of True.' The report also names failed sensors; this statement excludes them.")
  | .deploys_high => Lander.stmt deploysHigh
      (cited "While the legs deploy, the radar has not sensed 40 m."
        "JPL D-18709, p. 114: the legs deploy 'at an altitude of about 1500 meters while the lander is still attached to the parachute'. p. 117: the deployments 'are complete at entry plus 4 minutes 13 seconds', and the lander is at the 40-meter gate at 'entry plus 5 minutes 16 seconds'.")

/-- The requirements of the mission. -/
inductive Mission where
  | no_early_cutoff
  | cutoff_after_landing
  deriving DecidableEq, Repr

instance : KeyName Mission := .ofRepr

def Mission.stmt : Table Mission (Stmt Sig (Ltl Sig))
  | .no_early_cutoff => Lander.stmt noEarlyCutoff
      (cited "The descent engines are not shut down before the lander is on the surface."
        "JPL D-18709, p. 114: 'The flight software is also required to protect against a premature touchdown signal or a failed sensor in any of the landing legs.' After a premature shutdown the lander 'would free fall to the surface ... and be destroyed'.")
  | .cutoff_after_landing => Lander.stmt cutoffAfterLanding
      (cited "When the lander is on the surface, the descent engines are shut down at that instant or later."
        "JPL D-18709, p. 114: 'It is important to get the engine thrust terminated within 50 milliseconds after touchdown to avoid overturning the lander.' This statement is weaker: it has no time limit.")

/-- The latching design, for the engines. -/
inductive Latch where
  | cuts_after_reading
  | cuts_only_low
  | waits_for_reading
  deriving DecidableEq, Repr

instance : KeyName Latch := .ofRepr

def Latch.stmt : Table Latch (Stmt Sig (Ltl Sig))
  | .cuts_after_reading => Lander.stmt cutsAfterReading
      (cited "After the touchdown sensor has reported contact, the engines are shut down at each instant at which the radar has sensed 40 m."
        "JPL D-18709, p. 117: 'the flight software does not reset the Indicator State to False: instead, the indicator remains as True', and 'If the Indicator State is True, the Indicator Health is Good, and the Touchdown Event is Enabled, the command to terminate thrust of the descent engines will be issued.' This statement does not have the health test.")
  | .cuts_only_low => Lander.stmt cutsOnlyLow
      (cited "The engines are shut down only when the radar has sensed 40 m."
        "JPL D-18709, p. 118, system requirement: 'the use of the touchdown sensor data shall not begin until 12 meters above the surface. (Note: The altitude was later changed from 12 meters to 40 meters above the surface.)' p. 116: the command needs 'Event Enabled'.")
  | .waits_for_reading => Lander.stmt waitsForReading
      (cited "The engines are not shut down before the touchdown sensor has reported contact."
        "JPL D-18709, p. 116: 'The logic asks if both the Last Touchdown Indicator and the Current Touchdown Indicator are in the True state. If they are, the Indicator State is set to True'. The command needs the Indicator State to be True.")

/-- The filtering design, for the engines. -/
inductive Filter where
  | cuts_on_reading
  | cuts_only_on_reading
  deriving DecidableEq, Repr

instance : KeyName Filter := .ofRepr

def Filter.stmt : Table Filter (Stmt Sig (Ltl Sig))
  | .cuts_on_reading => Lander.stmt cutsOnReading
      (cited "When the radar has sensed 40 m and the touchdown sensor reports contact, the engines are shut down."
        "JPL D-18709, p. 116: 'a line of code (Indicator State = False) that the Mars 2001 program added to correct the logic'. With that line, the Indicator State is calculated from the samples of the current cycle.")
  | .cuts_only_on_reading => Lander.stmt cutsOnlyOnReading
      (cited "The engines are shut down only when the radar has sensed 40 m and the touchdown sensor reports contact."
        "JPL D-18709, p. 117: 'The correction provided by the 2001 flight software would prevent descent engine shutdown until the real touchdown occurs.' p. 118: 'Touchdown determination shall be based on two sequential reads of a single sensor indicating touchdown.'")

/-- The engine valve. A person who knows the propulsion system reviews it. -/
inductive Engine where
  | valve
  deriving DecidableEq, Repr

instance : KeyName Engine := .ofRepr

def Engine.stmt : Table Engine (Stmt Sig (Ltl Sig))
  | .valve => Lander.stmt Lander.valve
      (cited "The engines are shut down in a cycle exactly when the software commands the shutdown in that cycle."
        "JPL D-18709, p. 114: 'The descent engines are shut down by a command initiated by the flight software'. The report does not give the delay of the valves: 'in that cycle' is an assumption of the example.")

/-- What was observed in tests. An observation is not domain knowledge: it is
a fact that a statement of `W` must permit. -/
inductive Observation where
  | deploy_test
  deriving DecidableEq, Repr

instance : KeyName Observation := .ofRepr

def Observation.stmt : Table Observation (Stmt Sig (Ltl Sig))
  | .deploy_test => Lander.stmt deployTest
      (cited "In a test of the legs, the touchdown sensor reported contact while the legs deployed, without contact."
        "JPL D-18709, p. 118: in two deployment tests of a 2001 lander, the transients were 12, 26.5 and 7.3 ms, and 16, 12 and 25 ms; each test 'would have resulted in a premature descent engine thrust termination'.")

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

instance : KeyName Tool := .ofRepr

def Tool.stmt : Table Tool (Stmt Sig (Ltl Sig))
  | .harness =>
    ⟨(cited "The platform calls step one time in each control cycle, and nothing else. In the call for instant n, the ghost predicate cycle(n, c) holds the value c of cmd at instant n, and sensor_at(n) and low_at(n) are the values of sensor and low at instant n."
      "Not from the report: it describes harness.h of this example. The report gives the rate: p. 118, 'The touchdown sensors shall be sampled at 100-Hz rate.'"),
     .atom (.informal ⟨"harness", ⟨"harness.h"⟩, {cmd, sensor, low}⟩)⟩
  | .drivers =>
    ⟨(cited "In a control cycle, read_sensor() returns the value of sensor, and below_40m() returns the value of low."
      "Not from the report: it describes the two driver functions of harness.h. The report says that the software reads the sensors from the input/output card (p. 116)."),
     .atom (.informal ⟨"drivers", ⟨"read_sensor and below_40m in harness.h"⟩, {sensor, low}⟩)⟩
  | .latch_init =>
    ⟨(cited "At the first call of step, the global variable indicated of latch.c is false, and only step writes it."
      "Not from the report: it describes latch.c of this example. It agrees with the report, p. 116: at the start of the sequence 'Indicator State is set to False'."),
     .atom (.informal ⟨"latch_init", ⟨"the global indicated in latch.c"⟩, {indicated}⟩)⟩
  | .c_semantics =>
    ⟨(cited "The platform runs C as VeriFast models it."
      "Not from the report: it is the trust in VeriFast."),
     .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩, {cmd}⟩)⟩

/-! # Level 2: the software, its specification

`S` of the level is the contract of `step`: its postcondition, as formulas.
Each formula is a transcription of a line of `Examples/Lander/vf/spec.gh`. The certificate names these
statements as what VeriFast proved.

In `spec.gh`, the command of `step` in `latch.c` at instant `n` is
`latch_cmd(n) = low_at(n) && seen_upto(n)`: the radar has sensed 40 m, and the
sensor has reported contact at instant `n` or before. The three statements of
the latch say this about the command, and about nothing else. The global
variable `indicated` of `latch.c` is inside the software: a specification
cannot read it (`Lander.latch_state_is_not_a_spec`). `Latching.eq` and `latching_of_eq` show that the three statements
and the line of `spec.gh` say the same.

The statements have the form of the latching design of `system`, with the
command in the place of the shutdown of the engines. -/

/-- `latch_cmd(n)` if `low_at(n)` and `sensor_at(k)` for some `k ≤ n`. -/
def latchAfterReading : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s sensor = true))
    (.always (.action (atom% fun s => s low = true → s cmd = true))))

/-- `latch_cmd(n)` only if `low_at(n)`. -/
def latchOnlyLow : Ltl Sig :=
  .always (.action (atom% fun s => s cmd = true → s low = true))

/-- `latch_cmd(n)` only if `seen_upto(n)`. -/
def latchWaitsForReading : Ltl Sig :=
  .weakUntil (.action (atom% fun s => s cmd = false)) (.action (atom% fun s => s sensor = true))

/-- What `latch.c` does with its latch: `seen_upto(succ(m)) =
sensor_at(succ(m)) || seen_upto(m)`. It is not a statement of the contract:
it reads `indicated`, and `indicated` is inside the machine. -/
def latchState : Ltl Sig :=
  .always (.action (action% fun s s' =>
    s' indicated = true ↔ (s' sensor = true ∨ s indicated = true)))

/-- `filter_cmd(n) = low_at(n) && sensor_at(n)`. -/
def filterCommand : Ltl Sig :=
  .always (.action (atom% fun s => s cmd = true ↔ (s low = true ∧ s sensor = true)))

/-- The contracts of `step`. A person compares each one with `spec.gh` and
with the annotation of `step` in the C file. -/
inductive Contract where
  | latch_after_reading
  | latch_only_low
  | latch_waits_for_reading
  | filter_cmd
  deriving DecidableEq, Repr

instance : KeyName Contract := .ofRepr

def Contract.stmt : Table Contract (Stmt Sig (Ltl Sig))
  | .latch_after_reading => Lander.stmt latchAfterReading
      "After the touchdown sensor has reported contact, the software commands the shutdown in each cycle in which the radar has sensed 40 m. (latch.c: cycle(n, latch_cmd(n)), with seen_upto(n))"
  | .latch_only_low => Lander.stmt latchOnlyLow
      "The software commands the shutdown only in a cycle in which the radar has sensed 40 m. (latch.c: cycle(n, latch_cmd(n)), with low_at(n))"
  | .latch_waits_for_reading => Lander.stmt latchWaitsForReading
      "The software does not command the shutdown before the touchdown sensor has reported contact. (latch.c: cycle(n, latch_cmd(n)), with seen_upto(n))"
  | .filter_cmd => Lander.stmt filterCommand
      "In each cycle, the software commands the shutdown exactly when the radar has sensed 40 m and the touchdown sensor reports contact. (filter.c: cycle(n, filter_cmd(n)))"

/-! # The informal statements

Each statement about the lander, the valve and the mission as an informal
statement: a sentence with no formula. Its scope says which phenomena the
sentence is about, before a formula exists.

The formula of the same name in `Landing`, `Engine` or `Mission` is a reading
of the sentence. That a formula says what its sentence says is not a
theorem: a person accepts it. -/

/-- An informal statement with the text of the statement `of`. -/
def sentence (name : String) (scope : PhenSet Sig) (of : Stmt Sig (Ltl Sig)) : Stmt Sig (Ltl Sig) :=
  ⟨of.text, .atom (.informal ⟨name, ⟨"a sentence of the model"⟩, scope⟩)⟩

/-- The informal statements. -/
inductive Informal where
  | contact_reads
  | landed_is_low
  | stays_landed
  | low_stays
  | reads_only_on_contact
  | spurious_at_deploy
  | deploys_high
  | valve
  | no_early_cutoff
  | cutoff_after_landing
  deriving DecidableEq, Repr

/-- The name of an informal statement is `informal_` and the name of its
reading. -/
instance : KeyName Informal where
  name := fun k => "informal_" ++ (KeyName.ofRepr (K := Informal)).name k

def Informal.stmt : Table Informal (Stmt Sig (Ltl Sig))
  | .contact_reads => sentence "informal_contact_reads" {landed, sensor} (Landing.stmt .contact_reads)
  | .landed_is_low => sentence "informal_landed_is_low" {landed, low} (Landing.stmt .landed_is_low)
  | .stays_landed => sentence "informal_stays_landed" {landed} (Landing.stmt .stays_landed)
  | .low_stays => sentence "informal_low_stays" {low} (Landing.stmt .low_stays)
  | .reads_only_on_contact =>
    sentence "informal_reads_only_on_contact" {landed, sensor} (Landing.stmt .reads_only_on_contact)
  | .spurious_at_deploy =>
    sentence "informal_spurious_at_deploy" {landed, sensor, deploying} (Landing.stmt .spurious_at_deploy)
  | .deploys_high => sentence "informal_deploys_high" {deploying, low} (Landing.stmt .deploys_high)
  | .valve => sentence "informal_valve" {cutoff, cmd} (Engine.stmt .valve)
  | .no_early_cutoff => sentence "informal_no_early_cutoff" {cutoff, landed} (Mission.stmt .no_early_cutoff)
  | .cutoff_after_landing =>
    sentence "informal_cutoff_after_landing" {cutoff, landed} (Mission.stmt .cutoff_after_landing)

/-! # The table of the development -/

abbrev K : Type :=
  Landing ⊕ Mission ⊕ Latch ⊕ Filter ⊕ Engine ⊕ Observation ⊕ Tool ⊕ Contract ⊕ Informal

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  Landing.stmt ⊕ₜ Mission.stmt ⊕ₜ Latch.stmt ⊕ₜ Filter.stmt ⊕ₜ Engine.stmt ⊕ₜ
    Observation.stmt ⊕ₜ Tool.stmt ⊕ₜ Contract.stmt ⊕ₜ Informal.stmt

/-! # The machine -/

/-- The machine is the flight software: the function `step`. It sees the
sensor and the radar, and it controls the command. It cannot see that the
lander is on the surface, that the legs deploy, or that the engines are shut
down: the engines are in the environment. The latch `indicated` is inside the
machine: the environment does not see it. -/
abbrev softwareMachine : Finset Dom := {.software}

/-- The classes that the context gives. -/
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
theorem softwareClass_eq : ctx.classOf softwareMachine = softwareClass := by
  decide

/-! # Evidence -/

abbrev Cert : Type := VerifierCertificate K

abbrev Trust : Type := ToolResult stmts Cert

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J : Justification (Claim stmts) :=
  fun c => ByProof (Interpretation Sig (Trace Sig)) c

/-- The evidence for a claim of a development that starts from the informal statements:
a proof in Lean, or a text. A reading of a sentence has a text only. -/
abbrev JInformal : Justification (Claim stmts) :=
  fun c => ByProof (Interpretation Sig (Trace Sig)) c ⊕ ByText c

/-- The requirements of the mission as sentences, each with its reading. -/
abbrev missionReadings : List (K × K) :=
  [(↑Informal.no_early_cutoff, ↑Mission.no_early_cutoff),
   (↑Informal.cutoff_after_landing, ↑Mission.cutoff_after_landing)]

/-! # The naive development -/

namespace Naive

/-- The problem: the lander and the valve (`W`), and the requirements of the
mission (`R`). The machine is the flight software. -/
def endToEnd : Problem ctx stmts where
  name := "naive"
  machine := softwareMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.reads_only_on_contact, ↑Engine.valve}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The domain knowledge about the lander, before the review: `W` without
the valve. The higher step of the cut uses these statements only. -/
abbrev lander : Finset K :=
  {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.reads_only_on_contact}

/-- The higher step of the cut of `endToEnd`: the lander (`W`), and the
requirements of the mission (`R`). The step does not use the valve. -/
abbrev system : Problem ctx stmts := endToEnd.above lander (by decide)

/-- The statements at which `endToEnd` is cut: the latching design, for the
engines. With the lander, they give the requirements of the mission. They are
the requirements of `software`, and they are not a specification: the
software does not see the engines. -/
def system.solution : Solution K where
  name := "naive_system"
  S := {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading}

/-- The lower problem of the cut: the valve (`W`), and the design for the
engines (`R`). Its specification is the contract of `step`. -/
def software : Problem ctx stmts where
  name := "naive_software"
  machine := softwareMachine
  W := {↑Engine.valve}
  R := {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading}

/-- The specification of `software`. -/
def software.solution : Solution K where
  name := "naive_software"
  S := {↑Contract.latch_after_reading, ↑Contract.latch_only_low,
    ↑Contract.latch_waits_for_reading}

/-- The domain knowledge as sentences, each with its reading. -/
abbrev readings : List (K × K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.reads_only_on_contact, ↑Landing.reads_only_on_contact),
   (↑Informal.valve, ↑Engine.valve)]

/-- The problem in informal statements, at the boundary of the software: each
statement of `W` and of `R` is informal. No statement has a formula. -/
def informal : Problem ctx stmts where
  name := "naive_informal"
  machine := softwareMachine
  W := {↑Informal.contact_reads, ↑Informal.landed_is_low, ↑Informal.stays_landed, ↑Informal.low_stays,
    ↑Informal.reads_only_on_contact, ↑Informal.valve}
  R := {↑Informal.no_early_cutoff, ↑Informal.cutoff_after_landing}

/-- The certificate of VeriFast for `latch.c`, with the contract as the
reading of `step`. What the tool proved is the postcondition, not a
consequence of it. -/
def vf : Cert where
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

/-- The problem: the lander and the valve (`W`), and the requirements of the
mission (`R`). The machine is the flight software. After the review,
`reads_only_on_contact` is out, and two statements that agree with the test
of the legs are in. -/
def endToEnd : Problem ctx stmts where
  name := "reviewed"
  machine := softwareMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high, ↑Engine.valve}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The domain knowledge about the lander, after the review: `W` without the
valve. The higher step of the cut uses these statements only. -/
abbrev lander : Finset K :=
  {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high}

/-- The higher step of the cut of `endToEnd`: the lander (`W`), and the
requirements of the mission (`R`). The step does not use the valve. -/
abbrev system : Problem ctx stmts := endToEnd.above lander (by decide)

/-- The statements at which `endToEnd` is cut: the filtering design, for the
engines. With the lander, they give the requirements of the mission. They are
the requirements of `software`. -/
def system.solution : Solution K where
  name := "reviewed_system"
  S := {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading}

/-- The lower problem of the cut: the valve (`W`), and the design for the
engines (`R`). Its specification is the contract of `step`. -/
def software : Problem ctx stmts where
  name := "reviewed_software"
  machine := softwareMachine
  W := {↑Engine.valve}
  R := {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading}

/-- The specification of `software`. -/
def software.solution : Solution K where
  name := "reviewed_software"
  S := {↑Contract.filter_cmd}

/-- The domain knowledge as sentences, each with its reading. -/
abbrev readings : List (K × K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.spurious_at_deploy, ↑Landing.spurious_at_deploy),
   (↑Informal.deploys_high, ↑Landing.deploys_high),
   (↑Informal.valve, ↑Engine.valve)]

/-- The problem in informal statements, at the boundary of the software: each
statement of `W` and of `R` is informal. No statement has a formula. -/
def informal : Problem ctx stmts where
  name := "reviewed_informal"
  machine := softwareMachine
  W := {↑Informal.contact_reads, ↑Informal.landed_is_low, ↑Informal.stays_landed, ↑Informal.low_stays,
    ↑Informal.spurious_at_deploy, ↑Informal.deploys_high, ↑Informal.valve}
  R := {↑Informal.no_early_cutoff, ↑Informal.cutoff_after_landing}

/-- The certificate of VeriFast for `filter.c`, with the contract as the
reading of `step`. -/
def vf : Cert where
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

/-! # The other two candidates

Two `W` and two designs give four higher steps. The two developments use two
of them. These are the other two.

| | latching design | filtering design |
| --- | --- | --- |
| naive `W` | `Naive.system`: adequate | `Candidate.filterNaive`: adequate |
| reviewed `W` | `Candidate.latchReviewed`: **not adequate** | `Reviewed.system`: adequate |
-/

namespace Candidate

/-- The reviewed domain knowledge with the design that flew. -/
def latchReviewed : Problem ctx stmts where
  name := "latch_reviewed"
  machine := softwareMachine
  W := Reviewed.lander
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `latchReviewed`. -/
def latchReviewed.solution : Solution K where
  name := "latch_reviewed"
  S := {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading}

/-- The naive domain knowledge with the design after the review. -/
def filterNaive : Problem ctx stmts where
  name := "filter_naive"
  machine := softwareMachine
  W := Naive.lander
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `filterNaive`. -/
def filterNaive.solution : Solution K where
  name := "filter_naive"
  S := {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading}

end Candidate

end Lander
