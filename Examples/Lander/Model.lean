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

## Levels

Each development has three levels:

- `system`: the lander, its legs and its radar (`W`), what the flight
  computer does with the engines (`S`), and the requirements of the mission
  (`R`).
- `software`: the engine valve (`W`), the commands of the flight software
  (`S`), and the `S` of `system` (`R`).
- `code`: what VeriFast assumed (`W`), the C file (`S`), and the `S` of
  `software` (`R`).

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

inductive Phen where
  | landed
  | deploying
  | low
  | sensor
  | cutoff
  | cmd
  | indicated
  deriving DecidableEq, Repr

instance : Fintype Phen :=
  ⟨{.landed, .deploying, .low, .sensor, .cutoff, .cmd, .indicated},
    by intro p; cases p <;> decide⟩

abbrev Val : Phen → Type := fun _ => Bool

abbrev Sig : Signature where
  Phenomenon := Phen
  phenomenonName
    | .landed => "landed"
    | .deploying => "deploying"
    | .low => "low"
    | .sensor => "sensor"
    | .cutoff => "cutoff"
    | .cmd => "cmd"
    | .indicated => "indicated"
  denotation := Val
  designation
    | .landed => ⟨"the lander rests on the surface of Mars, on its legs"⟩
    | .deploying => ⟨"the landing legs move from the stowed position to the deployed position"⟩
    | .low => ⟨"the radar altimeter has sensed an altitude of 40 m, in this cycle or before (the radar is powered off then, and the software keeps the event)"⟩
    | .sensor => ⟨"the touchdown sensor of one of the three legs (a Hall-effect switch) reads contact in this cycle and in the cycle before"⟩
    | .cutoff => ⟨"the descent engines are shut down"⟩
    | .cmd => ⟨"the flight software commands the shutdown of the descent engines in this cycle"⟩
    | .indicated => ⟨"the global variable indicated of latch.c is true at the end of this cycle"⟩

/-- The text of a statement, with the place in the report that is the reason
for the statement. "JPL D-18709" is the report of the JPL Special Review
Board, and the pages are its own page numbers. If the report is not the
source, the text says so. -/
def cited (text source : String) : String :=
  text ++ " [Source: " ++ source ++ "]"

/-- A statement that is a formula. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨text, .atom (.formal φ)⟩

/-! # Level 1: the system -/

/-! ## W: the lander, its legs and its radar -/

/-- At contact, the sensor reports contact. -/
def contactReads : Ltl Sig :=
  .always (.action (atom% fun s => s .landed = true → s .sensor = true))

/-- On the surface, the radar has sensed 40 m. -/
def landedIsLow : Ltl Sig :=
  .always (.action (atom% fun s => s .landed = true → s .low = true))

/-- The lander does not leave the surface. -/
def staysLanded : Ltl Sig :=
  .always (.action (action% fun s s' => s .landed = true → s' .landed = true))

/-- The radar does not sense 40 m a second time: the event stays. -/
def lowStays : Ltl Sig :=
  .always (.action (action% fun s s' => s .low = true → s' .low = true))

/-- **Naive.** The sensor reports contact only at contact. -/
def readsOnlyOnContact : Ltl Sig :=
  .always (.action (atom% fun s => s .sensor = true → s .landed = true))

/-- **Reviewed.** A report without contact happens only while the legs
deploy. -/
def spuriousAtDeploy : Ltl Sig :=
  .always (.action (atom% fun s => s .sensor = true ∧ s .landed = false → s .deploying = true))

/-- **Reviewed.** The legs deploy above 40 m. -/
def deploysHigh : Ltl Sig :=
  .always (.action (atom% fun s => s .deploying = true → s .low = false))

/-! ## R: the requirements of the mission -/

/-- The engines are not shut down before the lander is on the surface. -/
def noEarlyCutoff : Ltl Sig :=
  .always (.action (atom% fun s => s .cutoff = true → s .landed = true))

/-- When the lander is on the surface, the engines are shut down at some
instant. -/
def cutoffAfterLanding : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s .landed = true))
    (.eventually (.action (atom% fun s => s .cutoff = true))))

/-! ## S, latching design: what the flight computer does

The design that flew. The software keeps each report of the sensor, and uses
it below 40 m. -/

/-- After a report of the sensor, the engines are shut down at each instant
below 40 m. -/
def cutsAfterReading : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s .sensor = true))
    (.always (.action (atom% fun s => s .low = true → s .cutoff = true))))

/-- The engines are shut down only below 40 m. -/
def cutsOnlyLow : Ltl Sig :=
  .always (.action (atom% fun s => s .cutoff = true → s .low = true))

/-- The engines are not shut down until the sensor reports contact. -/
def waitsForReading : Ltl Sig :=
  .weakUntil (.action (atom% fun s => s .cutoff = false)) (.action (atom% fun s => s .sensor = true))

/-! ## S, filtering design

The design after the review. The software uses the report of the current
cycle only, and only below 40 m. -/

/-- Below 40 m, a report of the sensor shuts the engines down. -/
def cutsOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s .low = true ∧ s .sensor = true → s .cutoff = true))

/-- The engines are shut down only below 40 m and with a report of the
sensor in the same cycle. -/
def cutsOnlyOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s .cutoff = true → s .low = true ∧ s .sensor = true))

/-! # Level 2: the software -/

/-! ## W: the engine valve -/

/-- The engines are shut down in the cycle in which the software commands it,
and only then. -/
def valve : Ltl Sig :=
  .always (.action (atom% fun s => s .cutoff = true ↔ s .cmd = true))

/-! ## S, latching design: the commands of the software -/

def cmdAfterReading : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s .sensor = true))
    (.always (.action (atom% fun s => s .low = true → s .cmd = true))))

def cmdOnlyLow : Ltl Sig :=
  .always (.action (atom% fun s => s .cmd = true → s .low = true))

def cmdWaitsForReading : Ltl Sig :=
  .weakUntil (.action (atom% fun s => s .cmd = false)) (.action (atom% fun s => s .sensor = true))

/-! ## S, filtering design: the commands of the software -/

def cmdOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s .low = true ∧ s .sensor = true → s .cmd = true))

def cmdOnlyOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s .cmd = true → s .low = true ∧ s .sensor = true))

/-! # Observations -/

/-- The test of the legs: at some instant the legs deploy, the sensor reports
contact, and the lander is not on the surface. -/
def deployTest : Ltl Sig :=
  .eventually (.action (atom% fun s =>
    s .deploying = true ∧ s .sensor = true ∧ s .landed = false))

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

/-- The latching design, for the flight computer. -/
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

/-- The filtering design, for the flight computer. -/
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

/-- The latching design, for the software. -/
inductive LatchCmd where
  | cmd_after_reading
  | cmd_only_low
  | cmd_waits_for_reading
  deriving DecidableEq, Repr

instance : KeyName LatchCmd := .ofRepr

def LatchCmd.stmt : Table LatchCmd (Stmt Sig (Ltl Sig))
  | .cmd_after_reading => Lander.stmt cmdAfterReading
      (cited "After the touchdown sensor has reported contact, the software commands the shutdown in each cycle in which the radar has sensed 40 m."
        "The command of the software for cuts_after_reading. JPL D-18709, p. 117: 'the flight software does not reset the Indicator State to False: instead, the indicator remains as True'.")
  | .cmd_only_low => Lander.stmt cmdOnlyLow
      (cited "The software commands the shutdown only in a cycle in which the radar has sensed 40 m."
        "The command of the software for cuts_only_low. JPL D-18709, p. 116: the command needs the enable flag, which 'is set to Enabled when the Radar senses 40 meters altitude'.")
  | .cmd_waits_for_reading => Lander.stmt cmdWaitsForReading
      (cited "The software does not command the shutdown before the touchdown sensor has reported contact."
        "The command of the software for waits_for_reading. JPL D-18709, p. 116: 'If the responses to those questions are yes, Descent Engine Thrust Termination is commanded.'")

/-- The filtering design, for the software. -/
inductive FilterCmd where
  | cmd_on_reading
  | cmd_only_on_reading
  deriving DecidableEq, Repr

instance : KeyName FilterCmd := .ofRepr

def FilterCmd.stmt : Table FilterCmd (Stmt Sig (Ltl Sig))
  | .cmd_on_reading => Lander.stmt cmdOnReading
      (cited "In a cycle in which the radar has sensed 40 m and the touchdown sensor reports contact, the software commands the shutdown."
        "The command of the software for cuts_on_reading. JPL D-18709, p. 116: 'a line of code (Indicator State = False) that the Mars 2001 program added to correct the logic'.")
  | .cmd_only_on_reading => Lander.stmt cmdOnlyOnReading
      (cited "The software commands the shutdown only in a cycle in which the radar has sensed 40 m and the touchdown sensor reports contact."
        "The command of the software for cuts_only_on_reading. JPL D-18709, p. 117: 'The correction provided by the 2001 flight software would prevent descent engine shutdown until the real touchdown occurs.'")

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

/-- What connects the model to the tool. The statements are informal. -/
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
     .atom (.informal ⟨"harness", ⟨"harness.h"⟩, {.cmd, .sensor, .low}⟩)⟩
  | .drivers =>
    ⟨(cited "In a control cycle, read_sensor() returns the value of sensor, and below_40m() returns the value of low."
      "Not from the report: it describes the two driver functions of harness.h. The report says that the software reads the sensors from the input/output card (p. 116)."),
     .atom (.informal ⟨"drivers", ⟨"read_sensor and below_40m in harness.h"⟩, {.sensor, .low}⟩)⟩
  | .latch_init =>
    ⟨(cited "At the first call of step, the global variable indicated of latch.c is false, and only step writes it."
      "Not from the report: it describes latch.c of this example. It agrees with the report, p. 116: at the start of the sequence 'Indicator State is set to False'."),
     .atom (.informal ⟨"latch_init", ⟨"the global indicated in latch.c"⟩, {.cmd}⟩)⟩
  | .c_semantics =>
    ⟨(cited "The flight computer runs C as VeriFast models it."
      "Not from the report: it is the trust in VeriFast."),
     .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩, {.cmd}⟩)⟩

/-- The code. The specification of the last level is the file itself. -/
inductive Code where
  | latch_c
  | filter_c
  deriving DecidableEq, Repr

instance : KeyName Code := .ofRepr

def Code.stmt : Table Code (Stmt Sig (Ltl Sig))
  | .latch_c =>
    ⟨(cited "The software runs the function step of latch.c."
      "Not from the report: latch.c is written for this example, after the logic of Figure 7-8 (p. 115-117) without the health test. It is not the flight code."),
     .atom (.informal ⟨"latch_c", ⟨"latch.c"⟩, {.cmd, .sensor, .low}⟩)⟩
  | .filter_c =>
    ⟨(cited "The software runs the function step of filter.c."
      "Not from the report: filter.c is written for this example, after the Mars 2001 correction (p. 116). It is not the flight code."),
     .atom (.informal ⟨"filter_c", ⟨"filter.c"⟩, {.cmd, .sensor, .low}⟩)⟩

/-! # Level 3: the contract

The postcondition of `step`, as formulas. Each formula is a transcription of
a line of `Examples/Lander/vf/spec.gh`. The certificate names these
statements as what VeriFast proved.

In `spec.gh`, the postcondition of `step` in `latch.c` is
`cycle(n, latch_cmd(n)) &*& indicated |-> seen_upto(n)`. -/

/-- `seen_upto(zero) = sensor_at(zero)`. -/
def latchFirst : Ltl Sig :=
  .action (atom% fun s => s .indicated = true ↔ s .sensor = true)

/-- `seen_upto(succ(m)) = sensor_at(succ(m)) || seen_upto(m)`. -/
def latchStep : Ltl Sig :=
  .always (.action (action% fun s s' =>
    s' .indicated = true ↔ (s' .sensor = true ∨ s .indicated = true)))

/-- `latch_cmd(n) = low_at(n) && seen_upto(n)`. -/
def latchCommand : Ltl Sig :=
  .always (.action (atom% fun s => s .cmd = true ↔ (s .low = true ∧ s .indicated = true)))

/-- `filter_cmd(n) = low_at(n) && sensor_at(n)`. -/
def filterCommand : Ltl Sig :=
  .always (.action (atom% fun s => s .cmd = true ↔ (s .low = true ∧ s .sensor = true)))

/-- The contracts of `step`. A person compares each one with `spec.gh` and
with the annotation of `step` in the C file. -/
inductive Contract where
  | latch_first
  | latch_step
  | latch_cmd
  | filter_cmd
  deriving DecidableEq, Repr

instance : KeyName Contract := .ofRepr

def Contract.stmt : Table Contract (Stmt Sig (Ltl Sig))
  | .latch_first => Lander.stmt latchFirst
      "At the end of the first cycle, indicated is true exactly when the touchdown sensor reports contact in that cycle. (latch.c: indicated |-> seen_upto(n), case zero)"
  | .latch_step => Lander.stmt latchStep
      "At the end of each later cycle, indicated is true exactly when the touchdown sensor reports contact in that cycle or indicated was true at the end of the cycle before. (latch.c: indicated |-> seen_upto(n), case succ)"
  | .latch_cmd => Lander.stmt latchCommand
      "In each cycle, the software commands the shutdown exactly when the radar reports below 40 m and indicated is true at the end of the cycle. (latch.c: cycle(n, latch_cmd(n)))"
  | .filter_cmd => Lander.stmt filterCommand
      "In each cycle, the software commands the shutdown exactly when the radar reports below 40 m and the touchdown sensor reports contact. (filter.c: cycle(n, filter_cmd(n)))"

/-! # The table of the development -/

abbrev K : Type :=
  Landing ⊕ Mission ⊕ Latch ⊕ Filter ⊕ Engine ⊕ LatchCmd ⊕ FilterCmd ⊕ Observation ⊕ Tool ⊕ Code ⊕
    Contract

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  Landing.stmt ⊕ₜ Mission.stmt ⊕ₜ Latch.stmt ⊕ₜ Filter.stmt ⊕ₜ Engine.stmt ⊕ₜ LatchCmd.stmt ⊕ₜ
    FilterCmd.stmt ⊕ₜ Observation.stmt ⊕ₜ Tool.stmt ⊕ₜ Code.stmt ⊕ₜ
    Contract.stmt

/-! # Classes -/

/-- At the level of the system, the machine is the flight computer with its
software. It cannot see that the lander is on the surface, or that the legs
deploy. It sees the sensor and the radar. It controls the engines. The
command of the software is inside it. -/
def systemClass : Phen → Class
  | .landed => .eh
  | .deploying => .eh
  | .low => .ev
  | .sensor => .ev
  | .cutoff => .sv
  | .cmd => .sh
  | .indicated => .sh

/-- At the level of the software, the machine is the software. The engine
valve is in the environment: it controls the engines, and the software does
not see them. The command is between the software and the valve. -/
def softwareClass : Phen → Class
  | .landed => .eh
  | .deploying => .eh
  | .low => .ev
  | .sensor => .ev
  | .cutoff => .eh
  | .cmd => .sv
  | .indicated => .sh

/-- At the level of the contract, the machine is the function `step`. The
classes are those of the software, but for the latch: it is a global
variable, so the platform can read it. -/
def contractClass : Phen → Class
  | .landed => .eh
  | .deploying => .eh
  | .low => .ev
  | .sensor => .ev
  | .cutoff => .eh
  | .cmd => .sv
  | .indicated => .sv

/-! # Evidence -/

abbrev Cert : Type := VerifierCertificate K

abbrev Trust : Type := ToolResult stmts Cert

abbrev J : Justification (Problem stmts) :=
  fun P => ByProof (Structure Sig (Trace Sig)) P ⊕ ByCertificate Cert P

abbrev JR : Justification (RealizabilityClaim stmts) :=
  fun c => ByProof (Interpretation Sig (Trace Sig)) c ⊕ ByText c

/-! # The naive development -/

namespace Naive

/-- The domain knowledge before the review. -/
abbrev W : Finset K :=
  {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.reads_only_on_contact}

def system : Problem stmts where
  name := "naive_system"
  W := W
  S := {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}
  phenomenonClass := systemClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

def software : Problem stmts where
  name := "naive_software"
  W := {↑Engine.valve}
  S := {↑LatchCmd.cmd_after_reading, ↑LatchCmd.cmd_only_low, ↑LatchCmd.cmd_waits_for_reading}
  R := {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading}
  phenomenonClass := softwareClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

def code : Problem stmts where
  name := "naive_code"
  W := {↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics}
  S := {↑Code.latch_c}
  R := {↑LatchCmd.cmd_after_reading, ↑LatchCmd.cmd_only_low, ↑LatchCmd.cmd_waits_for_reading}
  phenomenonClass := softwareClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

/-- The certificate of VeriFast for `latch.c`. A person writes the readings.

- `step` is the entry point. The tool assumed its precondition: the latch
  holds the reports of the earlier cycles. It proved its postcondition: the
  command of this cycle, and the latch for the next cycle.
- `read_sensor`, `below_40m` and `engine_cutoff` have no body. The tool
  assumed their postconditions. -/
def vf : Cert where
  entry_proved := [
    ⟨"step", [Tool.latch_init],
      [LatchCmd.cmd_after_reading, LatchCmd.cmd_only_low, LatchCmd.cmd_waits_for_reading]⟩]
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

/-- The domain knowledge after the review: `reads_only_on_contact` is out,
and two statements that agree with the test of the legs are in. -/
abbrev W : Finset K :=
  {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high}

def system : Problem stmts where
  name := "reviewed_system"
  W := W
  S := {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}
  phenomenonClass := systemClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

def software : Problem stmts where
  name := "reviewed_software"
  W := {↑Engine.valve}
  S := {↑FilterCmd.cmd_on_reading, ↑FilterCmd.cmd_only_on_reading}
  R := {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading}
  phenomenonClass := softwareClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

def code : Problem stmts where
  name := "reviewed_code"
  W := {↑Tool.harness, ↑Tool.drivers, ↑Tool.c_semantics}
  S := {↑Code.filter_c}
  R := {↑FilterCmd.cmd_on_reading, ↑FilterCmd.cmd_only_on_reading}
  phenomenonClass := softwareClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

/-- The certificate of VeriFast for `filter.c`. -/
def vf : Cert where
  entry_proved := [
    ⟨"step", [], [FilterCmd.cmd_on_reading, FilterCmd.cmd_only_on_reading]⟩]
  extern_assumed := [
    ⟨"read_sensor", [], [Tool.drivers]⟩,
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on filter.c, with harness.h and spec.gh"

end Reviewed

/-! # The other two candidates

Two `W` and two designs give four problems at the level of the system. The
two developments use two of them. These are the other two.

| | latching design | filtering design |
| --- | --- | --- |
| naive `W` | `Naive.system`: adequate | `Candidate.filterNaive`: adequate |
| reviewed `W` | `Candidate.latchReviewed`: **not adequate** | `Reviewed.system`: adequate |
-/

namespace Candidate

/-- The reviewed domain knowledge with the design that flew. -/
def latchReviewed : Problem stmts where
  name := "latch_reviewed"
  W := Reviewed.W
  S := {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}
  phenomenonClass := systemClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

/-- The naive domain knowledge with the design after the review. -/
def filterNaive : Problem stmts where
  name := "filter_naive"
  W := Naive.W
  S := {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}
  phenomenonClass := systemClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

end Candidate

/-! # The contract level

The specification is the contract of `step`. The requirement is the
specification of `software`. `W` is empty: the contract is about the sensor
and the radar as the software sees them, and the level needs no domain
knowledge. -/

namespace Naive

def contract : Problem stmts where
  name := "naive_contract"
  W := ∅
  S := {↑Contract.latch_first, ↑Contract.latch_step, ↑Contract.latch_cmd}
  R := {↑LatchCmd.cmd_after_reading, ↑LatchCmd.cmd_only_low, ↑LatchCmd.cmd_waits_for_reading}
  phenomenonClass := contractClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

/-- The certificate of VeriFast for `latch.c`, with the contract as the
reading of `step`. What the tool proved is the postcondition, not a
consequence of it. -/
def vfContract : Cert where
  entry_proved := [
    ⟨"step", [Tool.latch_init],
      [Contract.latch_first, Contract.latch_step, Contract.latch_cmd]⟩]
  extern_assumed := [
    ⟨"read_sensor", [], [Tool.drivers]⟩,
    ⟨"below_40m", [], [Tool.drivers]⟩,
    ⟨"engine_cutoff", [], []⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on latch.c, with harness.h and spec.gh"

end Naive

namespace Reviewed

def contract : Problem stmts where
  name := "reviewed_contract"
  W := ∅
  S := {↑Contract.filter_cmd}
  R := {↑FilterCmd.cmd_on_reading, ↑FilterCmd.cmd_only_on_reading}
  phenomenonClass := contractClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

/-- The certificate of VeriFast for `filter.c`, with the contract as the
reading of `step`. -/
def vfContract : Cert where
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
