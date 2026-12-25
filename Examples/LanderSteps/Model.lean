import Mathlib.Data.Fintype.Sum
import DarkCorners.Problems
import DarkCorners.Trace
import DarkCorners.Report

/-!
# lander with steps: the system level

The touchdown monitor of a Mars lander, after the loss of Mars Polar Lander
in December 1999.

During the powered descent, the descent engines fire. They must stop when
the lander is on the surface. The flight software cannot see that the lander
is on the surface. It sees a touchdown sensor on a leg, and a radar
altimeter.

The most probable cause of the loss, as the JPL Special Review Board reported
it (JPL D-18709, 22 March 2000, section 7.7.2): when the legs deploy, at
about 1500 m, the touchdown sensors can give a short false signal. Tests of
the legs showed it. The system requirements said that the software must not
use the sensors above 40 m, but not why, and the software requirements left
that sentence out. No flight data confirms the cause: the board says that
other failure modes cannot be ruled out. The software kept ("latched") a
touchdown indication that it read at deployment. At 40 m it began to use the
indication, and it shut the engines down. The lander fell about 40 m.

## Two developments

The example has two developments of the same requirements. They differ in
the domain knowledge `W` about the touchdown sensor.

- **naive** (`Naive.endToEnd`): "the sensor reports contact only when the
  lander is on the surface" (`Landing.reads_only_on_contact`). With this
  `W`, a design that latches the indication is adequate, and its code
  verifies.
- **reviewed** (`endToEnd`): a person who knows the legs reads the `W` of
  the naive development and rejects that statement. The test of the legs is
  a falsifier for it (`Observation.deploy_test`). The reviewed `W` says
  what the test showed. With this `W`, the latching design is
  not adequate. A design that uses the reading of the present pass only is
  adequate.

## The problem and its machine

Each development starts from one problem: the lander, its legs and its radar
(`W`), and the requirements of the mission (`R`). The machine is the descent
control (`controlMachine`). Its specification is a design: when the engines
are shut down.

This is the system level. It does not say what is inside the descent
control. The architecture level (`Architecture.lean`) does.

## Moments

A trace is a sequence of moments. One step of a trace is one move of one
side: the machine or its environment. No statement counts moments. The
example uses the game form of "consistent" (`DarkCorners.Trace.GameNotion`),
so the architecture level can have the value that a call returns as a
phenomenon that the drivers control.

Each formal statement is closed under stuttering (`stutterClosed`, and
`Architecture.stutterClosed` for the architecture level): it has the same
truth value on a behavior and on that behavior with states repeated. This is
the condition of Abadi and Lamport on a property. Without it, a side could
lose the game only because the other side steps two times. The theorems are
in `DarkCorners.Trace.StutterClosed`.

Each statement also passes the syntactic check `Stmt.stutterFree`
(`stutterFree`): it has no `○`, and no action of it reads the next state.

## Three points that a reviewer must know

1. **The design does not answer in the same moment.** The software needs
   more than one moment to read the sensor, to read the radar, and to
   command the engines. So the design says "at that moment or later"
   (`Design.cuts_later`).
2. **The descent control has a phenomenon `period`.** Its value changes when
   a period of the control cycle ends: a tick. The lander, the legs and the
   radar do not read it. It is in the context as a unit: `slow_descent` says
   "not in one period". The length of the period is a requirement of the
   system (JPL D-18709, p. 118: 'sampled at 100-Hz rate'), not a decision
   of the architecture level.
3. **Two statements of the domain knowledge are not about the lander on the
   surface** (`World`).
   - `slow_descent`: a requirement on a part of the system that this example
     does not specify. Whatever deploys the legs must do it early: the
     lander is not at 40 m in the control period of the deployment. The
     statement limits only `deploying` and `low`, which the legs and the
     radar control. It does not limit the descent control.

     The statement is in the first `W`, and no rule introduces it at the
     architecture level. In the game form the clock selects each tick from
     what it saw before, and the legs and the radar can make their steps
     before the clock makes one. So no strategy of the clock makes the
     statement true. It is knowledge about the world.

     One consequence: the descent control makes the ticks. If it made no
     tick after a deployment, the statement would say that the radar never
     senses 40 m. "The clock does not stop" is a statement of the
     architecture level (`Clock.clock_runs`).
   - `engines_run`: the first state. In the game the environment selects the
     first state, so no strategy of the machine can make a statement about
     the first state true. (Abadi and Lamport, "Composing Specifications",
     1993, section 4.3: the initial condition is a part of the assumption
     about the environment.)

## Simplifications

The model is smaller than the lander that the report describes.

- **One sensor.** The lander has three legs, with one sensor each. The first
  one that senses touchdown shuts the engines down. `sensor` is "one of the
  three".
- **Two samples.** The software accepts a reading only after two consecutive
  samples that are on. `sensor` is that accepted reading, not one sample. A
  transient shorter than 10 ms is thus not a report.
- **The radar.** The radar is powered off at 40 m. The software keeps a flag
  that the radar sensed 40 m. `low` is that event, not a reading of the radar
  at each moment. `Landing.low_stays` says that the event stays.
- **No health check.** At the 40 m gate, the software that flew tests each
  sensor one time: a sensor that reads contact there is marked as failed and
  ignored after that. The latching design of the model does not have this
  test. The loss does not depend on the test: the false report is at
  deployment, and the sensor reads "no contact" at the gate.
- **`Landing.spurious_at_deploy` and `Landing.contact_reads` are stronger than
  the report.** The report gives the deployment as the known cause of a false
  report. It also names failed sensors, in the two directions, and it says
  that the magnetic field at the sensor can fluctuate. The two statements
  exclude these.
- **`Mission.cutoff_after_landing` is weaker than the real requirement.** The
  report says that the thrust must end within 50 ms after touchdown. The
  model says "at that moment or later".

## Other versions

`Examples/Lander` and `Examples/LanderCalls` are older versions of this
example, with the other form of "consistent". This example does not use
them.

This file has the definitions that a reviewer must read. It has no proofs.
-/

open DarkCorners

namespace LanderSteps

/-! ## Phenomena

Each phenomenon is a Boolean. -/

/-- The domains of the lander. A domain controls its phenomena. -/
inductive Dom where
  /-- The lander and the surface of Mars. -/
  | body
  /-- The landing legs, with the touchdown sensors. -/
  | legs
  /-- The radar altimeter. -/
  | radar
  /-- The descent control: it shuts the descent engines down. -/
  | control
  deriving DecidableEq, Repr

instance : Fintype Dom :=
  ⟨{.body, .legs, .radar, .control}, by intro d; cases d <;> decide⟩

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

inductive ControlPhen where
  | cutoff
  | period
  deriving DecidableEq, Repr

instance : Fintype BodyPhen := ⟨{.landed}, by intro p; cases p; decide⟩
instance : Fintype LegsPhen := ⟨{.deploying, .sensor}, by intro p; cases p <;> decide⟩
instance : Fintype RadarPhen := ⟨{.low}, by intro p; cases p; decide⟩
instance : Fintype ControlPhen := ⟨{.cutoff, .period}, by intro p; cases p <;> decide⟩

/-- The phenomena that a domain controls. -/
abbrev PhenOf : Dom → Type
  | .body => BodyPhen
  | .legs => LegsPhen
  | .radar => RadarPhen
  | .control => ControlPhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .body => inferInstanceAs (Fintype BodyPhen)
  | .legs => inferInstanceAs (Fintype LegsPhen)
  | .radar => inferInstanceAs (Fintype RadarPhen)
  | .control => inferInstanceAs (Fintype ControlPhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .body => inferInstanceAs (DecidableEq BodyPhen)
  | .legs => inferInstanceAs (DecidableEq LegsPhen)
  | .radar => inferInstanceAs (DecidableEq RadarPhen)
  | .control => inferInstanceAs (DecidableEq ControlPhen)

def phenName : (d : Dom) → PhenOf d → String
  | .body, .landed => "landed"
  | .legs, .deploying => "deploying"
  | .legs, .sensor => "sensor"
  | .radar, .low => "low"
  | .control, .cutoff => "cutoff"
  | .control, .period => "period"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .body, .landed => ⟨"the lander rests on the surface of Mars, on its legs"⟩
  | .legs, .deploying => ⟨"the landing legs move from the stowed position to the deployed position"⟩
  | .legs, .sensor => ⟨"the touchdown sensor of one of the three legs (a Hall-effect switch) reads contact in two consecutive samples"⟩
  | .radar, .low => ⟨"the radar altimeter has sensed an altitude of 40 m, at this moment or before (the radar is powered off then, and the event is kept)"⟩
  | .control, .cutoff => ⟨"the descent engines are shut down"⟩
  | .control, .period => ⟨"the period of the control cycle: the value changes when a period ends (a tick). It is the unit of slow_descent"⟩

/-- The signature of each domain. Each phenomenon is a Boolean. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := fun _ => Bool
    designation := phenDesignation d }

/-- The context diagram. Each interface gives the domains that it connects
and the phenomena that they share.

    body ──cutoff── control ──sensor── legs
                       └──low── radar

The legs and the radar are also on the interface of `period`, only because
`World.slow_descent` uses the period as its unit. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.legs, .control}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .control}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.control, .body}, phenomena := {⟨.control, .cutoff⟩} },
    { domains := {.control, .legs, .radar}, phenomena := {⟨.control, .period⟩} }]

/-- The signature of the system level: calculated from the domains. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev landed : Phen := ⟨.body, .landed⟩
@[match_pattern] abbrev deploying : Phen := ⟨.legs, .deploying⟩
@[match_pattern] abbrev low : Phen := ⟨.radar, .low⟩
@[match_pattern] abbrev sensor : Phen := ⟨.legs, .sensor⟩
@[match_pattern] abbrev cutoff : Phen := ⟨.control, .cutoff⟩
@[match_pattern] abbrev period : Phen := ⟨.control, .period⟩

/-- The text of a statement, with the place in the report that is the reason
for the statement. "JPL D-18709" is the report of the JPL Special Review
Board, and the pages are its own page numbers. If the report is not the
source, the text says so. -/
def cited (text source : String) : String :=
  text ++ " [Source: " ++ source ++ "]"

/-- A statement that is a formula with no ghost. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Temporal Sig) :=
  ⟨text, .atom (.formal (.ofLtl φ))⟩

/-! ## W: the lander, its legs and its radar -/

/-- At contact, the sensor reports contact. -/
def contactReads : Ltl Sig :=
  .always (.action (atom% fun s => s landed = true → s sensor = true))

/-- On the surface, the radar has sensed 40 m. -/
def landedIsLow : Ltl Sig :=
  .always (.action (atom% fun s => s landed = true → s low = true))

/-- The lander does not leave the surface. -/
def staysLanded : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s landed = true))
    (.always (.action (atom% fun s => s landed = true))))

/-- The radar does not sense 40 m a second time: the event stays. -/
def lowStays : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s low = true))
    (.always (.action (atom% fun s => s low = true))))

/-- **Naive.** What the designers believed: the sensor reports contact only
at contact. The report shows that it is false. -/
def readsOnlyOnContact : Ltl Sig :=
  .always (.action (atom% fun s => s sensor = true → s landed = true))

/-- **Reviewed.** A report without contact happens only while the legs
deploy. -/
def spuriousAtDeploy : Ltl Sig :=
  .always (.action (atom% fun s => s sensor = true ∧ s landed = false → s deploying = true))

/-- **Reviewed.** The legs deploy above 40 m. -/
def deploysHigh : Ltl Sig :=
  .always (.action (atom% fun s => s deploying = true → s low = false))

/-- From a moment in which the legs deploy, the radar does not sense 40 m
before the next tick: the lander is high at the deployment, and it does not
come down to 40 m in one period. This is a requirement on whatever deploys
the legs, with the control period as the unit. The formula limits only
`deploying` and `low`. A tick is a change of `period`, so the formula has one
part for each value of `period`. -/
def slowDescent : Ltl Sig :=
  .and
    (.always (.implies (.action (atom% fun s => s deploying = true ∧ s period = true))
      (.weakUntil (.action (atom% fun s => s low = false))
        (.action (atom% fun s => s period = false)))))
    (.always (.implies (.action (atom% fun s => s deploying = true ∧ s period = false))
      (.weakUntil (.action (atom% fun s => s low = false))
        (.action (atom% fun s => s period = true)))))

/-- At the first moment, the engines are not shut down. -/
def enginesRun : Ltl Sig :=
  .action (atom% fun s => s cutoff = false)

/-! ## R: the requirements of the mission -/

/-- The engines are not shut down before the lander is on the surface. -/
def noEarlyCutoff : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true → s landed = true))

/-- When the lander is on the surface, the engines are shut down at some
moment. -/
def cutoffAfterLanding : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s landed = true))
    (.eventually (.action (atom% fun s => s cutoff = true))))

/-! ## S: when the engines are shut down -/

/-- The engines are shut down only below 40 m. -/
def cutsOnlyLow : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true → s low = true))

/-- The engines are not shut down until the sensor reports contact. -/
def waitsForReading : Ltl Sig :=
  .weakUntil (.action (atom% fun s => s cutoff = false)) (.action (atom% fun s => s sensor = true))

/-- The engines are shut down only below 40 m and with a report of the
sensor at that moment. -/
def cutsOnlyOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true → s low = true ∧ s sensor = true))

/-- When the sensor reports contact and the radar has sensed 40 m, the
engines are shut down at that moment or later. -/
def cutsLater : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s sensor = true ∧ s low = true))
    (.eventually (.action (atom% fun s => s cutoff = true))))

/-! ## An observation -/

/-- The test of the legs: at some moment the legs deploy, the sensor reports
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

instance : Fintype Landing :=
  ⟨{.contact_reads, .landed_is_low, .stays_landed, .low_stays, .reads_only_on_contact,
    .spurious_at_deploy, .deploys_high}, by intro k; cases k <;> decide⟩

def Landing.stmt : Table Landing (Stmt Sig (Temporal Sig))
  | .contact_reads => LanderSteps.stmt contactReads
      (cited "When the lander is on the surface, the touchdown sensor reports contact."
        "JPL D-18709, p. 114: 'Each leg is fitted with a Hall Effect magnetic sensor that generates a voltage when its leg contacts the surface of Mars.' The report also permits a sensor that 'fails to detect the touchdown'; this statement excludes it.")
  | .landed_is_low => LanderSteps.stmt landedIsLow
      (cited "When the lander is on the surface, the radar has sensed 40 m."
        "JPL D-18709, p. 116: the enable flag 'is set to Enabled when the Radar senses 40 meters altitude'. The report does not say this statement directly: a lander on the surface has passed 40 m, and the statement assumes that the radar sensed it.")
  | .stays_landed => LanderSteps.stmt staysLanded
      (cited "When the lander is on the surface, it is on the surface at each later moment."
        "Not from the report: an assumption of the example. The report does not discuss a lander that leaves the surface after contact.")
  | .low_stays => LanderSteps.stmt lowStays
      (cited "When the radar has sensed 40 m, it has sensed 40 m at each later moment."
        "JPL D-18709, p. 116: the enable flag 'is initially set at Disabled when the sequence begins and then is set to Enabled when the Radar senses 40 meters altitude'. The logic that the report describes does not clear it.")
  | .reads_only_on_contact => LanderSteps.stmt readsOnlyOnContact
      (cited "The touchdown sensor reports contact only when the lander is on the surface."
        "JPL D-18709, p. 119: 'the software designers and systems engineers were not aware of the transient behavior from the Hall Effect sensors'. This statement is what they believed. The report shows that it is false.")
  | .spurious_at_deploy => LanderSteps.stmt spuriousAtDeploy
      (cited "If the touchdown sensor reports contact and the lander is not on the surface, the legs are deploying."
        "JPL D-18709, p. 114: 'The touchdown sensors characteristically generate a false momentary signal at leg deployment.' p. 117: 'When the transient dynamics have damped out ... the sensor will not provide an indication of True.' The report also names failed sensors; this statement excludes them.")
  | .deploys_high => LanderSteps.stmt deploysHigh
      (cited "While the legs deploy, the radar has not sensed 40 m."
        "JPL D-18709, p. 114: the legs deploy 'at an altitude of about 1500 meters while the lander is still attached to the parachute'. p. 117: the deployments 'are complete at entry plus 4 minutes 13 seconds', and the lander is at the 40-meter gate at 'entry plus 5 minutes 16 seconds'.")

/-- The requirements of the mission. -/
inductive Mission where
  | no_early_cutoff
  | cutoff_after_landing
  deriving DecidableEq, Repr

instance : KeyName Mission := .ofRepr

instance : Fintype Mission :=
  ⟨{.no_early_cutoff, .cutoff_after_landing}, by intro k; cases k <;> decide⟩

def Mission.stmt : Table Mission (Stmt Sig (Temporal Sig))
  | .no_early_cutoff => LanderSteps.stmt noEarlyCutoff
      (cited "The descent engines are not shut down before the lander is on the surface."
        "JPL D-18709, p. 114: 'The flight software is also required to protect against a premature touchdown signal or a failed sensor in any of the landing legs.' After a premature shutdown the lander 'would free fall to the surface ... and be destroyed'.")
  | .cutoff_after_landing => LanderSteps.stmt cutoffAfterLanding
      (cited "When the lander is on the surface, the descent engines are shut down at that moment or later."
        "JPL D-18709, p. 114: 'It is important to get the engine thrust terminated within 50 milliseconds after touchdown to avoid overturning the lander.' This statement is weaker: it has no time limit.")

/-- The designs for the engines. The latching design, which flew, is
`cuts_only_low`, `waits_for_reading` and `cuts_later`. The filtering design
is `cuts_only_on_reading` and `cuts_later`. -/
inductive Design where
  | cuts_only_low
  | waits_for_reading
  | cuts_only_on_reading
  | cuts_later
  deriving DecidableEq, Repr

instance : KeyName Design := .ofRepr

instance : Fintype Design :=
  ⟨{.cuts_only_low, .waits_for_reading, .cuts_only_on_reading, .cuts_later},
    by intro k; cases k <;> decide⟩

def Design.stmt : Table Design (Stmt Sig (Temporal Sig))
  | .cuts_only_low => LanderSteps.stmt cutsOnlyLow
      (cited "The engines are shut down only when the radar has sensed 40 m."
        "JPL D-18709, p. 118, system requirement: 'the use of the touchdown sensor data shall not begin until 12 meters above the surface. (Note: The altitude was later changed from 12 meters to 40 meters above the surface.)' p. 116: the command needs 'Event Enabled'.")
  | .waits_for_reading => LanderSteps.stmt waitsForReading
      (cited "The engines are not shut down before the touchdown sensor has reported contact."
        "JPL D-18709, p. 116: 'The logic asks if both the Last Touchdown Indicator and the Current Touchdown Indicator are in the True state. If they are, the Indicator State is set to True'. The command needs the Indicator State to be True.")
  | .cuts_only_on_reading => LanderSteps.stmt cutsOnlyOnReading
      (cited "The engines are shut down only when the radar has sensed 40 m and the touchdown sensor reports contact."
        "JPL D-18709, p. 117: 'The correction provided by the 2001 flight software would prevent descent engine shutdown until the real touchdown occurs.' p. 118: 'Touchdown determination shall be based on two sequential reads of a single sensor indicating touchdown.'")
  | .cuts_later => LanderSteps.stmt cutsLater
      (cited "When the touchdown sensor reports contact and the radar has sensed 40 m, the engines are shut down at that moment or later."
        "JPL D-18709, p. 114: thrust must end 'within 50 milliseconds after touchdown'. This statement is weaker: it has no time limit. The software needs more than one moment to answer.")

/-- A requirement on the deployment of the legs, and the first moment. A
person who knows the descent reviews these statements. `slow_descent` is in
the reviewed development only. -/
inductive World where
  | slow_descent
  | engines_run
  deriving DecidableEq, Repr

instance : KeyName World := .ofRepr
instance : Fintype World := ⟨{.slow_descent, .engines_run}, by intro k; cases k <;> decide⟩

def World.stmt : Table World (Stmt Sig (Temporal Sig))
  | .slow_descent => LanderSteps.stmt slowDescent
      (cited "From a moment in which the landing legs deploy, the radar does not sense 40 m before the next tick."
        "JPL D-18709, p. 117: the deployments 'are complete at entry plus 4 minutes 13 seconds', and the lander is at the 40-meter gate at 'entry plus 5 minutes 16 seconds'. The statement needs much less than the report gives: not in the same period of 10 ms. It is a requirement on the part of the system that deploys the legs, which this example does not specify. The period is its unit (p. 118: 'sampled at 100-Hz rate').")
  | .engines_run => LanderSteps.stmt enginesRun
      (cited "At the first moment, the descent engines are not shut down."
        "Not from the report: an assumption of the example. The descent that the report describes starts with the engines in operation (p. 114).")

/-- What was observed in tests. An observation is not domain knowledge: it is
a fact that a statement of `W` must permit. The naive `W` does not permit
this one (`deploy_test_refutes_naive`), and the reviewed `W` does
(`Architecture.deploy_test_fits_reviewed`). -/
inductive Observation where
  | deploy_test
  deriving DecidableEq, Repr

instance : KeyName Observation := .ofRepr
instance : Fintype Observation := ⟨{.deploy_test}, by intro k; cases k; decide⟩

def Observation.stmt : Table Observation (Stmt Sig (Temporal Sig))
  | .deploy_test => LanderSteps.stmt deployTest
      (cited "In a test of the legs, the touchdown sensor reported contact while the legs deployed, without contact."
        "JPL D-18709, p. 118: in two deployment tests of a 2001 lander, the transients were 12, 26.5 and 7.3 ms, and 16, 12 and 25 ms; each test 'would have resulted in a premature descent engine thrust termination'.")

/-! # The informal statements

Each statement of `W` and of `R` as an informal statement: a sentence with
no formula. It has the text of the statement, and the phenomena that the
sentence is about. The rule `formalize` (`Examples/LanderSteps.lean`) goes
from the sentences to the formulas. -/

/-- An informal statement with the text of the statement `of`. -/
def sentence (name : String) (scope : PhenSet Sig) (of : Stmt Sig (Temporal Sig)) :
    Stmt Sig (Temporal Sig) :=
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
  | slow_descent
  | engines_run
  | no_early_cutoff
  | cutoff_after_landing
  deriving DecidableEq, Repr

instance : Fintype Informal :=
  ⟨{.contact_reads, .landed_is_low, .stays_landed, .low_stays, .reads_only_on_contact,
    .spurious_at_deploy,
    .deploys_high, .slow_descent, .engines_run, .no_early_cutoff, .cutoff_after_landing},
    by intro k; cases k <;> decide⟩

/-- The name of an informal statement is `informal_` and the name of its
formula. -/
instance : KeyName Informal where
  name := fun k => "informal_" ++ (KeyName.ofRepr (K := Informal)).name k

def Informal.stmt : Table Informal (Stmt Sig (Temporal Sig))
  | .contact_reads =>
    sentence "informal_contact_reads" {landed, sensor} (Landing.stmt .contact_reads)
  | .landed_is_low => sentence "informal_landed_is_low" {landed, low} (Landing.stmt .landed_is_low)
  | .stays_landed => sentence "informal_stays_landed" {landed} (Landing.stmt .stays_landed)
  | .low_stays => sentence "informal_low_stays" {low} (Landing.stmt .low_stays)
  | .reads_only_on_contact =>
    sentence "informal_reads_only_on_contact" {landed, sensor}
      (Landing.stmt .reads_only_on_contact)
  | .spurious_at_deploy =>
    sentence "informal_spurious_at_deploy" {landed, sensor, deploying}
      (Landing.stmt .spurious_at_deploy)
  | .deploys_high => sentence "informal_deploys_high" {deploying, low} (Landing.stmt .deploys_high)
  | .slow_descent =>
    sentence "informal_slow_descent" {deploying, low, period} (World.stmt .slow_descent)
  | .engines_run => sentence "informal_engines_run" {cutoff} (World.stmt .engines_run)
  | .no_early_cutoff =>
    sentence "informal_no_early_cutoff" {cutoff, landed} (Mission.stmt .no_early_cutoff)
  | .cutoff_after_landing =>
    sentence "informal_cutoff_after_landing" {cutoff, landed} (Mission.stmt .cutoff_after_landing)

/-! # The table of the system level -/

abbrev K : Type := Landing ⊕ Mission ⊕ Design ⊕ World ⊕ Observation ⊕ Informal

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Temporal Sig)) :=
  Landing.stmt ⊕ₜ Mission.stmt ⊕ₜ Design.stmt ⊕ₜ World.stmt ⊕ₜ Observation.stmt ⊕ₜ
    Informal.stmt

/-- The context of the system level. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := K
  stmts := stmts

/-- Each statement of the system level passes the check: it has no `○`, and
no action of it reads the next state. -/
theorem stutterFree : ∀ k : K, (stmts k).stutterFree = true := by
  decide

/-- **Each formal statement of the system level is closed under
stuttering**: it has the same truth value on a behavior and on that behavior
with states repeated. No statement has a ghost, so this is the theorem for
formulas with no `○`. -/
theorem stutterClosed : ∀ k : K, (stmts k).StutterClosed := by
  intro k
  rcases k with k | k | k | k | k | k <;> cases k <;>
    first
      | exact trivial
      | exact Temporal.ofLtl_stutterClosed (by next_free)

/-! # The two developments

The example has two developments of the same requirements. They differ in
the domain knowledge `W` about the touchdown sensor, and in the design.

- **naive** (`Naive.endToEnd`, `Naive.design`): "the sensor reports contact
  only when the lander is on the surface" (`Landing.reads_only_on_contact`).
  With this `W`, the latching design, which flew, is adequate, and its code
  verifies.
- **reviewed** (`endToEnd`, `design`): a person who knows the legs reads the
  `W` of the naive development and rejects that statement. The reviewed `W`
  says what the test of the legs showed: a false report happens only while
  the legs deploy (`Landing.spurious_at_deploy`), the legs deploy above
  40 m (`Landing.deploys_high`), and the lander does not come to 40 m in
  the control period of the deployment (`World.slow_descent`). With this
  `W` the latching design is not adequate
  (`Architecture.latch_not_adequate`), and the filtering design is. -/

/-- The machine: the descent control. -/
abbrev controlMachine : Finset Dom := {.control}

namespace Naive

/-- The problem as the designers saw it: the lander (`W`), with the
statement that the sensor reports contact only at contact, and the
requirements of the mission (`R`). -/
def endToEnd : Problem ctx where
  name := "naive"
  machine := controlMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.reads_only_on_contact, ↑World.engines_run}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `endToEnd`: the latching design. -/
def design : Solution K where
  name := "naive"
  S := {↑Design.cuts_only_low, ↑Design.waits_for_reading, ↑Design.cuts_later}

end Naive

/-- The problem after the review: `reads_only_on_contact` is out of `W`, and
three statements that agree with the test of the legs are in. -/
def endToEnd : Problem ctx where
  name := "reviewed"
  machine := controlMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high,
    ↑World.slow_descent, ↑World.engines_run}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `endToEnd`: the filtering design. -/
def design : Solution K where
  name := "reviewed"
  S := {↑Design.cuts_only_on_reading, ↑Design.cuts_later}


/-! # The problem in informal statements -/

/-- Each sentence of `W` with its reading. -/
abbrev readings : List (K × K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.spurious_at_deploy, ↑Landing.spurious_at_deploy),
   (↑Informal.deploys_high, ↑Landing.deploys_high),
   (↑Informal.slow_descent, ↑World.slow_descent),
   (↑Informal.engines_run, ↑World.engines_run)]

/-- Each sentence of `R` with its reading. -/
abbrev missionReadings : List (K × K) :=
  [(↑Informal.no_early_cutoff, ↑Mission.no_early_cutoff),
   (↑Informal.cutoff_after_landing, ↑Mission.cutoff_after_landing)]

/-- The problem in informal statements: each statement of `W` and of `R` is
informal. No statement has a formula. -/
def informal : Problem ctx where
  name := "reviewed_informal"
  machine := controlMachine
  W := {↑Informal.contact_reads, ↑Informal.landed_is_low, ↑Informal.stays_landed,
    ↑Informal.low_stays, ↑Informal.spurious_at_deploy, ↑Informal.deploys_high,
    ↑Informal.slow_descent, ↑Informal.engines_run}
  R := {↑Informal.no_early_cutoff, ↑Informal.cutoff_after_landing}

namespace Naive

/-- Each sentence of the naive `W` with its reading. -/
abbrev readings : List (K × K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.reads_only_on_contact, ↑Landing.reads_only_on_contact),
   (↑Informal.engines_run, ↑World.engines_run)]

/-- The naive problem in informal statements. -/
def informal : Problem ctx where
  name := "naive_informal"
  machine := controlMachine
  W := {↑Informal.contact_reads, ↑Informal.landed_is_low, ↑Informal.stays_landed,
    ↑Informal.low_stays, ↑Informal.reads_only_on_contact, ↑Informal.engines_run}
  R := {↑Informal.no_early_cutoff, ↑Informal.cutoff_after_landing}

end Naive

end LanderSteps
