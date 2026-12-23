import DarkCorners.Problems
import DarkCorners.Trace

/-!
# lander: the system level

The touchdown monitor of a Mars lander, after the loss of Mars Polar Lander
in December 1999.

During the powered descent, the descent engines fire. They must stop when the
lander is on the surface. The flight software cannot see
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

## The problem and its machine

Each development starts from one problem, `endToEnd`: the lander, its legs
and its radar (`W`), and the requirements of the mission (`R`). The machine
is the descent control (`controlMachine`). Its specification is a design
(`design`): when the engines are shut down. Each claim about the two has a
proof in Lean.

This is the system level. It does not say what is inside the descent
control.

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
  deriving DecidableEq, Repr

instance : Fintype BodyPhen := ⟨{.landed}, by intro p; cases p; decide⟩
instance : Fintype LegsPhen := ⟨{.deploying, .sensor}, by intro p; cases p <;> decide⟩
instance : Fintype RadarPhen := ⟨{.low}, by intro p; cases p; decide⟩
instance : Fintype ControlPhen := ⟨{.cutoff}, by intro p; cases p; decide⟩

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

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .body, .landed => ⟨"the lander rests on the surface of Mars, on its legs"⟩
  | .legs, .deploying => ⟨"the landing legs move from the stowed position to the deployed position"⟩
  | .legs, .sensor => ⟨"the touchdown sensor of one of the three legs (a Hall-effect switch) reads contact in this cycle and in the cycle before"⟩
  | .radar, .low => ⟨"the radar altimeter has sensed an altitude of 40 m, in this cycle or before (the radar is powered off then, and the event is kept)"⟩
  | .control, .cutoff => ⟨"the descent engines are shut down"⟩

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
-/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.legs, .control}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .control}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.control, .body}, phenomena := {⟨.control, .cutoff⟩} }]

/-- The signature of the system level: calculated from the domains. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev landed : Phen := ⟨.body, .landed⟩
@[match_pattern] abbrev deploying : Phen := ⟨.legs, .deploying⟩
@[match_pattern] abbrev low : Phen := ⟨.radar, .low⟩
@[match_pattern] abbrev sensor : Phen := ⟨.legs, .sensor⟩
@[match_pattern] abbrev cutoff : Phen := ⟨.control, .cutoff⟩

/-- The text of a statement, with the place in the report that is the reason
for the statement. "JPL D-18709" is the report of the JPL Special Review
Board, and the pages are its own page numbers. If the report is not the
source, the text says so. -/
def cited (text source : String) : String :=
  text ++ " [Source: " ++ source ++ "]"

/-- A statement that is a formula. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨text, .atom (.formal φ)⟩

/-! # The design for the engines -/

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

/-! ## S, latching design

The design that flew. The descent control keeps each report of the sensor, and uses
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

The design after the review. The descent control uses the report of the current
cycle only, and only below 40 m. -/

/-- Below 40 m, a report of the sensor shuts the engines down. -/
def cutsOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s low = true ∧ s sensor = true → s cutoff = true))

/-- The engines are shut down only below 40 m and with a report of the
sensor in the same cycle. -/
def cutsOnlyOnReading : Ltl Sig :=
  .always (.action (atom% fun s => s cutoff = true → s low = true ∧ s sensor = true))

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

/-! # The informal statements

Each statement about the lander and the mission as an informal
statement: a sentence with no formula. Its scope says which phenomena the
sentence is about, before a formula exists.

The formula of the same name in `Landing` or `Mission` is a reading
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
  | .no_early_cutoff => sentence "informal_no_early_cutoff" {cutoff, landed} (Mission.stmt .no_early_cutoff)
  | .cutoff_after_landing =>
    sentence "informal_cutoff_after_landing" {cutoff, landed} (Mission.stmt .cutoff_after_landing)

/-! # The table of the system level -/

abbrev K : Type :=
  Landing ⊕ Mission ⊕ Latch ⊕ Filter ⊕ Observation ⊕ Informal

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  Landing.stmt ⊕ₜ Mission.stmt ⊕ₜ Latch.stmt ⊕ₜ Filter.stmt ⊕ₜ
    Observation.stmt ⊕ₜ Informal.stmt

/-- The context of the system level: the context diagram and the table. -/
abbrev ctx : Context Ltl where
  diagram := diagram
  K := K
  stmts := stmts

/-! # The machine -/

/-- The machine of the problem: the descent control. It sees the sensor and
the radar, and it controls the shutdown of the engines. -/
abbrev controlMachine : Finset Dom := {.control}

/-- The classes that the context gives for the descent control. -/
def controlClass : Phen → Class
  | landed => .eh
  | deploying => .eh
  | low => .ev
  | sensor => .ev
  | cutoff => .sv

/-- Lean calculates the classes from the context. They are those of the
table. -/
theorem controlClass_eq : diagram.classOf controlMachine = controlClass := by
  decide

/-! # The readings of the requirements -/

/-- The requirements of the mission as sentences, each with its reading. -/
abbrev missionReadings : List (K × K) :=
  [(↑Informal.no_early_cutoff, ↑Mission.no_early_cutoff),
   (↑Informal.cutoff_after_landing, ↑Mission.cutoff_after_landing)]

/-! # The naive development -/

namespace Naive

/-- The problem: the lander (`W`), and the requirements of the mission
(`R`). The machine is the descent control. -/
def endToEnd : Problem ctx where
  name := "naive"
  machine := controlMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.reads_only_on_contact}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `endToEnd`: the latching design. It says when
the engines are shut down. The descent control can see what it reads. -/
def design : Solution K where
  name := "naive"
  S := {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading}

/-- The domain knowledge as sentences, each with its reading. -/
abbrev readings : List (K × K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.reads_only_on_contact, ↑Landing.reads_only_on_contact)]

/-- The problem in informal statements: each statement of `W` and of `R` is
informal. No statement has a formula. -/
def informal : Problem ctx where
  name := "naive_informal"
  machine := controlMachine
  W := {↑Informal.contact_reads, ↑Informal.landed_is_low, ↑Informal.stays_landed, ↑Informal.low_stays,
    ↑Informal.reads_only_on_contact}
  R := {↑Informal.no_early_cutoff, ↑Informal.cutoff_after_landing}

end Naive

/-! # The reviewed development -/

namespace Reviewed

/-- The problem: the lander (`W`), and the requirements of the mission
(`R`). The machine is the descent control. After the review,
`reads_only_on_contact` is out of `W`, and two statements that agree with the
test of the legs are in. -/
def endToEnd : Problem ctx where
  name := "reviewed"
  machine := controlMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `endToEnd`: the filtering design. It says when
the engines are shut down. The descent control can see what it reads. -/
def design : Solution K where
  name := "reviewed"
  S := {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading}

/-- The domain knowledge as sentences, each with its reading. -/
abbrev readings : List (K × K) :=
  [(↑Informal.contact_reads, ↑Landing.contact_reads),
   (↑Informal.landed_is_low, ↑Landing.landed_is_low),
   (↑Informal.stays_landed, ↑Landing.stays_landed),
   (↑Informal.low_stays, ↑Landing.low_stays),
   (↑Informal.spurious_at_deploy, ↑Landing.spurious_at_deploy),
   (↑Informal.deploys_high, ↑Landing.deploys_high)]

/-- The problem in informal statements: each statement of `W` and of `R` is
informal. No statement has a formula. -/
def informal : Problem ctx where
  name := "reviewed_informal"
  machine := controlMachine
  W := {↑Informal.contact_reads, ↑Informal.landed_is_low, ↑Informal.stays_landed, ↑Informal.low_stays,
    ↑Informal.spurious_at_deploy, ↑Informal.deploys_high}
  R := {↑Informal.no_early_cutoff, ↑Informal.cutoff_after_landing}

end Reviewed

/-! # The other two candidates

Two `W` and two designs give four problems with a specification. The two
developments use two of them. These are the other two.

| | latching design | filtering design |
| --- | --- | --- |
| naive `W` | `Naive.endToEnd`: adequate | `Candidate.filterNaive`: adequate |
| reviewed `W` | `Candidate.latchReviewed`: **not adequate** | `Reviewed.endToEnd`: adequate |
-/

namespace Candidate

/-- The reviewed domain knowledge with the design that flew. -/
def latchReviewed : Problem ctx where
  name := "latch_reviewed"
  machine := controlMachine
  W := Reviewed.endToEnd.W
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `latchReviewed`. -/
abbrev latchReviewed.solution : Solution K := Naive.design

/-- The naive domain knowledge with the design after the review. -/
def filterNaive : Problem ctx where
  name := "filter_naive"
  machine := controlMachine
  W := Naive.endToEnd.W
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `filterNaive`. -/
abbrev filterNaive.solution : Solution K := Reviewed.design

end Candidate

end Lander
