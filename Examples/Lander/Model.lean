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

The loss, as the review boards reported it: when the legs deploy, at about
1500 m, the touchdown sensors can give a short false signal. Tests of the
legs showed it. The software requirements did not say it. The software kept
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
  deriving DecidableEq, Repr

instance : Fintype Phen :=
  ⟨{.landed, .deploying, .low, .sensor, .cutoff, .cmd}, by intro p; cases p <;> decide⟩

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
  denotation := Val
  designation
    | .landed => ⟨"the lander rests on the surface of Mars, on its legs"⟩
    | .deploying => ⟨"the landing legs move from the stowed position to the deployed position"⟩
    | .low => ⟨"the radar altimeter reports an altitude below 40 m"⟩
    | .sensor => ⟨"the touchdown sensor of a leg (a Hall-effect switch) reports contact"⟩
    | .cutoff => ⟨"the descent engines are shut down"⟩
    | .cmd => ⟨"the flight software commands the shutdown of the descent engines in this cycle"⟩

/-- A statement that is a formula. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨text, .atom (.formal φ)⟩

/-! # Level 1: the system -/

/-! ## W: the lander, its legs and its radar -/

/-- At contact, the sensor reports contact. -/
def contactReads : Ltl Sig :=
  .always (.action (atom% fun s => s .landed = true → s .sensor = true))

/-- On the surface, the radar reports an altitude below 40 m. -/
def landedIsLow : Ltl Sig :=
  .always (.action (atom% fun s => s .landed = true → s .low = true))

/-- The lander does not leave the surface. -/
def staysLanded : Ltl Sig :=
  .always (.action (action% fun s s' => s .landed = true → s' .landed = true))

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
  | reads_only_on_contact
  | spurious_at_deploy
  | deploys_high
  deriving DecidableEq, Repr

instance : KeyName Landing := .ofRepr

def Landing.stmt : Table Landing (Stmt Sig (Ltl Sig))
  | .contact_reads => Lander.stmt contactReads
      "When the lander is on the surface, the touchdown sensor reports contact."
  | .landed_is_low => Lander.stmt landedIsLow
      "When the lander is on the surface, the radar reports an altitude below 40 m."
  | .stays_landed => Lander.stmt staysLanded
      "When the lander is on the surface, it is on the surface at the next instant."
  | .reads_only_on_contact => Lander.stmt readsOnlyOnContact
      "The touchdown sensor reports contact only when the lander is on the surface."
  | .spurious_at_deploy => Lander.stmt spuriousAtDeploy
      "If the touchdown sensor reports contact and the lander is not on the surface, the legs are deploying."
  | .deploys_high => Lander.stmt deploysHigh
      "While the legs deploy, the radar reports an altitude of 40 m or more."

/-- The requirements of the mission. -/
inductive Mission where
  | no_early_cutoff
  | cutoff_after_landing
  deriving DecidableEq, Repr

instance : KeyName Mission := .ofRepr

def Mission.stmt : Table Mission (Stmt Sig (Ltl Sig))
  | .no_early_cutoff => Lander.stmt noEarlyCutoff
      "The descent engines are not shut down before the lander is on the surface."
  | .cutoff_after_landing => Lander.stmt cutoffAfterLanding
      "When the lander is on the surface, the descent engines are shut down at that instant or later."

/-- The latching design, for the flight computer. -/
inductive Latch where
  | cuts_after_reading
  | cuts_only_low
  | waits_for_reading
  deriving DecidableEq, Repr

instance : KeyName Latch := .ofRepr

def Latch.stmt : Table Latch (Stmt Sig (Ltl Sig))
  | .cuts_after_reading => Lander.stmt cutsAfterReading
      "After the touchdown sensor has reported contact, the engines are shut down at each instant at which the radar reports below 40 m."
  | .cuts_only_low => Lander.stmt cutsOnlyLow
      "The engines are shut down only when the radar reports below 40 m."
  | .waits_for_reading => Lander.stmt waitsForReading
      "The engines are not shut down before the touchdown sensor has reported contact."

/-- The filtering design, for the flight computer. -/
inductive Filter where
  | cuts_on_reading
  | cuts_only_on_reading
  deriving DecidableEq, Repr

instance : KeyName Filter := .ofRepr

def Filter.stmt : Table Filter (Stmt Sig (Ltl Sig))
  | .cuts_on_reading => Lander.stmt cutsOnReading
      "When the radar reports below 40 m and the touchdown sensor reports contact, the engines are shut down."
  | .cuts_only_on_reading => Lander.stmt cutsOnlyOnReading
      "The engines are shut down only when the radar reports below 40 m and the touchdown sensor reports contact."

/-- The engine valve. A person who knows the propulsion system reviews it. -/
inductive Engine where
  | valve
  deriving DecidableEq, Repr

instance : KeyName Engine := .ofRepr

def Engine.stmt : Table Engine (Stmt Sig (Ltl Sig))
  | .valve => Lander.stmt Lander.valve
      "The engines are shut down in a cycle exactly when the software commands the shutdown in that cycle."

/-- The latching design, for the software. -/
inductive LatchCmd where
  | cmd_after_reading
  | cmd_only_low
  | cmd_waits_for_reading
  deriving DecidableEq, Repr

instance : KeyName LatchCmd := .ofRepr

def LatchCmd.stmt : Table LatchCmd (Stmt Sig (Ltl Sig))
  | .cmd_after_reading => Lander.stmt cmdAfterReading
      "After the touchdown sensor has reported contact, the software commands the shutdown in each cycle in which the radar reports below 40 m."
  | .cmd_only_low => Lander.stmt cmdOnlyLow
      "The software commands the shutdown only in a cycle in which the radar reports below 40 m."
  | .cmd_waits_for_reading => Lander.stmt cmdWaitsForReading
      "The software does not command the shutdown before the touchdown sensor has reported contact."

/-- The filtering design, for the software. -/
inductive FilterCmd where
  | cmd_on_reading
  | cmd_only_on_reading
  deriving DecidableEq, Repr

instance : KeyName FilterCmd := .ofRepr

def FilterCmd.stmt : Table FilterCmd (Stmt Sig (Ltl Sig))
  | .cmd_on_reading => Lander.stmt cmdOnReading
      "In a cycle in which the radar reports below 40 m and the touchdown sensor reports contact, the software commands the shutdown."
  | .cmd_only_on_reading => Lander.stmt cmdOnlyOnReading
      "The software commands the shutdown only in a cycle in which the radar reports below 40 m and the touchdown sensor reports contact."

/-- What was observed in tests. An observation is not domain knowledge: it is
a fact that a statement of `W` must permit. -/
inductive Observation where
  | deploy_test
  deriving DecidableEq, Repr

instance : KeyName Observation := .ofRepr

def Observation.stmt : Table Observation (Stmt Sig (Ltl Sig))
  | .deploy_test => Lander.stmt deployTest
      "In a test of the legs, the touchdown sensor reported contact while the legs deployed, without contact."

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
    ⟨"The platform calls step one time in each control cycle, and nothing else. In the call for instant n, the ghost predicate cycle(n, c) holds the value c of cmd at instant n, and sensor_at(n) and low_at(n) are the values of sensor and low at instant n.",
     .atom (.informal ⟨"harness", ⟨"harness.h"⟩, {.cmd, .sensor, .low}⟩)⟩
  | .drivers =>
    ⟨"In a control cycle, read_sensor() returns the value of sensor, and below_40m() returns the value of low.",
     .atom (.informal ⟨"drivers", ⟨"read_sensor and below_40m in harness.h"⟩, {.sensor, .low}⟩)⟩
  | .latch_init =>
    ⟨"At the first call of step, the global variable indicated of latch.c is false, and only step writes it.",
     .atom (.informal ⟨"latch_init", ⟨"the global indicated in latch.c"⟩, {.cmd}⟩)⟩
  | .c_semantics =>
    ⟨"The flight computer runs C as VeriFast models it.",
     .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩, {.cmd}⟩)⟩

/-- The code. The specification of the last level is the file itself. -/
inductive Code where
  | latch_c
  | filter_c
  deriving DecidableEq, Repr

instance : KeyName Code := .ofRepr

def Code.stmt : Table Code (Stmt Sig (Ltl Sig))
  | .latch_c =>
    ⟨"The software runs the function step of latch.c.",
     .atom (.informal ⟨"latch_c", ⟨"latch.c"⟩, {.cmd, .sensor, .low}⟩)⟩
  | .filter_c =>
    ⟨"The software runs the function step of filter.c.",
     .atom (.informal ⟨"filter_c", ⟨"filter.c"⟩, {.cmd, .sensor, .low}⟩)⟩

/-! # The table of the development -/

abbrev K : Type :=
  Landing ⊕ Mission ⊕ Latch ⊕ Filter ⊕ Engine ⊕ LatchCmd ⊕ FilterCmd ⊕ Observation ⊕ Tool ⊕ Code

set_option synthInstance.maxSize 8192 in
instance : DecidableEq K := inferInstance

abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  Landing.stmt ⊕ₜ Mission.stmt ⊕ₜ Latch.stmt ⊕ₜ Filter.stmt ⊕ₜ Engine.stmt ⊕ₜ LatchCmd.stmt ⊕ₜ
    FilterCmd.stmt ⊕ₜ Observation.stmt ⊕ₜ Tool.stmt ⊕ₜ Code.stmt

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
    ↑Landing.reads_only_on_contact}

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
    ↑Landing.spurious_at_deploy, ↑Landing.deploys_high}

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

end Lander
