import Mathlib.Data.Fintype.Sum
import DarkCorners.Problems
import DarkCorners.Trace
import Examples.Lander.Model

/-!
# lander with calls: the system level

The second version of the Lander example (`Examples/Lander`). Read that
example first: the mission, the report of the review board, and the
simplifications are the same.

This version has two changes.

1. **Moments, not cycles.** In `Examples/Lander` an instant is one control
   cycle. Here a moment is one move of one party: the world changes, or the
   software makes one call, or nothing happens. No statement counts moments.
   A control cycle is the time from one tick of a clock to the next. The
   clock is at the architecture level (`Architecture.lean`).
2. **The design does not answer in the same moment.** The software needs
   more than one moment to read the sensor, to read the radar, and to
   command the engines. So the design says "at that moment or later"
   (`Design.cuts_later`), where the first example says "in that cycle".

The context diagram, the phenomena and the requirements are those of
`Examples/Lander/Model.lean`. The formalism is `Temporal`: a statement can
have a ghost. No statement of this level has one.

## Statements that are different from `Examples/Lander`

| Statement | First example | Here | Same meaning |
|---|---|---|---|
| `Landing.stays_landed` | `landed` now gives `landed` at the next instant | `landed` now gives `landed` at each later moment | yes: `staysLanded_iff` |
| `Landing.low_stays` | the same form, for `low` | the same form, for `low` | yes: `lowStays_iff` |
| `Design.cuts_later` | `Latch.cuts_after_reading`, `Filter.cuts_on_reading`: the shutdown is in the cycle of the reading | the shutdown is at that moment or later | no: weaker |

The first two are restated because the check `Stmt.stutterFree` refuses a
statement that reads the next state. Each statement of this level passes the
check (`stutterFree`).

This file has the definitions that a reviewer must read. It has no proofs,
but the two theorems that say that a restated formula has the same meaning.
-/

open DarkCorners

namespace LanderCalls

open Lander (Sig Phen landed deploying low sensor cutoff cited)

/-- A statement that is a formula with no ghost. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Temporal Sig) :=
  ⟨text, .atom (.formal (.ofLtl φ))⟩

/-! ## The restated formulas -/

/-- The lander does not leave the surface. -/
def staysLanded : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s landed = true))
    (.always (.action (atom% fun s => s landed = true))))

/-- The radar does not sense 40 m a second time: the event stays. -/
def lowStays : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s low = true))
    (.always (.action (atom% fun s => s low = true))))

/-- A value that stays to the next instant stays at each later instant. -/
theorem stays_iff (f : Nat → Bool) :
    (∀ n, f n = true → f (n + 1) = true) ↔ ∀ n, f n = true → ∀ k, f (n + k) = true := by
  constructor
  · intro h n hn k
    induction k with
    | zero => exact hn
    | succ k ih => exact h _ ih
  · exact fun h n hn => h n hn 1

/-- The restated formula has the meaning of the formula of the first
example. -/
theorem staysLanded_iff (t : Trace Sig) :
    t.satisfies staysLanded ↔ t.satisfies Lander.staysLanded := by
  unfold_ltl [staysLanded, Lander.staysLanded]
  exact (stays_iff (t · landed)).symm

/-- The restated formula has the meaning of the formula of the first
example. -/
theorem lowStays_iff (t : Trace Sig) :
    t.satisfies lowStays ↔ t.satisfies Lander.lowStays := by
  unfold_ltl [lowStays, Lander.lowStays]
  exact (stays_iff (t · low)).symm

/-! ## The design: when the engines are shut down -/

/-- When the sensor reports contact and the radar has sensed 40 m, the
engines are shut down at that moment or later. -/
def cutsLater : Ltl Sig :=
  .always (.implies (.action (atom% fun s => s sensor = true ∧ s low = true))
    (.eventually (.action (atom% fun s => s cutoff = true))))

/-! # The statements -/

/-- The lander, its legs and its radar: the statements of `Lander.Landing`.
`reads_only_on_contact` is in the naive development only.
`spurious_at_deploy` and `deploys_high` are in the reviewed development
only. -/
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
  | .contact_reads =>
      LanderCalls.stmt Lander.contactReads (Lander.Landing.stmt .contact_reads).text
  | .landed_is_low =>
      LanderCalls.stmt Lander.landedIsLow (Lander.Landing.stmt .landed_is_low).text
  | .stays_landed => LanderCalls.stmt staysLanded
      (cited "When the lander is on the surface, it is on the surface at each later moment."
        "Not from the report: an assumption of the example. The report does not discuss a lander that leaves the surface after contact.")
  | .low_stays => LanderCalls.stmt lowStays
      (cited "When the radar has sensed 40 m, it has sensed 40 m at each later moment."
        "JPL D-18709, p. 116: the enable flag 'is initially set at Disabled when the sequence begins and then is set to Enabled when the Radar senses 40 meters altitude'. The logic that the report describes does not clear it.")
  | .reads_only_on_contact =>
      LanderCalls.stmt Lander.readsOnlyOnContact (Lander.Landing.stmt .reads_only_on_contact).text
  | .spurious_at_deploy =>
      LanderCalls.stmt Lander.spuriousAtDeploy (Lander.Landing.stmt .spurious_at_deploy).text
  | .deploys_high =>
      LanderCalls.stmt Lander.deploysHigh (Lander.Landing.stmt .deploys_high).text

/-- The requirements of the mission: the statements of `Lander.Mission`. -/
inductive Mission where
  | no_early_cutoff
  | cutoff_after_landing
  deriving DecidableEq, Repr

instance : KeyName Mission := .ofRepr

instance : Fintype Mission :=
  ⟨{.no_early_cutoff, .cutoff_after_landing}, by intro k; cases k <;> decide⟩

def Mission.stmt : Table Mission (Stmt Sig (Temporal Sig))
  | .no_early_cutoff =>
      LanderCalls.stmt Lander.noEarlyCutoff (Lander.Mission.stmt .no_early_cutoff).text
  | .cutoff_after_landing => LanderCalls.stmt Lander.cutoffAfterLanding
      (cited "When the lander is on the surface, the descent engines are shut down at that moment or later."
        "JPL D-18709, p. 114: 'It is important to get the engine thrust terminated within 50 milliseconds after touchdown to avoid overturning the lander.' This statement is weaker: it has no time limit.")

/-- The designs for the engines. The latching design is `cuts_only_low`,
`waits_for_reading` and `cuts_later`. The filtering design is
`cuts_only_on_reading` and `cuts_later`. -/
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
  | .cuts_only_low =>
      LanderCalls.stmt Lander.cutsOnlyLow (Lander.Latch.stmt .cuts_only_low).text
  | .waits_for_reading =>
      LanderCalls.stmt Lander.waitsForReading (Lander.Latch.stmt .waits_for_reading).text
  | .cuts_only_on_reading =>
      LanderCalls.stmt Lander.cutsOnlyOnReading (Lander.Filter.stmt .cuts_only_on_reading).text
  | .cuts_later => LanderCalls.stmt cutsLater
      (cited "When the touchdown sensor reports contact and the radar has sensed 40 m, the engines are shut down at that moment or later."
        "JPL D-18709, p. 114: thrust must end 'within 50 milliseconds after touchdown'. This statement is weaker: it has no time limit. The first example says 'in that cycle'; here the software needs more than one moment.")

/-! # The table of the system level -/

abbrev K : Type := Landing ⊕ Mission ⊕ Design

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

abbrev stmts : Table K (Stmt Sig (Temporal Sig)) :=
  Landing.stmt ⊕ₜ Mission.stmt ⊕ₜ Design.stmt

/-- The context of the system level: the context diagram of the first
example, and the table. -/
abbrev ctx : Context Temporal where
  diagram := Lander.diagram
  K := K
  stmts := stmts

/-- Each statement of the system level passes the check: it has no `○`, and
no action of it reads the next state. Lean evaluates the check
(`native_decide`): the kernel does not calculate with the names in a stored
term. -/
theorem stutterFree : ∀ k : K, (stmts k).stutterFree = true := by
  native_decide

/-- The check refuses the two formulas of the first example that read the
next state. -/
theorem first_example_not_stutterFree :
    (LanderCalls.stmt Lander.staysLanded "").stutterFree = false ∧
      (LanderCalls.stmt Lander.lowStays "").stutterFree = false := by
  native_decide

/-! # The two developments -/

open Lander (controlMachine)

namespace Naive

/-- The problem: the lander (`W`), and the requirements of the mission
(`R`). The machine is the descent control. -/
def endToEnd : Problem ctx where
  name := "naive"
  machine := controlMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.reads_only_on_contact}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `endToEnd`: the latching design. -/
def design : Solution K where
  name := "naive"
  S := {↑Design.cuts_only_low, ↑Design.waits_for_reading, ↑Design.cuts_later}

end Naive

namespace Reviewed

/-- The problem after the review: `reads_only_on_contact` is out of `W`, and
two statements that agree with the test of the legs are in. -/
def endToEnd : Problem ctx where
  name := "reviewed"
  machine := controlMachine
  W := {↑Landing.contact_reads, ↑Landing.landed_is_low, ↑Landing.stays_landed,
    ↑Landing.low_stays, ↑Landing.spurious_at_deploy, ↑Landing.deploys_high}
  R := {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing}

/-- The specification of `endToEnd`: the filtering design. -/
def design : Solution K where
  name := "reviewed"
  S := {↑Design.cuts_only_on_reading, ↑Design.cuts_later}

end Reviewed

end LanderCalls
