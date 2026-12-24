import DarkCorners.Problems
import DarkCorners.Trace
import DarkCorners.Report
import Examples.LanderCalls.Model

/-!
# lander with steps: the system level

The third version of the Lander example. Read `Examples/Lander` and
`Examples/LanderCalls` first: the mission, the report of the review board,
and the simplifications are the same.

This version uses the game form of "consistent"
(`DarkCorners.Trace.GameNotion`). One step of a trace is one move of one
side: the machine or its environment. So the architecture level
(`Architecture.lean`) can have the value that a call returns as a phenomenon
that the drivers control.

The system level is that of `Examples/LanderCalls`, with two changes.

1. **The descent control has a phenomenon `period`.** Its value changes when
   a period of the control cycle ends: a tick. The lander, the legs and the
   radar do not read it. It is in the context as a unit: `slow_descent` says
   "not in one period". The length of the period is a requirement of the
   system (JPL D-18709, p. 118: 'sampled at 100-Hz rate'), not a decision
   of the architecture level.
2. **The domain knowledge has two more statements** (`World`).
   - `slow_descent`: a requirement on a part of the system that this example
     does not specify. Whatever deploys the legs must do it early: the
     lander is not at 40 m in the control period of the deployment. The
     statement limits only `deploying` and `low`, which the legs and the
     radar control. It does not limit the descent control.

     In `Examples/LanderCalls` a rule introduces this statement at the
     architecture level. There the proof selects the ticks after it sees the
     behavior of the world: it puts a tick where the radar first senses
     40 m. In the game form the clock selects each tick from what it saw
     before, and the legs and the radar can make their steps before the
     clock makes one. So no strategy of the clock makes the statement true,
     and no rule can introduce it. It is knowledge about the world, and it
     is in the first `W`.

     One consequence: the descent control makes the ticks. If it made no
     tick after a deployment, the statement would say that the radar never
     senses 40 m. "The clock does not stop" is a statement of the
     architecture level (`Clock.clock_runs`).
   - `engines_run`: the first state. In the game the environment selects the
     first state, so no strategy of the machine can make a statement about
     the first state true. (Abadi and Lamport, "Composing Specifications",
     1993, section 4.3: the initial condition is a part of the assumption
     about the environment.)

This file has the definitions that a reviewer must read. It has no proofs.
-/

open DarkCorners

namespace LanderSteps

open Lander (BodyPhen LegsPhen RadarPhen cited)

/-! ## Phenomena -/

/-- The domains: those of `Examples/Lander`. -/
abbrev Dom : Type := Lander.Dom

inductive ControlPhen where
  | cutoff
  | period
  deriving DecidableEq, Repr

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
  | .body, p => Lander.phenName .body p
  | .legs, p => Lander.phenName .legs p
  | .radar, p => Lander.phenName .radar p
  | .control, .cutoff => "cutoff"
  | .control, .period => "period"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .body, p => Lander.phenDesignation .body p
  | .legs, p => Lander.phenDesignation .legs p
  | .radar, p => Lander.phenDesignation .radar p
  | .control, .cutoff => ⟨"the descent engines are shut down"⟩
  | .control, .period => ⟨"the period of the control cycle: the value changes when a period ends (a tick). It is the unit of slow_descent"⟩

/-- The signature of each domain. Each phenomenon is a Boolean. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := fun _ => Bool
    designation := phenDesignation d }

/-- The context diagram: that of `Examples/Lander`, and `period`. The legs
and the radar are on the interface of `period` only because
`World.slow_descent` uses the period as its unit. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.legs, .control}, phenomena := {⟨.legs, .sensor⟩} },
    { domains := {.radar, .control}, phenomena := {⟨.radar, .low⟩} },
    { domains := {.control, .body}, phenomena := {⟨.control, .cutoff⟩} },
    { domains := {.control, .legs, .radar}, phenomena := {⟨.control, .period⟩} }]

abbrev Sig : Signature := diagram.signature

abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev landed : Phen := ⟨.body, .landed⟩
@[match_pattern] abbrev deploying : Phen := ⟨.legs, .deploying⟩
@[match_pattern] abbrev low : Phen := ⟨.radar, .low⟩
@[match_pattern] abbrev sensor : Phen := ⟨.legs, .sensor⟩
@[match_pattern] abbrev cutoff : Phen := ⟨.control, .cutoff⟩
@[match_pattern] abbrev period : Phen := ⟨.control, .period⟩

/-- The diagram of `Examples/Lander` in this diagram: the same domains, and
one more phenomenon. -/
abbrev fromCallsDiagram : ContextDiagram.Refinement Lander.diagram diagram where
  parent := id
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

/-! ## The new statements -/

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

/-- A requirement on the deployment of the legs, and the first moment. A
person who knows the descent reviews these statements. -/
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

/-! # The table of the system level -/

/-- The keys: those of `Examples/LanderCalls`, and those of the new
statements. -/
abbrev K : Type := LanderCalls.K ⊕ World

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

/-- The statements of `Examples/LanderCalls` after substitution, and the new
statements. -/
abbrev stmts : Table K (Stmt Sig (Temporal Sig)) :=
  (Stmt.subst (F := Temporal) fromCallsDiagram.hom ∘ LanderCalls.stmts) ⊕ₜ World.stmt

/-- The context of the system level. -/
abbrev ctx : Context Temporal where
  diagram := diagram
  K := K
  stmts := stmts

/-- This context has each phenomenon and each statement of the system level
of `Examples/LanderCalls`. -/
abbrev fromCalls : Context.Refinement LanderCalls.ctx ctx where
  diagram := fromCallsDiagram

/-- Each statement of the system level passes the check: it has no `○`, and
no action of it reads the next state. -/
theorem stutterFree : ∀ k : K, (stmts k).stutterFree = true := by
  decide

/-! # The problem -/

open LanderCalls (Landing Mission Design)

/-- The machine: the descent control. -/
abbrev controlMachine : Finset Dom := {.control}

/-- The problem, after the review: the lander (`W`), and the requirements of
the mission (`R`). -/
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

/-- The problem is that of `Examples/LanderCalls`, with the two new
statements. -/
theorem endToEnd_W : endToEnd.W =
    LanderCalls.Reviewed.endToEnd.W.map fromCalls.key ∪
      {↑World.slow_descent, ↑World.engines_run} := by
  decide

end LanderSteps
