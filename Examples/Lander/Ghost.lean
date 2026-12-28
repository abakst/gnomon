import DarkCorners.Trace
import DarkCorners.Alloy
import Examples.Lander.Model

/-!
# lander: statements with a ghost

A test of `Temporal`, over the signature of the lander. The ghost counts the
instants since the sensor last read contact. The statement `recentContact` uses
it: below 40 m, the sensor read contact within the last 3 instants.

No development uses these statements.
-/

open DarkCorners

namespace Lander.Ghost

/-! ## The ghost and the statement -/

/-- The number of instants since the sensor last read contact, up to 4. At the
first instant it is 4: there is no contact before. It looks at the state now, so
its value at an instant is about the instants before. -/
def sinceContact : GStep Sig Nat :=
  gstep% (init := 4) fun n s _ => if s sensor = true then 1 else min (n + 1) 4

/-- Below 40 m, the sensor reads contact now, or it did in the last 3
instants. -/
def recentBody : Ltl Sig Nat :=
  □ atom% fun n s => s low = true → s sensor = true ∨ n ≤ 3

def recentContact : Temporal Sig :=
  .ghosted sinceContact recentBody

/-! ## Its scope

The scope has the phenomena that the update and the body read. The ghost adds
nothing to it. -/

example : recentContact.scope = {sensor, low} := by decide
example : landed ∉ recentContact.scope := by decide

/-- The statement does not look at `cutoff`. -/
example (t t' : Trace Sig) (h : Trace.agree {sensor, low} t t') :
    recentContact.holds t ↔ recentContact.holds t' :=
  recentContact.depends t t' (Trace.agree_mono (by decide) h)

/-! ## Its truth on traces -/

/-- The radar has sensed 40 m, and the sensor reads contact at each instant that
is a multiple of `k`. -/
def blink (k : Nat) : Trace Sig := fun n p =>
  match p with
  | low => true
  | sensor => n % k == 0
  | landed | deploying | cutoff => false

/-- What the ghost is on `blink 3` after the first instant. -/
theorem blink_ghost (n : Nat) : ghist sinceContact (blink 3) (n + 1) = n % 3 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ghist_succ, ih]
    simp only [sinceContact, blink, beq_iff_eq]
    split <;> omega

/-- With contact at each third instant, the statement is true. -/
theorem recentContact_blink : recentContact.holds (blink 3) := by
  unfold_ltl [recentContact, recentBody]
  rintro (_ | n) -
  · exact .inl rfl
  · rw [blink_ghost]
    omega

/-- With contact at each fifth instant, it is false: at instant 4, the last
contact is 4 instants before. -/
theorem recentContact_blink_five : ¬ recentContact.holds (blink 5) := by
  unfold_ltl [recentContact, recentBody]
  intro h
  exact absurd (h 4 rfl) (by decide)

/-! ## The other forms of a formula

In a formula with a ghost, an action can read two states, and an action need not
read the ghost. -/

/-- After the first instant, the ghost is at least 1: `unfold_ltl` unfolds
the history at `n + 1`. -/
example (t : Trace Sig) : (Temporal.ghosted sinceContact
    (○ atom% fun n _ => 1 ≤ n)).holds t := by
  unfold_ltl [sinceContact]
  split <;> omega

example : Ltl Sig Nat :=
  .weakUntil (action% fun n s s' => s sensor = true → s' sensor = true ∨ n = 0)
    (atom% fun s => s landed = true)

/-- A body reads the *next* ghost with `○`: the ghost moves with the trace. The
update gives this statement: after an instant with contact, the ghost is 1. -/
theorem next_ghost (t : Trace Sig) : (Temporal.ghosted sinceContact
    (□ (.implies (atom% fun s => s sensor = true)
      (○ atom% fun n _ => n = 1)))).holds t := by
  unfold_ltl [sinceContact]
  intro n h
  simp [h]

/-- An action under `○` reads only the next ghost. To compare the ghost now with
the next ghost in one action, calculate the next one with the update: with no
contact now, the ghost does not become smaller. -/
theorem next_ghost_compare (t : Trace Sig) : (Temporal.ghosted sinceContact
    (□ action% fun n s s' =>
      n ≤ 4 ∧ (s sensor = false → n ≤ sinceContact.next n s s'))).holds t := by
  have le : ∀ n, ghist sinceContact t n ≤ 4 := by
    rintro (_ | n)
    · exact Nat.le_refl 4
    · simp only [ghist_succ, sinceContact]
      split <;> omega
  unfold_ltl []
  intro n
  refine ⟨le n, fun h => ?_⟩
  have := le n
  generalize ghist sinceContact t n = g at this
  simp only [h, Bool.false_eq_true, ite_false]
  omega

/-- `atom%` also takes the name of a relation. -/
def lowRel (s : State Sig) : Prop := s low = true
def lowGhostRel (n : Nat) (s : State Sig) : Prop := s low = true ∧ n = 2

example : (atom% lowRel : Action Sig).scope = {low} := by decide
example : (atom% lowGhostRel : Action Sig Nat).scope = {low} := by decide

/-- A ghost with fields, and an update that is a definition. The definition
reads no trace: it gets the values of the phenomena. -/
structure Watch where
  idle : Nat := 0
  seen : Bool := false
  deriving DecidableEq

def Watch.next (limit : Nat) (w : Watch) (contact : Bool) : Watch :=
  ⟨if contact then 0 else min (w.idle + 1) limit, w.seen || contact⟩

def watch (limit : Nat) : GStep Sig Watch :=
  gstep% (init := {}) fun w s _ => w.next limit (s sensor)

def seenBeforeCutoff (limit : Nat) : Temporal Sig :=
  .ghosted (watch limit)
    (□ atom% fun w s => s cutoff = true → w.seen = true ∧ w.idle ≤ limit)

example : (seenBeforeCutoff 3).scope = {sensor, cutoff} := by decide

/-! ## Ghosts that statements share

Three ghosts, each with its own update. `contactsTold` reads all of them, and
`contactsSeen` reads two. The two statements share `contacts` and `seenContact`,
and `contactsSeen` does not get the scope of `cutoffSeen`. -/

/-- The number of instants with contact, before now, up to 3. -/
def contacts : GStep Sig Nat :=
  gstep% (init := 0) fun n s _ => if s sensor = true then min (n + 1) 3 else n

/-- There was contact before now. -/
def seenContact : GStep Sig Bool :=
  gstep% (init := false) fun b s _ => b || s sensor

/-- The engines were shut down before now. -/
def cutoffSeen : GStep Sig Bool :=
  gstep% (init := false) fun b s _ => b || s cutoff

def contactsTold : Temporal Sig :=
  .ghosted (contacts.prod (cutoffSeen.prod seenContact))
    (□ atom% fun ⟨n, c, b⟩ _ => c = true → b = true ∧ 1 ≤ n)

def contactsSeen : Temporal Sig :=
  .ghosted (contacts.prod seenContact)
    (□ atom% fun g _ => g.2 = true ↔ 1 ≤ g.1)

example : contactsTold.scope = {sensor, cutoff} := by decide
example : contactsSeen.scope = {sensor} := by decide

/-- `contacts` has one history in the two products. -/
example (t : Trace Sig) (n : Nat) :
    (ghist (contacts.prod (cutoffSeen.prod seenContact)) t n).1 =
      (ghist (contacts.prod seenContact) t n).1 := by
  simp only [ghist_prod]

/-- `unfold_ltl` gives the history of each part. -/
theorem contactsSeen_holds (t : Trace Sig) : contactsSeen.holds t := by
  unfold_ltl [contactsSeen]
  intro n
  induction n with
  | zero => simp [ghist_zero, seenContact, contacts]
  | succ n ih =>
    rw [ghist_succ, ghist_succ]
    generalize ghist seenContact t n = b at ih ⊢
    generalize ghist contacts t n = k at ih ⊢
    simp only [seenContact, contacts]
    cases b <;> cases t n sensor <;> simp at ih ⊢ <;> omega

/-! ## A statement with no ghost -/

example (t : Trace Sig) : (Temporal.ofLtl noEarlyCutoff).holds t ↔ t.satisfies noEarlyCutoff :=
  Iff.rfl

example : (Temporal.ofLtl noEarlyCutoff).scope = noEarlyCutoff.scope := rfl

/-! ## In a context

Statements with a ghost can be in a table with other statements, and a context
can have them: `Context` needs the instances of `Temporal` for a scope, a
meaning and a substitution. -/

inductive Key where
  | recent_contact
  | seen_before_cutoff
  | no_early_cutoff
  | contacts_told
  | contacts_seen
  deriving DecidableEq, Repr, Fintype

def table : Table Key (Stmt Sig (Temporal Sig))
  | .recent_contact => ⟨"contact is recent", .atom (.formal recentContact)⟩
  | .seen_before_cutoff => ⟨"contact before cutoff", .atom (.formal (seenBeforeCutoff 3))⟩
  | .no_early_cutoff => ⟨"no early cutoff", .atom (.formal (.ofLtl noEarlyCutoff))⟩
  | .contacts_told => ⟨"contact before shutdown", .atom (.formal contactsTold)⟩
  | .contacts_seen => ⟨"contacts are counted", .atom (.formal contactsSeen)⟩


abbrev ctx : Context Temporal where
  diagram := diagram
  K := Key
  stmts := table

/-! ## The printed form -/

/--
info: where $ghosts starts 4, then if legs.sensor then 1 else min ($ghosts + 1) 4
□ (radar.low → legs.sensor ∨ $ghosts ≤ 3)
-/
#guard_msgs in #eval IO.println (Report.pretty recentContact)

/--
info: where $ghosts starts { idle := 0, seen := false },
  then Watch.next limit $ghosts legs.sensor
□ (control.cutoff → $ghosts.seen ∧ $ghosts.idle ≤ limit)
-/
#guard_msgs in #eval IO.println (Report.pretty (seenBeforeCutoff 3))

-- The report shows the content of each definition that the formula names.
/--
info: with the definitions
  Watch.next limit w contact :=
    { idle := if contact then 0 else min (w.idle + 1) limit, seen := w.seen ∨ contact }
-/
#guard_msgs in #eval IO.println ("\n".intercalate
  (Report.definitionBlock (Report.definitionTexts (seenBeforeCutoff 3))))

/--
info: where $ghosts starts ⟨0, false⟩,
  then ⟨if legs.sensor then min ($ghosts.fst + 1) 3 else $ghosts.fst,
   $ghosts.snd || legs.sensor⟩
□ ($ghosts.snd ↔ 1 ≤ $ghosts.fst)
-/
#guard_msgs in #eval IO.println (Report.pretty contactsSeen)

/-- info: □ (control.cutoff → body.landed) -/
#guard_msgs in #eval IO.println (Report.pretty (Temporal.ofLtl noEarlyCutoff))

/-! ## In Alloy

The ghost is a signature with `var` fields. Its facts have the first value and
the update, with each definition replaced by its content and each parameter by
its value. -/

instance : Alloy.Typed Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩

/-- The lines of the module that are about the ghosts and the statement. -/
def alloyLines : List String :=
  match Alloy.statements table "ghosts" {.seen_before_cutoff} with
  | .ok text => (text.splitOn "\n").filter fun l => (l.splitOn "Ghost_").length > 1
  | .error e => [e]

/--
info: one sig Ghost_seen_before_cutoff {
  Ghost_seen_before_cutoff.idle = 0
  Ghost_seen_before_cutoff.seen = False
  always (Ghost_seen_before_cutoff.idle' = ((World.legs_sensor = True) implies 0 else ((plus[Ghost_seen_before_cutoff.idle, 1] <= 3) implies plus[Ghost_seen_before_cutoff.idle, 1] else 3)))
  always (Ghost_seen_before_cutoff.seen' = (((Ghost_seen_before_cutoff.seen = True) or (World.legs_sensor = True)) implies True else False))
  always (Ghost_seen_before_cutoff.idle >= 0)
  (always ((World.control_cutoff = True) implies ((Ghost_seen_before_cutoff.seen = True) and (Ghost_seen_before_cutoff.idle <= 3))))
-/
#guard_msgs in #eval IO.println ("\n".intercalate alloyLines)

/-- The signatures of the ghosts of two statements that share two parts: three,
not five. -/
def sharedSignatures : List String :=
  match Alloy.statements table "ghosts" {.contacts_told, .contacts_seen} with
  | .ok text => (text.splitOn "\n").filter fun l =>
      l.startsWith "one sig Ghost_" || l.startsWith "// The statements that use it"
  | .error e => [e]

/--
info: // The statements that use it: contacts_told, contacts_seen.
one sig Ghost_contacts_told {
one sig Ghost_contacts_told_2 {
// The statements that use it: contacts_told, contacts_seen.
one sig Ghost_contacts_told_3 {
-/
#guard_msgs in #eval IO.println ("\n".intercalate sharedSignatures)

end Lander.Ghost
