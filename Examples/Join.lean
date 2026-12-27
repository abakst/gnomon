module

public import DarkCorners.Evidence
public import DarkCorners.Trace
public import DarkCorners.ContractVerifier

/-!
# join: a test of the rule

A panel has two lamps, `a` and `b`. The panel controls them, and the user sees
them. The requirement: the two lamps are on at each instant.

The file has two uses of `Rule.join`.

1. **`development`**: one part for each lamp. Each obligation has a proof, and
   `sound` is the end-to-end claim.
2. **`Clash`**: two parts for lamp `a`. One part says "on", the other says
   "off". Each part has a solution. Obligation 1 of the rule (adequacy) is
   true, because no behavior satisfies the two designed behaviors together.
   Obligation 2 (relative consistency of the union) is false
   (`Clash.not_consistent`). Without obligation 2, the rule gives a solution
   that no machine can satisfy.
-/

@[expose] public section

open DarkCorners

namespace JoinExample

inductive Dom where
  | user
  | panel
  deriving DecidableEq, Repr, Fintype


inductive Lamp where
  | a
  | b
  deriving DecidableEq, Repr, Fintype

abbrev PhenOf : Dom → Type
  | .user => Empty
  | .panel => Lamp

instance : (d : Dom) → Fintype (PhenOf d)
  | .user => inferInstanceAs (Fintype Empty)
  | .panel => inferInstanceAs (Fintype Lamp)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .user => inferInstanceAs (DecidableEq Empty)
  | .panel => inferInstanceAs (DecidableEq Lamp)

def phenName : (d : Dom) → PhenOf d → String
  | .panel, .a => "a"
  | .panel, .b => "b"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .panel, .a => ⟨"lamp a is on"⟩
  | .panel, .b => ⟨"lamp b is on"⟩

abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := fun _ => Bool
    designation := phenDesignation d }

/-- The user sees the two lamps. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.user, .panel}, phenomena := {⟨.panel, .a⟩, ⟨.panel, .b⟩} }]

abbrev Sig : Signature := diagram.signature
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev a : Phen := ⟨.panel, .a⟩
@[match_pattern] abbrev b : Phen := ⟨.panel, .b⟩

def aOn : Ltl Sig := .always (.action (atom% fun s => s a = true))
def bOn : Ltl Sig := .always (.action (atom% fun s => s b = true))
def aOff : Ltl Sig := .always (.action (atom% fun s => s a = false))
def bothOn : Ltl Sig := .always (.action (atom% fun s => s a = true ∧ s b = true))

inductive K where
  | a_on
  | b_on
  | a_off
  | both_on
  deriving DecidableEq, Repr


def stmts : Table K (Stmt Sig (Ltl Sig))
  | .a_on => ⟨"Lamp a is on at each instant.", .atom (.formal aOn)⟩
  | .b_on => ⟨"Lamp b is on at each instant.", .atom (.formal bOn)⟩
  | .a_off => ⟨"Lamp a is off at each instant.", .atom (.formal aOff)⟩
  | .both_on => ⟨"The two lamps are on at each instant.", .atom (.formal bothOn)⟩

abbrev ctx : Context Ltl where
  diagram := diagram
  K := K
  stmts := stmts

abbrev machine : Finset Dom := {.panel}

/-- The goal: the two lamps are on. There is no domain knowledge. -/
def goal : Problem ctx where
  name := "panel"
  machine := machine
  W := ∅
  R := {K.both_on}

/-- The part for lamp `a`. -/
def partA : Problem ctx where
  name := "lamp_a"
  machine := machine
  W := ∅
  R := {K.a_on}

/-- The part for lamp `b`. -/
def partB : Problem ctx where
  name := "lamp_b"
  machine := machine
  W := ∅
  R := {K.b_on}

abbrev M := Structure Sig (Trace Sig)

local macro "unfold_join" : tactic => `(tactic|
  unfold_ltl [goal, partA, partB, Problem.designed, Solution.union,
    Fin.both, Matrix.cons_val_zero, Matrix.cons_val_one,
    holds_biUnion, Fin.forall_fin_two,
    holds_union, holds_insert, holds_singleton, holds_empty, true_and, and_true,
    stmts, aOn, bOn, aOff, bothOn] at *)

/-- A trace with the given value of each lamp at each instant. -/
def lamps (va vb : Bool) : Trace Sig := fun _ p =>
  match p with
  | a => va
  | b => vb

/-- The machine can make a list of statements true, if the trace `t` satisfies
them: the problems of this file have no domain knowledge, and the environment
controls no phenomenon. -/
theorem consistent_of_trace {P : Problem ctx} (hW : P.W = ∅) (hm : P.machine = machine)
    {S : Solution K} (t : Trace Sig)
    (i : Interpretation Sig (Trace Sig)) (h : Holds (⟨i, t⟩ : M) stmts S.S) :
    S.RelativelyConsistentAt P i := by
  intro b _
  refine ⟨⟨t, ?_, h⟩, fun b' _ _ => ⟨b', (Behavior.equiv _).refl _, ?_⟩⟩
  · intro n p hp
    obtain ⟨d, q⟩ := p
    cases d
    · exact q.elim
    · have h := (Finset.mem_filter.mp hp).2
      unfold Problem.phenomenonClass at h
      rw [hm] at h
      cases q <;> exact absurd h (by decide)
  · rw [hW]
    exact (holds_empty _ _).mpr trivial

/-! ## The join of the two lamps -/

/-- The evidence for a claim: a proof in Lean at each interpretation. -/
abbrev J (Γ : Context Ltl) : Justification (Claim Trace Γ) :=
  fun c => ByProof (Γ.Interp Trace) c

theorem goal_nonVacuous : goal.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩, lamps false false⟩, ?_, ?_⟩
  · unfold_join
  · unfold_join
    intro h
    exact absurd (h 0).1 (by decide)

theorem partA_nonVacuous : partA.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩, lamps false false⟩, ?_, ?_⟩
  · unfold_join
  · unfold_join
    intro h
    exact absurd (h 0) (by decide)

theorem partB_nonVacuous : partB.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩, lamps false false⟩, ?_, ?_⟩
  · unfold_join
  · unfold_join
    intro h
    exact absurd (h 0) (by decide)

/-- The two parts. -/
abbrev parts : Fin 2 → Problem ctx := ![partA, partB]

/-- Each part is an open problem. -/
def open_ : ∀ j, Development (.relative Trace) (parts j) :=
  Fin.both (.leaf partA partA_nonVacuous) (.leaf partB partB_nonVacuous)

/-- The development: `goal` is the join of the two parts. -/
def development : Development (.relative Trace) goal :=
  .join goal parts "panel" open_

/-- The specification of each part is its designed behavior. -/
def solutions : development.Solutions :=
  Fin.both (α := fun j => (open_ j).Solutions)
    (⟨"lamp_a", {K.a_on}⟩ : Solution K) (⟨"lamp_b", {K.b_on}⟩ : Solution K)

/-- The combined specification. -/
abbrev specification : Solution K :=
  Solution.union "panel" fun j => (open_ j).solution (solutions j)

private theorem specification_S : specification.S = {K.a_on, K.b_on} := by decide

/-- Obligation 1: the designed behaviors of the two parts give the
requirement. -/
theorem designed_adequate :
    (Problem.designed "panel" parts).Adequate (B := Trace Sig) goal := by
  intro i r hr t h
  have hr' : r = K.both_on := by simpa [goal, Keys.mem_singleton] using hr
  subst hr'
  unfold_join
  exact fun n => ⟨h.1 n, h.2 n⟩

/-- Obligation 2: the machine can satisfy the two specifications together. -/
theorem union_consistent (i : Interpretation Sig (Trace Sig)) :
    specification.RelativelyConsistentAt goal i := by
  refine consistent_of_trace rfl rfl (lamps true true) i ?_
  rw [specification_S]
  unfold_join
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- A part with its designed behavior as specification: adequate. -/
theorem self_adequate {P : Problem ctx} {S : Solution K} (h : P.R ⊆ S.S) :
    S.Adequate (B := Trace Sig) P :=
  fun _ r hr _ hm => ((holds_union _ _ _ _).mp hm).2 r (h hr)

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.join
    (ByProof.ofAdequate designed_adequate)
    (.ofRelativelyConsistent union_consistent)
    (Fin.both (α := fun j => (open_ j).Evidence J (solutions j))
      (Development.Evidence.leaf (P := partA) (S := ⟨"lamp_a", {K.a_on}⟩)
        (ByProof.ofAdequate (self_adequate (by decide)))
        (.ofRelativelyConsistent fun i =>
          consistent_of_trace rfl rfl (lamps true true) i (by unfold_join; exact fun _ => rfl)))
      (Development.Evidence.leaf (P := partB) (S := ⟨"lamp_b", {K.b_on}⟩)
        (ByProof.ofAdequate (self_adequate (by decide)))
        (.ofRelativelyConsistent fun i =>
          consistent_of_trace rfl rfl (lamps true true) i (by unfold_join; exact fun _ => rfl))))

/-- The development with its evidence. No program implements the
specification: it stays a hypothesis of `sound`. -/
def completed : CompletedDevelopment (.relative Trace) (Claim Trace) J VerifierCertificate goal where
  nonvacuous := goal_nonVacuous
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .one []
  consistent := CompletedDevelopment.consistent_one rfl
    ⟨⟨fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩, lamps true true⟩, nofun,
      Holds.mono (ks₂ := {K.a_on, K.b_on}) (by decide)
        (by unfold_join; exact ⟨fun _ => rfl, fun _ => rfl⟩)⟩

theorem completed_unimplemented : completed.unimplemented = Groups.one {K.a_on, K.b_on} := by
  rfl

/-- **The end-to-end claim.** A behavior that satisfies the two
specifications satisfies the requirement. -/
theorem sound (m : M) (hS : Holds m stmts {K.a_on, K.b_on}) : Holds m stmts goal.R :=
  completed.sound_one rfl m nofun nofun ((holds_empty _ _).mpr trivial)
    ((holds_union _ _ _ _).mpr ⟨(holds_empty _ _).mpr trivial, hS⟩)

/-- info: 'JoinExample.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sound

/-! ## Why the rule has obligation 2

Two parts for lamp `a`: "on" and "off". -/

namespace Clash

/-- The part that wants lamp `a` off. -/
def partOff : Problem ctx where
  name := "lamp_a_off"
  machine := machine
  W := ∅
  R := {K.a_off}

abbrev parts : Fin 2 → Problem ctx := ![partA, partOff]

/-- The specification of each part is its designed behavior. -/
abbrev S : Fin 2 → Solution K := ![⟨"lamp_a", {K.a_on}⟩, ⟨"lamp_a_off", {K.a_off}⟩]

/-- Each part has a solution: its specification is in scope, adequate and
relatively consistent. -/
theorem parts_solved (i : Interpretation Sig (Trace Sig)) : ∀ j, (S j).SolvesAt (.relative Trace) (parts j) i := by
  refine Fin.both ?_ ?_
  · exact ⟨by decide, self_adequate (by decide) i,
      (ConsistencyNotion.relative_checkAt (parts 0) (S 0) i).mpr
        (consistent_of_trace rfl rfl (lamps true true) i
          (by
            change Holds _ stmts {K.a_on}
            unfold_join
            exact fun _ => rfl))⟩
  · exact ⟨by decide, self_adequate (by decide) i,
      (ConsistencyNotion.relative_checkAt (parts 1) (S 1) i).mpr
        (consistent_of_trace rfl rfl (lamps false true) i
          (by
            change Holds _ stmts {K.a_off}
            unfold_join
            exact fun _ => rfl))⟩

/-- Obligation 1 is true: no behavior satisfies the two designed behaviors
together, so they give each requirement. -/
theorem designed_adequate : (Problem.designed "clash" parts).Adequate (B := Trace Sig) goal := by
  intro i r _ t h
  have h' : Holds (⟨i, t⟩ : M) stmts {K.a_on, K.a_off} :=
    ((holds_union _ _ _ _).mp h).2.mono (by decide)
  unfold_join
  exact absurd ((h'.1 0).symm.trans (h'.2 0)) (by decide)

/-- Obligation 2 is false: the machine cannot satisfy the union of the
specifications. -/
private theorem not_consistent (i : Interpretation Sig (Trace Sig)) :
    ¬ (Solution.union "clash" S).RelativelyConsistentAt goal i := by
  intro h
  obtain ⟨⟨t, _, ht⟩, _⟩ := h (lamps true true) ((holds_empty _ _).mpr trivial)
  have h' : Holds (⟨i, t⟩ : M) stmts {K.a_on, K.a_off} := ht.mono (by decide)
  unfold_join
  exact absurd ((h'.1 0).symm.trans (h'.2 0)) (by decide)

/-- The union of the specifications does not solve the goal. The parts and
obligation 1 do not give a solution: the rule needs obligation 2. -/
theorem not_solved (i : Interpretation Sig (Trace Sig)) :
    ¬ (Solution.union "clash" S).SolvesAt (.relative Trace) goal i :=
  fun h => not_consistent i ((ConsistencyNotion.relative_checkAt goal _ i).mp h.2.2)

end Clash

end JoinExample
