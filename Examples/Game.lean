import DarkCorners.Trace
import DarkCorners.Trace.GameNotion
import DarkCorners.Problems

/-!
# Two notions of "consistent": where they differ

A machine controls `out`. Its environment, the world, controls `inp`. Each
side sees the phenomenon of the other.

The file has two problems. Each has a specification, and the two notions give
two answers.

1. **`Echo`: the environment answers the machine.** The domain knowledge:
   `inp` changes only to the value of `out`. The specification: `out` does
   not change. A machine that does nothing satisfies it.

   - Relative consistency is false (`Echo.not_relative`). It compares the
     specification with each behavior of `inp` that the domain knowledge
     permits. One such behavior echoes `true` and then `false`. This behavior
     is possible only if `out` changes.
   - The game form is true (`Echo.game`). The environment answers the
     machine of the specification, not another machine.

   So the specification solves the problem for the game form (`Echo.solves`),
   and not for relative consistency (`Echo.not_solves_relative`).

2. **`Predict`: the specification needs the future.** No domain knowledge.
   The specification: `out` is equal to the next value of `inp`.

   - Relative consistency is true (`Predict.relative`). For each behavior of
     `inp`, a behavior of `out` satisfies the specification.
   - The game form is false (`Predict.not_game`). The machine does not know
     the next value of `inp`: after each move of the machine, the
     environment can select the other value.
-/

open DarkCorners

namespace GameExample

inductive Dom where
  | machine
  | world
  deriving DecidableEq, Repr, Fintype


/-- Each domain has one phenomenon, with a truth value. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := Unit
    phenomenonName := fun _ => match d with
      | .machine => "out"
      | .world => "inp"
    denotation := fun _ => Bool
    designation := fun _ => match d with
      | .machine => ⟨"the output of the machine"⟩
      | .world => ⟨"the input from the world"⟩ }

/-- Each side sees the phenomenon of the other. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.machine, .world}, phenomena := {⟨.machine, ()⟩, ⟨.world, ()⟩} }]

abbrev Sig : Signature := diagram.signature
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev out : Phen := ⟨.machine, ()⟩
@[match_pattern] abbrev inp : Phen := ⟨.world, ()⟩

/-- `inp` changes only to the value of `out`. -/
def echoes : Ltl Sig :=
  .always (.action (action% fun s s' => s' inp = s inp ∨ s' inp = s out))

/-- `out` does not change. -/
def steady : Ltl Sig :=
  .always (.action (action% fun s s' => s' out = s out))

/-- `out` is equal to the next value of `inp`. -/
def predicts : Ltl Sig :=
  .always (.action (action% fun s s' => s out = s' inp))

inductive K where
  | echoes
  | steady
  | predicts
  deriving DecidableEq, Repr


def stmts : Table K (Stmt Sig (Ltl Sig))
  | .echoes => ⟨"The input changes only to the value of the output.", .atom (.formal echoes)⟩
  | .steady => ⟨"The output does not change.", .atom (.formal steady)⟩
  | .predicts => ⟨"The output is equal to the next value of the input.",
      .atom (.formal predicts)⟩

abbrev ctx : Context Ltl where
  diagram := diagram
  K := K
  stmts := stmts

abbrev machine : Finset Dom := {.machine}

abbrev M := Structure Sig (Trace Sig)

local macro "unfold_game" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, holds_empty, true_and, and_true,
    stmts, echoes, steady, predicts] at *)

/-- The trace with the given values at each instant. -/
def trace (o i : Nat → Bool) : Trace Sig := fun n p =>
  match p with
  | out => o n
  | inp => i n

/-! ## The environment answers the machine -/

namespace Echo

def problem : Problem ctx where
  name := "echo"
  machine := machine
  W := {K.echoes}
  R := {K.steady}

def spec : Solution K := ⟨"steady", {K.steady}⟩

theorem spec_scope : spec.ScopeOK problem := by decide

/-- The meaning of the domain knowledge. -/
theorem knowledge_iff (i : Interpretation Sig (Trace Sig)) (t : Trace Sig) :
    t ∈ problem.knowledge i ↔ ∀ n, t (n + 1) inp = t n inp ∨ t (n + 1) inp = t n out := by
  show Holds (⟨i, t⟩ : M) stmts {K.echoes} ↔ _
  unfold_game

/-- The meaning of the specification. -/
theorem traces_iff (i : Interpretation Sig (Trace Sig)) (t : Trace Sig) :
    t ∈ spec.traces (Γ := ctx) i ↔ ∀ n, t (n + 1) out = t n out := by
  show Holds (⟨i, t⟩ : M) stmts {K.steady} ↔ _
  unfold_game

/-- A behavior that the domain knowledge permits: `out` is `true` and then
`false`, and `inp` echoes the two values. -/
def twoEchoes : Trace Sig :=
  trace (fun n => decide (n ≤ 1)) (fun n => decide (n = 2 ∨ n = 3))

/-- The same behavior of `inp`, with an `out` that does not change. -/
def noChange : Trace Sig :=
  trace (fun _ => true) (fun n => decide (n = 2 ∨ n = 3))

/-- Relative consistency is false. The environment can echo two values. No
machine with the specification gives two values. -/
theorem not_relative (i : Interpretation Sig (Trace Sig)) :
    ¬ spec.RelativelyConsistentAt problem i := by
  intro h
  have hW : twoEchoes ∈ problem.knowledge i := by
    rw [knowledge_iff]
    intro n
    rcases n with _ | _ | _ | _ | n <;> simp [twoEchoes, trace]
  obtain ⟨t, ht, hWt⟩ := (h twoEchoes hW).2 noChange
    (by
      intro n p hp
      obtain ⟨d, ⟨⟩⟩ := p
      cases d
      · exact absurd hp (by decide)
      · rfl)
    ((traces_iff i noChange).mpr (fun _ => rfl))
  -- The machine sees each phenomenon of the environment: `t` is `noChange`.
  have e : t = noChange := by
    funext n p
    refine (ht n p ?_).symm
    obtain ⟨d, ⟨⟩⟩ := p
    cases d <;> decide
  subst e
  have := ((knowledge_iff i noChange).mp hWt) 3
  simp [noChange, trace] at this

/-- The game form is true. The machine does not move. The domain knowledge
constrains only the steps of the environment. -/
theorem game (i : Interpretation Sig (Trace Sig)) : spec.GameConsistentAt problem i := by
  have hout : out ∈ problem.machinePlayer.controls := by
    show problem.phenomenonClass out ∈ machineControls
    decide
  have hinp : inp ∈ problem.envPlayer.controls := by
    show problem.phenomenonClass inp ∈ envControls
    decide
  have sees : ∀ p : Phen, p ∈ problem.envPlayer.sees := by
    intro p
    show problem.phenomenonClass p ∈ envReads
    obtain ⟨d, ⟨⟩⟩ := p
    cases d <;> decide
  -- The domain knowledge as a property of each step.
  let a : State Sig → State Sig → Prop := fun s s' => s' inp = s inp ∨ s' inp = s out
  have eq : problem.knowledge i = {t : Trace Sig | ∀ n, a (t n) (t (n + 1))} :=
    Set.ext fun t => knowledge_iff i t
  have closedS : StutterClosed (spec.traces (Γ := ctx) i) := by
    rw [show spec.traces (Γ := ctx) i =
      {t : Trace Sig | ∀ n, (fun s s' : State Sig => s' out = s out) (t n) (t (n + 1))} from
      Set.ext fun t => traces_iff i t]
    exact StutterClosed.steps (fun s s' : State Sig => s' out = s out) fun _ => rfl
  refine ⟨?_, ?_, problem.envPlayer.hasPlay_const false (fun _ => false)
    ((knowledge_iff i _).mpr fun _ => Or.inl rfl),
    eq ▸ StutterClosed.steps a fun _ => Or.inl rfl, closedS⟩
  · refine (problem.machinePlayer.realizable_iff (e := false) (by simp [Context.machinePlayer])
      _).mpr ⟨Game.Strategy.idle _, fun σ hσ _ => ?_⟩
    rw [traces_iff]
    exact fun n => Game.Strategy.idle_fairOutcomes hσ n out hout
  · rw [Game.fromInit_eq]
    · rw [eq]
      refine Game.Player.receptive_of_constrainsAtMost _
        (Game.safety_of_steps a fun _ => Or.inl rfl)
        (Game.Player.constrainsAtMost_of_steps _ a fun s s' h => Or.inl (h inp hinp))
        (fun t t' h ht n => ?_)
      have := ht n
      simp only [a, h n inp (sees _), h (n + 1) inp (sees _), h n out (sees _)] at this
      exact this
    · intro s
      refine ⟨(fun _ => s : Trace Sig), ?_, rfl⟩
      exact (knowledge_iff i _).mpr fun _ => Or.inl rfl

/-- The specification solves the problem, for the game form. -/
theorem solves (i : Interpretation Sig (Trace Sig)) : spec.SolvesAt (.game) problem i :=
  ⟨spec_scope, fun _ hr _ h => ((holds_union _ _ _ _).mp h).2 _ hr,
    (ConsistencyNotion.game_checkAt problem spec i).mpr (game i)⟩

/-- The specification does not solve the problem, for relative
consistency. -/
theorem not_solves_relative (i : Interpretation Sig (Trace Sig)) :
    ¬ spec.SolvesAt (.relative Trace) problem i :=
  fun h => not_relative i ((ConsistencyNotion.relative_checkAt problem spec i).mp h.2.2)

end Echo

/-! ## The specification needs the future -/

namespace Predict

def problem : Problem ctx where
  name := "predict"
  machine := machine
  W := ∅
  R := {K.predicts}

def spec : Solution K := ⟨"predicts", {K.predicts}⟩

theorem spec_scope : spec.ScopeOK problem := by decide

/-- The meaning of the specification. -/
theorem traces_iff (i : Interpretation Sig (Trace Sig)) (t : Trace Sig) :
    t ∈ spec.traces (Γ := ctx) i ↔ ∀ n, t n out = t (n + 1) inp := by
  show Holds (⟨i, t⟩ : M) stmts {K.predicts} ↔ _
  unfold_game

/-- Relative consistency is true. For each behavior of `inp`, the behavior of
`out` that is one instant early satisfies the specification. -/
theorem relative (i : Interpretation Sig (Trace Sig)) :
    spec.RelativelyConsistentAt problem i := by
  intro b _
  refine ⟨⟨trace (fun n => b (n + 1) inp) (fun n => b n inp), ?_, ?_⟩,
    fun b' _ _ => ⟨b', (Behavior.equiv _).refl _, (holds_empty _ _).mpr trivial⟩⟩
  · intro n p hp
    obtain ⟨d, ⟨⟩⟩ := p
    cases d
    · exact absurd hp (by decide)
    · rfl
  · exact (traces_iff i _).mpr fun _ => rfl

/-- The game form is false. The environment makes the first step: it gives
`inp` the value that `out` does not have. Each strategy of the machine has a
fair outcome that starts with this step. -/
theorem not_game (i : Interpretation Sig (Trace Sig)) : ¬ spec.GameConsistentAt problem i := by
  intro h
  have he : false ∉ problem.machinePlayer.agents := by simp [Context.machinePlayer]
  obtain ⟨f, hf⟩ := (problem.machinePlayer.realizable_iff he _).mp h.machine
  let s₀ : State Sig := fun _ => false
  let s₁ : State Sig := fun p => match p with
    | out => false
    | inp => true
  let ρ : Game.Prefix Sig Bool := .step (.init s₀) false s₁
  have hρ : f.Partial ρ := by
    refine ⟨trivial, ⟨fun ha => absurd ha he, fun _ p hp => ?_⟩, fun ha => absurd ha he⟩
    obtain ⟨d, ⟨⟩⟩ := p
    cases d
    · rfl
    · exact absurd (show problem.phenomenonClass inp ∈ machineControls from hp) (by decide)
  have hS := (traces_iff i _).mp
    (hf _ (f.extend_mem he hρ) ((holds_empty _ _).mpr trivial)) 0
  have ht : (f.extend false ρ).take 1 = ρ := f.take_extend_length false ρ
  injection ht with ht₀ _ ht₁
  injection ht₀ with ht₀
  rw [ht₀, ht₁] at hS
  exact absurd hS (by decide)

/-- The specification solves the problem, for relative consistency. -/
theorem solves_relative (i : Interpretation Sig (Trace Sig)) :
    spec.SolvesAt (.relative Trace) problem i :=
  ⟨spec_scope, fun _ hr _ h => ((holds_union _ _ _ _).mp h).2 _ hr,
    (ConsistencyNotion.relative_checkAt problem spec i).mpr (relative i)⟩

/-- The specification does not solve the problem, for the game form. -/
theorem not_solves (i : Interpretation Sig (Trace Sig)) : ¬ spec.SolvesAt (.game) problem i :=
  fun h => not_game i ((ConsistencyNotion.game_checkAt problem spec i).mp h.2.2)

end Predict

end GameExample

/-- info: 'GameExample.Echo.game' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GameExample.Echo.game

/-- info: 'GameExample.Predict.not_game' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GameExample.Predict.not_game

/-- info: 'ConsistencyNotion.game.semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConsistencyNotion.game.semantic

/-- info: 'ConsistencyNotion.game.refinementInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConsistencyNotion.game.refinementInvariant

/-- info: 'ConsistencyNotion.game.narrowing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConsistencyNotion.game.narrowing

/-- info: 'ConsistencyNotion.relative.semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConsistencyNotion.relative.semantic

/-- info: 'ConsistencyNotion.relative.refinementInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConsistencyNotion.relative.refinementInvariant

/-- info: 'ConsistencyNotion.relative.narrowing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConsistencyNotion.relative.narrowing

/-- info: 'ConsistencyNotion.relative.assumeNarrowing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ConsistencyNotion.relative.assumeNarrowing
