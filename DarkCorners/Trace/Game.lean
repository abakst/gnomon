module

public import DarkCorners.Trace.Basic
public import Mathlib.Data.Set.Basic

/-!
# The realization game for traces

Source: M. Abadi and L. Lamport, "Composing Specifications", ACM TOPLAS 15(1),
1993 (AL93), sections 2 and 3, and the proofs of Propositions 3, 6 and 11 in
its appendix.

A behavior is the result of a game between a system and its environment.
The environment selects the first state. Then each step is the step of one
agent. A *strategy* of the system gives its next step from the steps until
now. A specification is *realizable* if a strategy wins: each fair play with
this strategy is in the specification.

| This file | AL93 |
|---|---|
| `Prefix` | finite behavior prefix (section 2) |
| `Play` | behavior (section 2) |
| `Strategy` | μ-strategy (section 3.2.1) |
| `Strategy.Outcome`, `Strategy.Fair` | μ-outcome, fair (section 3.2.1) |
| `Strategy.fairOutcomes` | `O_μ(f)` (section 3.2.1) |
| `Player.realizablePart` | `R_μ(P)` (section 3.2.1) |
| `Player.Realizable` | μ-realizable (section 3.2.1) |
| `Player.Receptive` | μ-receptive (section 3.2.1) |
| `Safety` | safety property (section 2) |
| `Player.ConstrainsAtMost` | constrains at most μ (section 3.1) |
| `Player.realizablePart_mono` | Proposition 3 |
| `Player.receptive_of_constrainsAtMost` | Proposition 6, the part "if" |
| `Strategy.join`, `Strategy.join_fairOutcomes` | step 1 and step 3 of the proof of Proposition 11 |

## Differences from the source

1. **Control.** In AL93 a step of an agent can change each part of the
   state. Here a player has a set of phenomena that it controls
   (`Player.controls`). A step of the player changes only these phenomena,
   and a step of the other side does not change them (`Player.Legal`).
   Reason: a context diagram says which domain controls each phenomenon.
   A strategy gives a state, and only its values for the controlled
   phenomena are used (`Strategy.Outcome`).

   A consequence: in AL93 each behavior is a play. Here a trace is a play
   only if each step changes the phenomena of one side. The definitions
   speak of plays, so they say nothing about a property that no play
   satisfies. `Player.HasPlay` is the condition that a property has a play.
   The game form of "consistent" asks for it (`DarkCorners.Trace.GameForm`).
2. **View.** In AL93 a strategy reads the complete prefix. Here a player has
   a set of phenomena that it sees (`Player.sees`). A strategy has the same
   move for two prefixes that are the same in what the player sees
   (`Player.SameView`, `Strategy.sameMove`). The player sees: the values of
   these phenomena in each state, which steps are its own steps, and the
   agent of each of its own steps. Reason: a machine cannot read a phenomenon
   that the environment hides. If the player sees each phenomenon, this is
   the strategy of AL93.
3. **Stuttering is not a part of the definitions of this file.** In AL93 a
   property is closed under stuttering. Here a property is a set of traces,
   with no condition. Reason: the formulas of this library can have the
   operator "next". The results of this file do not use the condition.

   The condition is necessary for the meaning. A step of the other side
   changes nothing of a player: for the player it is a stuttering step. A
   fair play gives the player a step again and again, not the next step. So
   a property that counts steps can be not realizable only for that reason.
   Example: "`out` at the next instant is equal to `inp` now" is not
   realizable, because the environment can step two times.

   So the game form of "consistent" asks for the condition
   (`Solution.GameConsistentAt`, `DarkCorners.Trace.GameForm`).
   `DarkCorners.Trace.Stretch` has the condition (`StutterClosed`), and
   `DarkCorners.Trace.StutterClosed` has theorems that give it for
   statements.
4. **A property does not read the agents.** A property is a set of traces, and
   a play is in it if its trace is in it. Reason: the statements of this
   library are about phenomena only. In the words of AL93, each property is
   abstract for each set of agents.

The type `A` of the agents is a parameter. For one problem, two agents are
sufficient: the machine and the environment (AL93, section 2). The proof of
Proposition 11 uses more.
-/

@[expose] public section

open Classical

noncomputable section

namespace Game

variable {Sig : Signature} {A : Type}

/-! ## Prefixes and plays -/

/-- A finite prefix of a behavior: a first state, then steps. Each step has
an agent and a new state. (AL93, section 2: behavior prefix.) -/
inductive Prefix (Sig : Signature) (A : Type) where
  | init (s : State Sig)
  | step (ρ : Prefix Sig A) (a : A) (s : State Sig)

namespace Prefix

/-- The last state of a prefix. -/
def last : Prefix Sig A → State Sig
  | init s => s
  | step _ _ s => s

/-- The number of steps of a prefix. -/
def length : Prefix Sig A → Nat
  | init _ => 0
  | step ρ _ _ => ρ.length + 1

end Prefix

/-- A play: a trace, and the agent of each step. `agent m` is the agent of the
step from state `m` to state `m + 1`. (AL93, section 2: behavior. There the
agent of this step has the index `m + 1`.) -/
structure Play (Sig : Signature) (A : Type) where
  state : Trace Sig
  agent : Nat → A

namespace Play

/-- The prefix of a play with `m` steps. (AL93: `σ|m`.) -/
def take (σ : Play Sig A) : Nat → Prefix Sig A
  | 0 => .init (σ.state 0)
  | m + 1 => .step (σ.take m) (σ.agent m) (σ.state (m + 1))

@[simp] theorem last_take (σ : Play Sig A) (m : Nat) : (σ.take m).last = σ.state m := by
  cases m <;> rfl

@[simp] theorem length_take (σ : Play Sig A) (m : Nat) : (σ.take m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [take, Prefix.length, ih]

/-- The play with the first state `s` and the steps `t`. -/
def ofSteps (s : State Sig) (t : Nat → A × State Sig) : Play Sig A where
  state := fun n => match n with
    | 0 => s
    | n + 1 => (t n).2
  agent := fun n => (t n).1

end Play

/-- The play that starts with the prefix `ρ` and continues with the steps
`t`. -/
def Prefix.append : Prefix Sig A → (Nat → A × State Sig) → Play Sig A
  | .init s, t => Play.ofSteps s t
  | .step ρ a s, t => ρ.append (fun n => match n with
    | 0 => (a, s)
    | n + 1 => t n)

theorem Prefix.append_spec (ρ : Prefix Sig A) (t : Nat → A × State Sig) :
    (ρ.append t).take ρ.length = ρ ∧
    ∀ k, (ρ.append t).agent (ρ.length + k) = (t k).1 ∧
      (ρ.append t).state (ρ.length + k + 1) = (t k).2 := by
  induction ρ generalizing t with
  | init s =>
    refine ⟨rfl, fun k => ?_⟩
    simp [Prefix.length, Prefix.append, Play.ofSteps]
  | step ρ a s ih =>
    obtain ⟨h₀, h⟩ := ih (fun n => match n with
      | 0 => (a, s)
      | n + 1 => t n)
    refine ⟨?_, fun k => ?_⟩
    · show Prefix.step _ _ _ = _
      have h' := h 0
      simp only [Nat.add_zero] at h'
      rw [Prefix.append, h₀, h'.1, h'.2]
    · have h' := h (k + 1)
      have e : ρ.length + 1 + k = ρ.length + (k + 1) := by omega
      simp only [Prefix.length, Prefix.append, e]
      exact h'

/-! ## Players -/

/-- A side of the game.

- `agents`: the agents of the side (AL93: the agent set μ).
- `controls`: the phenomena that the side controls (difference 1).
- `sees`: the phenomena that the side sees (difference 2). A side sees what it
  controls. -/
structure Player (Sig : Signature) (A : Type) where
  agents : Set A
  controls : Set Sig.Phenomenon
  sees : Set Sig.Phenomenon
  controls_sees : controls ⊆ sees

namespace Player

variable (X : Player Sig A)

/-- A step from `s` to `s'` by the agent `a` respects control: a step of the
player changes only what the player controls, and a step of the other side
does not change it. -/
def StepOK (a : A) (s s' : State Sig) : Prop :=
  (a ∈ X.agents → ∀ p, p ∉ X.controls → s' p = s p) ∧
  (a ∉ X.agents → ∀ p, p ∈ X.controls → s' p = s p)

/-- Each step of the play respects control. -/
def Legal (σ : Play Sig A) : Prop :=
  ∀ m, X.StepOK (σ.agent m) (σ.state m) (σ.state (m + 1))

/-- Some play that respects control is in `P`.

AL93 has no counterpart: there each behavior is a play. Here a step must
respect control (difference 1), so a property can have traces and no play.
`Receptive` and `Wins` are about plays only: for a property with no play
they say nothing. -/
def HasPlay (P : Set (Trace Sig)) : Prop :=
  ∃ σ : Play Sig A, X.Legal σ ∧ σ.state ∈ P

/-- A trace in which nothing changes is a play that respects control. -/
theorem hasPlay_const {P : Set (Trace Sig)} (a : A) (s : State Sig)
    (h : (fun _ => s : Trace Sig) ∈ P) : X.HasPlay P :=
  ⟨⟨fun _ => s, fun _ => a⟩, fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, h⟩

/-- Two prefixes are the same in what the player sees: they have the same
number of steps, the same values of the phenomena that the player sees, the
same steps of the player, and the same agent at each step of the player. -/
def SameView : Prefix Sig A → Prefix Sig A → Prop
  | .init s, .init s' => ∀ p ∈ X.sees, s p = s' p
  | .step ρ a s, .step ρ' a' s' =>
    SameView ρ ρ' ∧ (a ∈ X.agents ↔ a' ∈ X.agents) ∧ (a ∈ X.agents → a = a') ∧
      ∀ p ∈ X.sees, s p = s' p
  | .init _, .step _ _ _ => False
  | .step _ _ _, .init _ => False

theorem sameView_refl (ρ : Prefix Sig A) : X.SameView ρ ρ := by
  induction ρ with
  | init s => exact fun _ _ => rfl
  | step ρ a s ih => exact ⟨ih, Iff.rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem sameView_symm {ρ ρ' : Prefix Sig A} (h : X.SameView ρ ρ') : X.SameView ρ' ρ := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' => exact fun p hp => (h p hp).symm
    | step ρ' a' s' => exact False.elim h
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      exact ⟨ih h₁, h₂.symm, fun h' => (h₃ (h₂.mpr h')).symm, fun p hp => (h₄ p hp).symm⟩

theorem sameView_trans {ρ ρ' ρ'' : Prefix Sig A} (h : X.SameView ρ ρ')
    (h' : X.SameView ρ' ρ'') : X.SameView ρ ρ'' := by
  induction ρ generalizing ρ' ρ'' with
  | init s =>
    cases ρ' with
    | init s' =>
      cases ρ'' with
      | init s'' => exact fun p hp => (h p hp).trans (h' p hp)
      | step ρ'' a'' s'' => exact False.elim h'
    | step ρ' a' s' => exact False.elim h
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' =>
      cases ρ'' with
      | init s'' => exact False.elim h'
      | step ρ'' a'' s'' =>
        obtain ⟨h₁, h₂, h₃, h₄⟩ := h
        obtain ⟨h₁', h₂', h₃', h₄'⟩ := h'
        exact ⟨ih h₁ h₁', h₂.trans h₂', fun ha => (h₃ ha).trans (h₃' (h₂.mp ha)),
          fun p hp => (h₄ p hp).trans (h₄' p hp)⟩

/-- Prefixes with the same view have the same number of steps. -/
theorem sameView_length {ρ ρ' : Prefix Sig A} (h : X.SameView ρ ρ') : ρ.length = ρ'.length := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' => rfl
    | step ρ' a' s' => exact False.elim h
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' => exact congrArg (· + 1) (ih h.1)

/-- Prefixes with the same view have the same last values of the phenomena
that the player sees. -/
theorem sameView_last {ρ ρ' : Prefix Sig A} (h : X.SameView ρ ρ') :
    ∀ p ∈ X.sees, ρ.last p = ρ'.last p := by
  cases ρ with
  | init s =>
    cases ρ' with
    | init s' => exact h
    | step ρ' a' s' => exact False.elim h
  | step ρ a s =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' => exact h.2.2.2

/-- A player that sees less, and has fewer agents, has the same view of two
prefixes if the larger player has. -/
theorem sameView_mono {X Y : Player Sig A} (ha : Y.agents ⊆ X.agents) (hs : Y.sees ⊆ X.sees)
    {ρ ρ' : Prefix Sig A} (h : X.SameView ρ ρ') : Y.SameView ρ ρ' := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' => exact fun p hp => h p (hs hp)
    | step ρ' a' s' => exact False.elim h
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      refine ⟨ih h₁, ⟨fun h' => ?_, fun h' => ?_⟩, fun h' => h₃ (ha h'), fun p hp => h₄ p (hs hp)⟩
      · exact h₃ (ha h') ▸ h'
      · exact (h₃ (h₂.mpr (ha h'))).symm ▸ h'

/-- Two plays with the same view of their prefixes of `k` steps have the same
values of the seen phenomena in the states `0` to `k`. -/
theorem sameView_take {σ τ : Play Sig A} {k : Nat} (h : X.SameView (τ.take k) (σ.take k)) :
    ∀ i, i ≤ k → ∀ p ∈ X.sees, τ.state i p = σ.state i p := by
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_ge i (k + 1) with hlt | hge
    · exact ih h.1 i (by omega)
    · obtain rfl : i = k + 1 := by omega
      exact h.2.2.2

/-- Two moves are the same for the player: no move, or the same agent and the
same values of the phenomena that the player controls. -/
def SameMove : Option (A × State Sig) → Option (A × State Sig) → Prop
  | none, none => True
  | some m, some m' => m.1 = m'.1 ∧ ∀ p ∈ X.controls, m.2 p = m'.2 p
  | none, some _ => False
  | some _, none => False

theorem sameMove_refl (m : Option (A × State Sig)) : X.SameMove m m := by
  cases m with
  | none => trivial
  | some m => exact ⟨rfl, fun _ _ => rfl⟩

/-- The state after a move: the values of the move for the phenomena that the
player controls, and the values of `last` for the others. -/
def merge (last s : State Sig) : State Sig :=
  fun p => if p ∈ X.controls then s p else last p

theorem merge_of_mem {last s : State Sig} {p : Sig.Phenomenon} (h : p ∈ X.controls) :
    X.merge last s p = s p := ite_eq_left h

theorem merge_of_not_mem {last s : State Sig} {p : Sig.Phenomenon} (h : p ∉ X.controls) :
    X.merge last s p = last p := ite_eq_right h

end Player

/-! ## Strategies -/

/-- A strategy of the player `X`: the next step of the player, from the steps
until now. With no move (`none`), the player does not move. (AL93, section
3.2.1: μ-strategy, a partial function from prefixes to an agent of μ and a
state.)

Differences: only the values of the move for the controlled phenomena are
used (difference 1), and the move is the same for two prefixes with the same
view (difference 2). -/
structure Strategy (X : Player Sig A) where
  move : Prefix Sig A → Option (A × State Sig)
  /-- The agent of a move is an agent of the player. -/
  agent_mem : ∀ {ρ : Prefix Sig A} {m : A × State Sig}, move ρ = some m → m.1 ∈ X.agents
  /-- The strategy reads only what the player sees. -/
  sameMove : ∀ {ρ ρ' : Prefix Sig A}, X.SameView ρ ρ' → X.SameMove (move ρ) (move ρ')

namespace Strategy

variable {X : Player Sig A} (f : Strategy X)

/-- Each step of the player in the play is the move of the strategy. (AL93,
section 3.2.1: μ-outcome.) -/
def Outcome (σ : Play Sig A) : Prop :=
  ∀ m, σ.agent m ∈ X.agents →
    ∃ s, f.move (σ.take m) = some (σ.agent m, s) ∧ ∀ p ∈ X.controls, σ.state (m + 1) p = s p

/-- The player has an infinite number of chances to move: at an infinite
number of instants, the player moves or the strategy has no move. (AL93,
section 3.2.1: a fair μ-outcome.) -/
def Fair (σ : Play Sig A) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ (σ.agent m ∈ X.agents ∨ f.move (σ.take m) = none)

/-- The fair outcomes of a strategy. (AL93, section 3.2.1: `O_μ(f)`.) A fair
outcome respects control (difference 1). -/
def fairOutcomes : Set (Play Sig A) :=
  {σ | X.Legal σ ∧ f.Outcome σ ∧ f.Fair σ}

/-- The strategy wins `P`: the trace of each fair outcome is in `P`. (AL93:
`O_μ(f) ⊆ P`.) -/
def Wins (P : Set (Trace Sig)) : Prop :=
  ∀ σ ∈ f.fairOutcomes, σ.state ∈ P

theorem Wins.mono {f : Strategy X} {P Q : Set (Trace Sig)} (h : f.Wins P) (hPQ : P ⊆ Q) :
    f.Wins Q :=
  fun σ hσ => hPQ (h σ hσ)

end Strategy

namespace Player

variable (X : Player Sig A)

/-- The realizable part of `P`: the fair outcomes of the strategies that win
`P`. (AL93, section 3.2.1: `R_μ(P)`.) -/
def realizablePart (P : Set (Trace Sig)) : Set (Play Sig A) :=
  {σ | ∃ f : Strategy X, σ ∈ f.fairOutcomes ∧ f.Wins P}

/-- `P` is realizable: its realizable part is not empty. (AL93, section
3.2.1.) -/
def Realizable (P : Set (Trace Sig)) : Prop :=
  (X.realizablePart P).Nonempty

/-- `P` is receptive: each play in `P` that respects control is in the
realizable part of `P`. (AL93, section 3.2.1: `R_μ(P) = P`.) The other
inclusion is `realizablePart_subset`. -/
def Receptive (P : Set (Trace Sig)) : Prop :=
  ∀ σ : Play Sig A, X.Legal σ → σ.state ∈ P → σ ∈ X.realizablePart P

/-- The trace of a play of the realizable part of `P` is in `P`. -/
theorem realizablePart_subset (P : Set (Trace Sig)) {σ : Play Sig A}
    (h : σ ∈ X.realizablePart P) : σ.state ∈ P := by
  obtain ⟨f, hσ, hf⟩ := h
  exact hf σ hσ

/-- AL93, Proposition 3: the realizable part is monotone. -/
theorem realizablePart_mono {P Q : Set (Trace Sig)} (h : P ⊆ Q) :
    X.realizablePart P ⊆ X.realizablePart Q := by
  rintro σ ⟨f, hσ, hf⟩
  exact ⟨f, hσ, hf.mono h⟩

end Player

/-! ## Each prefix that follows a strategy continues to a fair outcome

This is the construction in step 2.2.2 of the proof of Proposition 6 of AL93:
the player moves when its strategy has a move, and if not, an agent of the
other side makes a step that changes nothing. -/

namespace Strategy

variable {X : Player Sig A} (f : Strategy X)

/-- The prefix respects control, and each step of the player in it is the
move of the strategy. (AL93, appendix: partial μ-outcome.) -/
def Partial : Prefix Sig A → Prop
  | .init _ => True
  | .step ρ a s => Partial ρ ∧ X.StepOK a ρ.last s ∧
    (a ∈ X.agents → ∃ s', f.move ρ = some (a, s') ∧ ∀ p ∈ X.controls, s p = s' p)

theorem partial_take_iff (σ : Play Sig A) :
    (∀ m, f.Partial (σ.take m)) ↔ X.Legal σ ∧ f.Outcome σ := by
  constructor
  · intro h
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · have := (h (m + 1)).2.1
      rwa [Play.last_take] at this
    · exact (h (m + 1)).2.2 hm
  · rintro ⟨hl, ho⟩ m
    induction m with
    | zero => trivial
    | succ m ih =>
      refine ⟨ih, ?_, ho m⟩
      rw [Play.last_take]
      exact hl m

theorem partial_take_of_le {σ : Play Sig A} {n : Nat} (h : f.Partial (σ.take n)) :
    ∀ m, m ≤ n → f.Partial (σ.take m) := by
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    exact h
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact ih h.1 m (by omega)
    · obtain rfl : m = n + 1 := by omega
      exact h

/-- The next step after `ρ`: the move of the strategy, or a step of the agent
`e` that changes nothing. -/
def nextStep (e : A) (ρ : Prefix Sig A) : A × State Sig :=
  match f.move ρ with
  | some m => (m.1, X.merge ρ.last m.2)
  | none => (e, ρ.last)

/-- The prefix `ρ` with `k` more steps. -/
def run (e : A) (ρ : Prefix Sig A) : Nat → Prefix Sig A
  | 0 => ρ
  | k + 1 => .step (run e ρ k) (f.nextStep e (run e ρ k)).1 (f.nextStep e (run e ρ k)).2

/-- The play that starts with `ρ` and then follows the strategy. The agent
`e` makes the steps of the other side. -/
def extend (e : A) (ρ : Prefix Sig A) : Play Sig A :=
  ρ.append (fun k => f.nextStep e (f.run e ρ k))

theorem take_extend (e : A) (ρ : Prefix Sig A) (k : Nat) :
    (f.extend e ρ).take (ρ.length + k) = f.run e ρ k := by
  induction k with
  | zero => exact (ρ.append_spec _).1
  | succ k ih =>
    have h := (ρ.append_spec (fun k => f.nextStep e (f.run e ρ k))).2 k
    have e' : (f.extend e ρ).take (ρ.length + k + 1) =
        Prefix.step ((f.extend e ρ).take (ρ.length + k)) ((f.extend e ρ).agent (ρ.length + k))
          ((f.extend e ρ).state (ρ.length + k + 1)) := rfl
    rw [← Nat.add_assoc, e', ih]
    show Prefix.step _ ((ρ.append _).agent _) ((ρ.append _).state _) = _
    rw [h.1, h.2]
    rfl

theorem take_extend_length (e : A) (ρ : Prefix Sig A) : (f.extend e ρ).take ρ.length = ρ :=
  f.take_extend e ρ 0

theorem partial_run {e : A} (he : e ∉ X.agents) {ρ : Prefix Sig A} (h : f.Partial ρ) (k : Nat) :
    f.Partial (f.run e ρ k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ⟨ih, ?_⟩
    unfold nextStep
    cases hm : f.move (f.run e ρ k) with
    | none =>
      exact ⟨⟨fun ha => absurd ha he, fun _ _ _ => rfl⟩, fun ha => absurd ha he⟩
    | some m =>
      refine ⟨⟨fun _ p hp => X.merge_of_not_mem hp, fun ha => absurd (f.agent_mem hm) ha⟩,
        fun _ => ⟨m.2, rfl, fun p hp => X.merge_of_mem hp⟩⟩

/-- A prefix that follows the strategy continues to a fair outcome. -/
theorem extend_mem {e : A} (he : e ∉ X.agents) {ρ : Prefix Sig A} (h : f.Partial ρ) :
    f.extend e ρ ∈ f.fairOutcomes := by
  have hp : ∀ m, f.Partial ((f.extend e ρ).take m) := by
    intro m
    refine f.partial_take_of_le (n := ρ.length + m) ?_ m (by omega)
    rw [take_extend]
    exact f.partial_run he h m
  obtain ⟨hl, ho⟩ := (f.partial_take_iff _).mp hp
  refine ⟨hl, ho, fun n => ⟨ρ.length + n, by omega, ?_⟩⟩
  rw [take_extend]
  cases hm : f.move (f.run e ρ n) with
  | none => exact Or.inr rfl
  | some m =>
    left
    have := ((ρ.append_spec (fun k => f.nextStep e (f.run e ρ k))).2 n).1
    unfold extend
    rw [this]
    simp only [nextStep, hm]
    exact f.agent_mem hm

end Strategy

/-- With an agent of the other side, `P` is realizable if and only if a
strategy wins `P`. With no such agent, a strategy that does not move has no
fair outcome. AL93 has this agent in each case: neither μ nor its complement
is empty (section 2: agent set). -/
theorem Player.realizable_iff (X : Player Sig A) {e : A} (he : e ∉ X.agents)
    (P : Set (Trace Sig)) : X.Realizable P ↔ ∃ f : Strategy X, f.Wins P := by
  constructor
  · rintro ⟨σ, f, -, hf⟩
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩
    have s : State Sig := fun _ => Classical.choice inferInstance
    exact ⟨f.extend e (.init s), f, f.extend_mem he (ρ := .init s) trivial, hf⟩

/-! ## Safety, and "constrains at most" -/

/-- The trace that has the states `0` to `m` of `t`, and then does not
change. (AL93, section 2: the prefix `σ|m` with an infinite number of
stuttering steps.) -/
def stutterAfter (t : Trace Sig) (m : Nat) : Trace Sig :=
  fun n => t (min n m)

/-- `P` is a safety property: a trace is in `P` if and only if each of its
finite prefixes, continued with no change, is in `P`. (AL93, section 2.) -/
def Safety (P : Set (Trace Sig)) : Prop :=
  ∀ t : Trace Sig, t ∈ P ↔ ∀ m, stutterAfter t m ∈ P

namespace Player

variable (X : Player Sig A)

/-- `P` constrains at most the player: only a step of the player can make `P`
false, and no first state makes `P` false. (AL93, section 3.1, for a safety
property `P`.)

Difference: only the plays that respect control are tested (difference 1). -/
def ConstrainsAtMost (P : Set (Trace Sig)) : Prop :=
  (∀ t : Trace Sig, stutterAfter t 0 ∈ P) ∧
  ∀ σ : Play Sig A, X.Legal σ → ∀ m, stutterAfter σ.state m ∈ P →
    stutterAfter σ.state (m + 1) ∉ P → σ.agent m ∈ X.agents

/-- `P` reads only what the player sees. -/
def ViewClosed (P : Set (Trace Sig)) : Prop :=
  ∀ t t' : Trace Sig, (∀ n, ∀ p ∈ X.sees, t n p = t' n p) → t ∈ P → t' ∈ P

/-- The strategy that makes the steps of the player in `σ`, while the view is
the view of `σ`. After that it does not move. (AL93, proof of Proposition 6,
step 1.1. There the test is that the prefix is a prefix of `σ`.) -/
def replay (σ : Play Sig A) : Strategy X where
  move := fun ρ =>
    if X.SameView ρ (σ.take ρ.length) ∧ σ.agent ρ.length ∈ X.agents then
      some (σ.agent ρ.length, σ.state (ρ.length + 1))
    else none
  agent_mem := by
    intro ρ m h
    split_ifs at h with hc
    cases h
    exact hc.2
  sameMove := by
    intro ρ ρ' h
    have hl := X.sameView_length h
    by_cases hc : X.SameView ρ (σ.take ρ.length) ∧ σ.agent ρ.length ∈ X.agents
    · have hc' : X.SameView ρ' (σ.take ρ'.length) ∧ σ.agent ρ'.length ∈ X.agents := by
        rw [← hl]
        exact ⟨X.sameView_trans (X.sameView_symm h) hc.1, hc.2⟩
      rw [ite_eq_left hc, ite_eq_left hc', hl]
      exact X.sameMove_refl _
    · have hc' : ¬ (X.SameView ρ' (σ.take ρ'.length) ∧ σ.agent ρ'.length ∈ X.agents) := by
        rw [← hl]
        exact fun h' => hc ⟨X.sameView_trans h h'.1, h'.2⟩
      rw [ite_eq_right hc, ite_eq_right hc']
      trivial

/-- AL93, Proposition 6, the part "if": a safety property that constrains at
most the player is receptive for the player.

Difference: `P` must read only what the player sees. In AL93 a strategy reads
all (difference 2), and the condition is true. -/
theorem receptive_of_constrainsAtMost {P : Set (Trace Sig)} (safe : Safety P)
    (most : X.ConstrainsAtMost P) (closed : X.ViewClosed P) : X.Receptive P := by
  intro σ hσ hP
  refine ⟨X.replay σ, ⟨hσ, fun m hm => ?_, fun n => ⟨n, le_refl n, ?_⟩⟩, ?_⟩
  · refine ⟨σ.state (m + 1), ?_, fun _ _ => rfl⟩
    simp only [replay, Play.length_take]
    rw [ite_eq_left ⟨X.sameView_refl _, hm⟩]
  · by_cases hm : σ.agent n ∈ X.agents
    · exact Or.inl hm
    · right
      simp only [replay, Play.length_take]
      rw [ite_eq_right fun h => hm h.2]
  · rintro τ ⟨hτ, ho, -⟩
    refine (safe τ.state).mpr fun m => ?_
    -- The view of `τ` is the view of `σ`, while the prefix of `τ` is in `P`.
    suffices h : stutterAfter τ.state m ∈ P ∧
        (stutterAfter τ.state (m + 1) ∉ P → X.SameView (τ.take (m + 1)) (σ.take (m + 1))) from h.1
    induction m with
    | zero =>
      refine ⟨most.1 _, fun hn => ?_⟩
      have ha := most.2 τ hτ 0 (most.1 _) hn
      obtain ⟨s, hs, hc⟩ := ho 0 ha
      simp only [replay, Play.length_take] at hs
      split_ifs at hs with hcond
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Option.some.inj hs)
      refine ⟨hcond.1, ⟨fun _ => hcond.2, fun _ => ha⟩, fun _ => h₁.symm, fun p hp => ?_⟩
      by_cases hpc : p ∈ X.controls
      · rw [hc p hpc, ← h₂]
      · rw [(hτ 0).1 ha p hpc, (hσ 0).1 hcond.2 p hpc]
        exact hcond.1 p hp
    | succ m ih =>
      have hin : stutterAfter τ.state (m + 1) ∈ P := by
        by_contra hn
        have hv := ih.2 hn
        have : stutterAfter σ.state (m + 1) ∈ P := (safe σ.state).mp hP (m + 1)
        refine hn (closed _ _ (fun n p hp => ?_) this)
        exact (X.sameView_take hv (min n (m + 1)) (Nat.min_le_right _ _) p hp).symm
      refine ⟨hin, fun hn => ?_⟩
      have ha := most.2 τ hτ (m + 1) hin hn
      obtain ⟨s, hs, hc⟩ := ho (m + 1) ha
      simp only [replay, Play.length_take] at hs
      split_ifs at hs with hcond
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Option.some.inj hs)
      refine ⟨hcond.1, ⟨fun _ => hcond.2, fun _ => ha⟩, fun _ => h₁.symm, fun p hp => ?_⟩
      by_cases hpc : p ∈ X.controls
      · rw [hc p hpc, ← h₂]
      · rw [(hτ (m + 1)).1 ha p hpc, (hσ (m + 1)).1 hcond.2 p hpc]
        simpa using X.sameView_last hcond.1 p hp

end Player

/-! ## Properties from a relation between a state and the next state

AL93, section 4.2.1, writes such a property as `TA_μ(N)`: each step of μ is a
step of the relation `N`, or changes nothing. Here the relation is for each
step, and a step that changes nothing must satisfy it. -/

/-- A property "each step satisfies `a`" is a safety property, if a step that
changes nothing satisfies `a`. -/
theorem safety_of_steps (a : State Sig → State Sig → Prop) (refl : ∀ s, a s s) :
    Safety {t : Trace Sig | ∀ n, a (t n) (t (n + 1))} := by
  intro t
  constructor
  · intro h m n
    show a (t (min n m)) (t (min (n + 1) m))
    rcases Nat.lt_or_ge n m with hlt | hge
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      exact h n
    · rw [Nat.min_eq_right hge, Nat.min_eq_right (by omega)]
      exact refl _
  · intro h n
    have := h (n + 1) n
    simp only [stutterAfter] at this
    rwa [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at this

/-- A property "each step satisfies `a`" constrains at most the player, if a
step that does not change what the player controls satisfies `a`. (AL93,
section 4.3: a property `TA_¬μ(N)` constrains at most ¬μ.) -/
theorem Player.constrainsAtMost_of_steps (X : Player Sig A) (a : State Sig → State Sig → Prop)
    (other : ∀ s s' : State Sig, (∀ p ∈ X.controls, s' p = s p) → a s s') :
    X.ConstrainsAtMost {t : Trace Sig | ∀ n, a (t n) (t (n + 1))} := by
  have refl : ∀ s, a s s := fun s => other s s fun _ _ => rfl
  refine ⟨fun t n => ?_, fun σ hσ m hm hn => ?_⟩
  · show a (t (min n 0)) (t (min (n + 1) 0))
    rw [Nat.min_zero, Nat.min_zero]
    exact refl _
  by_contra ha
  refine hn fun n => ?_
  show a (σ.state (min n (m + 1))) (σ.state (min (n + 1) (m + 1)))
  rcases Nat.lt_trichotomy n m with hlt | rfl | hgt
  · have := hm n
    simp only [stutterAfter] at this
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at this
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact this
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact other _ _ ((hσ n).2 ha)
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    exact refl _

/-! ## The first state

In the game of a player, the other side selects the first state. So a
property with a condition on the first state is not receptive. AL93 writes
the assumption about the environment as `I ∩ E`, where `I` is a set of first
states, and asks that `E` is receptive (section 4.3). -/

/-- `I ⇒ P`, where `I` is the set of the first states of the traces of `P`:
the traces in `P`, and the traces with a first state that no trace of `P`
has. -/
def fromInit (P : Set (Trace Sig)) : Set (Trace Sig) :=
  {t | (∃ t' ∈ P, t' 0 = t 0) → t ∈ P}

/-- If each state is the first state of a trace of `P`, `fromInit P` is
`P`. -/
theorem fromInit_eq {P : Set (Trace Sig)} (h : ∀ s : State Sig, ∃ t ∈ P, t 0 = s) :
    fromInit P = P :=
  Set.ext fun t => ⟨fun ht => ht (h (t 0)), fun ht _ => ht⟩

/-- The strategy that does not move. -/
def Strategy.idle (X : Player Sig A) : Strategy X where
  move := fun _ => none
  agent_mem := nofun
  sameMove := fun _ => trivial

/-- In a fair outcome of the strategy that does not move, no step changes
what the player controls. -/
theorem Strategy.idle_fairOutcomes {X : Player Sig A} {σ : Play Sig A}
    (h : σ ∈ (Strategy.idle X).fairOutcomes) :
    ∀ n, ∀ p ∈ X.controls, σ.state (n + 1) p = σ.state n p := by
  intro n p hp
  by_cases ha : σ.agent n ∈ X.agents
  · obtain ⟨_, hs, -⟩ := h.2.1 n ha
    exact absurd hs nofun
  · exact (h.1 n).2 ha p hp

/-! ## Two strategies as one

This is the strategy `g` of the proof of Proposition 11 of AL93, with no play
to start from. Two players have no agent in common, and control no
phenomenon in common. The joined strategy makes a move of the first strategy
or a move of the second. When the two have a move, it alternates: it reads
which of the two players made the last step. Each fair outcome of the joined
strategy is a fair outcome of each of the two. -/

/-- The two players as one side. -/
def Player.join (X₁ X₂ : Player Sig A) : Player Sig A where
  agents := X₁.agents ∪ X₂.agents
  controls := X₁.controls ∪ X₂.controls
  sees := X₁.sees ∪ X₂.sees
  controls_sees := Set.union_subset_union X₁.controls_sees X₂.controls_sees

/-- The last step of an agent of `μ` in the prefix is a step of an agent of
`ν`. With no step of `μ`, this is false. (AL93, proof of Proposition 11, step
1: `0 < n` and `a_n(ρ) ∈ μ₂`.) -/
def LastIn (μ ν : Set A) : Prefix Sig A → Prop
  | .init _ => False
  | .step ρ a _ => a ∈ ν ∨ (a ∉ μ ∧ LastIn μ ν ρ)

theorem lastIn_congr (X : Player Sig A) {ν : Set A} (hν : ν ⊆ X.agents) {ρ ρ' : Prefix Sig A}
    (h : X.SameView ρ ρ') : LastIn X.agents ν ρ ↔ LastIn X.agents ν ρ' := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' => exact Iff.rfl
    | step ρ' a' s' => exact False.elim h
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' =>
      obtain ⟨h₁, h₂, h₃, -⟩ := h
      have hν' : a ∈ ν ↔ a' ∈ ν :=
        ⟨fun ha => h₃ (hν ha) ▸ ha, fun ha => (h₃ (h₂.mpr (hν ha))).symm ▸ ha⟩
      exact or_congr hν' (and_congr (not_congr h₂) (ih h₁))

namespace Strategy

variable {X₁ X₂ : Player Sig A} (f₁ : Strategy X₁) (f₂ : Strategy X₂)

/-- The move of the joined strategy. A move of one player keeps the values of
the phenomena that the other player controls. (AL93, proof of Proposition 11,
step 1, the second case.) -/
def joinMove (ρ : Prefix Sig A) : Option (A × State Sig) :=
  match f₁.move ρ, f₂.move ρ with
  | some m₁, none => some (m₁.1, X₂.merge m₁.2 ρ.last)
  | none, some m₂ => some (m₂.1, X₁.merge m₂.2 ρ.last)
  | none, none => none
  | some m₁, some m₂ =>
    if LastIn (X₁.agents ∪ X₂.agents) X₂.agents ρ then some (m₁.1, X₂.merge m₁.2 ρ.last)
    else some (m₂.1, X₁.merge m₂.2 ρ.last)

/-- A move of the joined strategy is a move of the first strategy or of the
second. -/
theorem joinMove_cases {ρ : Prefix Sig A} {m : A × State Sig} (h : joinMove f₁ f₂ ρ = some m) :
    (∃ m₁, f₁.move ρ = some m₁ ∧ m = (m₁.1, X₂.merge m₁.2 ρ.last) ∧
      (f₂.move ρ = none ∨ LastIn (X₁.agents ∪ X₂.agents) X₂.agents ρ)) ∨
    (∃ m₂, f₂.move ρ = some m₂ ∧ m = (m₂.1, X₁.merge m₂.2 ρ.last) ∧
      (f₁.move ρ = none ∨ ¬ LastIn (X₁.agents ∪ X₂.agents) X₂.agents ρ)) := by
  unfold joinMove at h
  cases h₁ : f₁.move ρ with
  | none =>
    cases h₂ : f₂.move ρ with
    | none => simp [h₁, h₂] at h
    | some m₂ =>
      simp only [h₁, h₂, Option.some.injEq] at h
      exact Or.inr ⟨m₂, rfl, h.symm, Or.inl rfl⟩
  | some m₁ =>
    cases h₂ : f₂.move ρ with
    | none =>
      simp only [h₁, h₂, Option.some.injEq] at h
      exact Or.inl ⟨m₁, rfl, h.symm, Or.inl rfl⟩
    | some m₂ =>
      simp only [h₁, h₂] at h
      split_ifs at h with hl
      · exact Or.inl ⟨m₁, rfl, (Option.some.inj h).symm, Or.inr hl⟩
      · exact Or.inr ⟨m₂, rfl, (Option.some.inj h).symm, Or.inr hl⟩

/-- The joined strategy has no move only if neither strategy has a move. -/
theorem joinMove_eq_none {ρ : Prefix Sig A} (h : joinMove f₁ f₂ ρ = none) :
    f₁.move ρ = none ∧ f₂.move ρ = none := by
  unfold joinMove at h
  cases h₁ : f₁.move ρ with
  | none =>
    cases h₂ : f₂.move ρ with
    | none => exact ⟨rfl, rfl⟩
    | some m₂ => simp [h₁, h₂] at h
  | some m₁ =>
    cases h₂ : f₂.move ρ with
    | none => simp [h₁, h₂] at h
    | some m₂ =>
      simp only [h₁, h₂] at h
      split_ifs at h

/-- The joined strategy. (AL93, proof of Proposition 11, step 1.) -/
def join : Strategy (X₁.join X₂) where
  move := joinMove f₁ f₂
  agent_mem := by
    intro ρ m h
    rcases joinMove_cases f₁ f₂ h with ⟨m₁, h₁, rfl, -⟩ | ⟨m₂, h₂, rfl, -⟩
    · exact Or.inl (f₁.agent_mem (m := m₁) h₁)
    · exact Or.inr (f₂.agent_mem (m := m₂) h₂)
  sameMove := by
    intro ρ ρ' h
    have s₁ := f₁.sameMove (Player.sameView_mono (X := X₁.join X₂) (Y := X₁)
      Set.subset_union_left Set.subset_union_left h)
    have s₂ := f₂.sameMove (Player.sameView_mono (X := X₁.join X₂) (Y := X₂)
      Set.subset_union_right Set.subset_union_right h)
    have hl : LastIn (X₁.agents ∪ X₂.agents) X₂.agents ρ ↔
        LastIn (X₁.agents ∪ X₂.agents) X₂.agents ρ' :=
      lastIn_congr (X₁.join X₂) Set.subset_union_right h
    have last := (X₁.join X₂).sameView_last h
    -- A move of one strategy, with the values of the other player kept.
    have keep₁ : ∀ m m' : A × State Sig, X₁.SameMove (some m) (some m') →
        (X₁.join X₂).SameMove (some (m.1, X₂.merge m.2 ρ.last))
          (some (m'.1, X₂.merge m'.2 ρ'.last)) := by
      intro m m' hm
      refine ⟨hm.1, fun p hp => ?_⟩
      show X₂.merge m.2 ρ.last p = X₂.merge m'.2 ρ'.last p
      by_cases hp₂ : p ∈ X₂.controls
      · rw [X₂.merge_of_mem hp₂, X₂.merge_of_mem hp₂]
        exact last p (Or.inr (X₂.controls_sees hp₂))
      · rw [X₂.merge_of_not_mem hp₂, X₂.merge_of_not_mem hp₂]
        exact hm.2 p (hp.resolve_right hp₂)
    have keep₂ : ∀ m m' : A × State Sig, X₂.SameMove (some m) (some m') →
        (X₁.join X₂).SameMove (some (m.1, X₁.merge m.2 ρ.last))
          (some (m'.1, X₁.merge m'.2 ρ'.last)) := by
      intro m m' hm
      refine ⟨hm.1, fun p hp => ?_⟩
      show X₁.merge m.2 ρ.last p = X₁.merge m'.2 ρ'.last p
      by_cases hp₁ : p ∈ X₁.controls
      · rw [X₁.merge_of_mem hp₁, X₁.merge_of_mem hp₁]
        exact last p (Or.inl (X₁.controls_sees hp₁))
      · rw [X₁.merge_of_not_mem hp₁, X₁.merge_of_not_mem hp₁]
        exact hm.2 p (hp.resolve_left hp₁)
    unfold joinMove
    cases h₁ : f₁.move ρ with
    | none =>
      cases h₁' : f₁.move ρ' with
      | some m₁' => rw [h₁, h₁'] at s₁; exact False.elim s₁
      | none =>
        cases h₂ : f₂.move ρ with
        | none =>
          cases h₂' : f₂.move ρ' with
          | some m₂' => rw [h₂, h₂'] at s₂; exact False.elim s₂
          | none => trivial
        | some m₂ =>
          cases h₂' : f₂.move ρ' with
          | none => rw [h₂, h₂'] at s₂; exact False.elim s₂
          | some m₂' =>
            rw [h₂, h₂'] at s₂
            exact keep₂ m₂ m₂' s₂
    | some m₁ =>
      cases h₁' : f₁.move ρ' with
      | none => rw [h₁, h₁'] at s₁; exact False.elim s₁
      | some m₁' =>
        rw [h₁, h₁'] at s₁
        cases h₂ : f₂.move ρ with
        | none =>
          cases h₂' : f₂.move ρ' with
          | some m₂' => rw [h₂, h₂'] at s₂; exact False.elim s₂
          | none => exact keep₁ m₁ m₁' s₁
        | some m₂ =>
          cases h₂' : f₂.move ρ' with
          | none => rw [h₂, h₂'] at s₂; exact False.elim s₂
          | some m₂' =>
            rw [h₂, h₂'] at s₂
            by_cases hc : LastIn (X₁.agents ∪ X₂.agents) X₂.agents ρ
            · simp only [ite_eq_left hc, ite_eq_left (hl.mp hc)]
              exact keep₁ m₁ m₁' s₁
            · simp only [ite_eq_right hc, ite_eq_right (fun h' => hc (hl.mpr h'))]
              exact keep₂ m₂ m₂' s₂

variable (hA : ∀ a, a ∈ X₁.agents → a ∈ X₂.agents → False)
variable (hC : ∀ p, p ∈ X₁.controls → p ∈ X₂.controls → False)

include hA hC in
/-- A fair outcome of the joined strategy is a fair outcome of the first
strategy. (AL93, proof of Proposition 11, step 3, for `i = 1`.) -/
theorem join_fairOutcomes_left {τ : Play Sig A} (h : τ ∈ (f₁.join f₂).fairOutcomes) :
    τ ∈ f₁.fairOutcomes := by
  obtain ⟨hl, ho, hf⟩ := h
  -- A step of the first player in `τ` is a move of the first strategy.
  have step₁ : ∀ m, τ.agent m ∈ X₁.agents → ∃ m₁, f₁.move (τ.take m) = some m₁ ∧
      m₁.1 = τ.agent m ∧ ∀ p, p ∈ X₁.controls ∪ X₂.controls →
        τ.state (m + 1) p = X₂.merge m₁.2 (τ.state m) p := by
    intro m hm
    obtain ⟨s, hs, hc⟩ := ho m (Or.inl hm)
    rcases joinMove_cases f₁ f₂ hs with ⟨m₁, h₁, he, -⟩ | ⟨m₂, h₂, he, -⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
      refine ⟨m₁, h₁, e₁.symm, fun p hp => ?_⟩
      rw [hc p hp, e₂, Play.last_take]
    · exact (hA _ hm ((Prod.mk.inj he).1 ▸ f₂.agent_mem h₂)).elim
  -- A step of the second player in `τ` is a move of the second strategy.
  have step₂ : ∀ m, τ.agent m ∈ X₂.agents → ∃ m₂, f₂.move (τ.take m) = some m₂ ∧
      m₂.1 = τ.agent m ∧ (f₁.move (τ.take m) = none ∨
        ¬ LastIn (X₁.agents ∪ X₂.agents) X₂.agents (τ.take m)) ∧
      ∀ p, p ∈ X₁.controls ∪ X₂.controls →
        τ.state (m + 1) p = X₁.merge m₂.2 (τ.state m) p := by
    intro m hm
    obtain ⟨s, hs, hc⟩ := ho m (Or.inr hm)
    rcases joinMove_cases f₁ f₂ hs with ⟨m₁, h₁, he, -⟩ | ⟨m₂, h₂, he, hx⟩
    · exact (hA _ ((Prod.mk.inj he).1 ▸ f₁.agent_mem h₁) hm).elim
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
      refine ⟨m₂, h₂, e₁.symm, hx, fun p hp => ?_⟩
      rw [hc p hp, e₂, Play.last_take]
  refine ⟨fun m => ⟨fun hm p hp => ?_, fun hm p hp => ?_⟩, fun m hm => ?_, ?_⟩
  · -- A step of the first player changes only what the first player controls.
    by_cases hp₂ : p ∈ X₂.controls
    · obtain ⟨m₁, -, -, hst⟩ := step₁ m hm
      rw [hst p (Or.inr hp₂), X₂.merge_of_mem hp₂]
    · exact (hl m).1 (Or.inl hm) p (fun h' => h'.elim hp hp₂)
  · -- No other step changes what the first player controls.
    by_cases hm₂ : τ.agent m ∈ X₂.agents
    · obtain ⟨m₂, -, -, -, hst⟩ := step₂ m hm₂
      rw [hst p (Or.inl hp), X₁.merge_of_mem hp]
    · exact (hl m).2 (fun h' => h'.elim hm hm₂) p (Or.inl hp)
  · obtain ⟨m₁, h₁, e₁, hst⟩ := step₁ m hm
    refine ⟨m₁.2, by rw [h₁, ← e₁], fun p hp => ?_⟩
    rw [hst p (Or.inl hp), X₂.merge_of_not_mem (fun h' => hC p hp h')]
  · -- Fair. If not, after some instant the first player does not move, and
    -- the first strategy has a move at each instant.
    by_contra hnot
    simp only [Fair, not_forall, not_exists, not_and, not_or] at hnot
    obtain ⟨n, hn⟩ := hnot
    -- The joined strategy has a move at each instant after `n`. So the
    -- second player moves again and again.
    have moves : ∀ k, n ≤ k → ∃ m, k ≤ m ∧ τ.agent m ∈ X₂.agents := by
      intro k hk
      obtain ⟨m, hkm, hm⟩ := hf k
      rcases hm with hm | hm
      · exact ⟨m, hkm, hm.resolve_left (hn m (by omega)).1⟩
      · exact absurd (joinMove_eq_none f₁ f₂ hm).1 (hn m (by omega)).2
    obtain ⟨m₁, hm₁, ha₁⟩ := moves n (le_refl n)
    -- After that, the last step of the two players is a step of the second.
    have last : ∀ k, LastIn (X₁.agents ∪ X₂.agents) X₂.agents (τ.take (m₁ + 1 + k)) := by
      intro k
      induction k with
      | zero => exact Or.inl ha₁
      | succ k ih =>
        by_cases hk : τ.agent (m₁ + 1 + k) ∈ X₂.agents
        · exact Or.inl hk
        · exact Or.inr ⟨fun h' => h'.elim (hn (m₁ + 1 + k) (by omega)).1 hk, ih⟩
    obtain ⟨m₂, hm₂, ha₂⟩ := moves (m₁ + 1) (by omega)
    obtain ⟨_, -, -, hx, -⟩ := step₂ m₂ ha₂
    obtain ⟨k, rfl⟩ : ∃ k, m₂ = m₁ + 1 + k := ⟨m₂ - (m₁ + 1), by omega⟩
    rcases hx with hx | hx
    · exact (hn _ (by omega)).2 hx
    · exact hx (last k)

include hA hC in
/-- A fair outcome of the joined strategy is a fair outcome of the second
strategy. (AL93, proof of Proposition 11, step 3, for `i = 2`.) -/
theorem join_fairOutcomes_right {τ : Play Sig A} (h : τ ∈ (f₁.join f₂).fairOutcomes) :
    τ ∈ f₂.fairOutcomes := by
  obtain ⟨hl, ho, hf⟩ := h
  have step₁ : ∀ m, τ.agent m ∈ X₁.agents → ∃ m₁, f₁.move (τ.take m) = some m₁ ∧
      m₁.1 = τ.agent m ∧ (f₂.move (τ.take m) = none ∨
        LastIn (X₁.agents ∪ X₂.agents) X₂.agents (τ.take m)) ∧
      ∀ p, p ∈ X₁.controls ∪ X₂.controls →
        τ.state (m + 1) p = X₂.merge m₁.2 (τ.state m) p := by
    intro m hm
    obtain ⟨s, hs, hc⟩ := ho m (Or.inl hm)
    rcases joinMove_cases f₁ f₂ hs with ⟨m₁, h₁, he, hx⟩ | ⟨m₂, h₂, he, -⟩
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
      refine ⟨m₁, h₁, e₁.symm, hx, fun p hp => ?_⟩
      rw [hc p hp, e₂, Play.last_take]
    · exact (hA _ hm ((Prod.mk.inj he).1 ▸ f₂.agent_mem h₂)).elim
  have step₂ : ∀ m, τ.agent m ∈ X₂.agents → ∃ m₂, f₂.move (τ.take m) = some m₂ ∧
      m₂.1 = τ.agent m ∧ ∀ p, p ∈ X₁.controls ∪ X₂.controls →
        τ.state (m + 1) p = X₁.merge m₂.2 (τ.state m) p := by
    intro m hm
    obtain ⟨s, hs, hc⟩ := ho m (Or.inr hm)
    rcases joinMove_cases f₁ f₂ hs with ⟨m₁, h₁, he, -⟩ | ⟨m₂, h₂, he, -⟩
    · exact (hA _ ((Prod.mk.inj he).1 ▸ f₁.agent_mem h₁) hm).elim
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
      refine ⟨m₂, h₂, e₁.symm, fun p hp => ?_⟩
      rw [hc p hp, e₂, Play.last_take]
  refine ⟨fun m => ⟨fun hm p hp => ?_, fun hm p hp => ?_⟩, fun m hm => ?_, ?_⟩
  · by_cases hp₁ : p ∈ X₁.controls
    · obtain ⟨m₂, -, -, hst⟩ := step₂ m hm
      rw [hst p (Or.inl hp₁), X₁.merge_of_mem hp₁]
    · exact (hl m).1 (Or.inr hm) p (fun h' => h'.elim hp₁ hp)
  · by_cases hm₁ : τ.agent m ∈ X₁.agents
    · obtain ⟨m₁, -, -, -, hst⟩ := step₁ m hm₁
      rw [hst p (Or.inr hp), X₂.merge_of_mem hp]
    · exact (hl m).2 (fun h' => h'.elim hm₁ hm) p (Or.inr hp)
  · obtain ⟨m₂, h₂, e₂, hst⟩ := step₂ m hm
    refine ⟨m₂.2, by rw [h₂, ← e₂], fun p hp => ?_⟩
    rw [hst p (Or.inr hp), X₁.merge_of_not_mem (fun h' => hC p h' hp)]
  · by_contra hnot
    simp only [Fair, not_forall, not_exists, not_and, not_or] at hnot
    obtain ⟨n, hn⟩ := hnot
    have moves : ∀ k, n ≤ k → ∃ m, k ≤ m ∧ τ.agent m ∈ X₁.agents := by
      intro k hk
      obtain ⟨m, hkm, hm⟩ := hf k
      rcases hm with hm | hm
      · exact ⟨m, hkm, hm.resolve_right (hn m (by omega)).1⟩
      · exact absurd (joinMove_eq_none f₁ f₂ hm).2 (hn m (by omega)).2
    obtain ⟨m₁, hm₁, ha₁⟩ := moves n (le_refl n)
    -- After that, the last step of the two players is a step of the first.
    have last : ∀ k, ¬ LastIn (X₁.agents ∪ X₂.agents) X₂.agents (τ.take (m₁ + 1 + k)) := by
      intro k
      induction k with
      | zero =>
        rintro (h' | ⟨h', -⟩)
        · exact hA _ ha₁ h'
        · exact h' (Or.inl ha₁)
      | succ k ih =>
        rintro (h' | ⟨-, h'⟩)
        · exact (hn (m₁ + 1 + k) (by omega)).1 h'
        · exact ih h'
    obtain ⟨m₂, hm₂, ha₂⟩ := moves (m₁ + 1) (by omega)
    obtain ⟨_, -, -, hx, -⟩ := step₁ m₂ ha₂
    obtain ⟨k, rfl⟩ : ∃ k, m₂ = m₁ + 1 + k := ⟨m₂ - (m₁ + 1), by omega⟩
    rcases hx with hx | hx
    · exact (hn _ (by omega)).2 hx
    · exact last k hx

include hA hC in
/-- AL93, proof of Proposition 11, step 3: each fair outcome of the joined
strategy is a fair outcome of the two strategies. -/
theorem join_fairOutcomes :
    (f₁.join f₂).fairOutcomes ⊆ f₁.fairOutcomes ∩ f₂.fairOutcomes :=
  fun _ h => ⟨join_fairOutcomes_left f₁ f₂ hA hC h, join_fairOutcomes_right f₁ f₂ hA hC h⟩

end Strategy

end Game
