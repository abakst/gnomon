module

public import DarkCorners.Trace.Game
public import DarkCorners.Trace.Stretch
public import DarkCorners.Problems.Basic

/-!
# The game form of "consistent", for traces

Source: M. Abadi and L. Lamport, "Composing Specifications", ACM TOPLAS 15(1),
1993 (AL93). The game is in `DarkCorners.Trace.Game`.

A problem has a machine. The machine and the environment are the two sides
of the game. Two agents are sufficient (AL93, section 2): `true` is the
machine, and `false` is the environment.

A specification `S` is consistent for a problem with the domain knowledge
`W`, in the game form, if:

1. `W ⇒ S` is realizable for the machine: a strategy of the machine wins
   `W ⇒ S` (AL93, section 3.2.1). The machine does not read the future, and
   the environment can answer the machine.
2. `W` is receptive for the environment, apart from its condition on the
   first state (AL93, section 4.3). So the machine cannot win by making `W`
   false.
3. Some play that respects control satisfies `W`. Conditions 1 and 2 speak
   of plays only, so without condition 3 they can be true for an empty
   reason: if no play satisfies `W`, each specification passes them.
   Example: `W` is "each step changes `inp` and `out`", where each side
   controls one of the two.
4. `W` and `S` are closed under stuttering (`StutterClosed`,
   `DarkCorners.Trace.Stretch`): each has the same truth value on a trace
   and on that trace with states repeated. AL93 asks this of each property
   (section 2). A step of one side changes nothing of the other side: for
   the other side it is a stuttering step. A fair play gives a side a step
   again and again, not the next step. So without the condition a
   specification can fail condition 1 only because the other side steps two
   times.
   `DarkCorners.Trace.StutterClosed` has theorems that give the condition
   for statements.

## Differences from the source

- What a side controls and sees is from the context diagram: see differences
  1 and 2 in `DarkCorners.Trace.Game`.
- AL93 writes the assumption about the environment as `I ∩ E_S ∩ E_L`, with
  `I` a set of first states, and asks that `E_S ∩ E_L` is receptive for the
  environment and that `E_S` is its closure (section 4.3: the pair is
  machine-realizable). A problem has one set `W`, with no parts. So condition
  2 is for `I ⇒ W`, where `I` is the set of the first states of the traces of
  `W` (`Game.fromInit`). Condition 2 does not ask for the closure.
- Condition 3 is not in AL93. There each behavior is a play, and the
  counterpart is the word "nonempty" (Proposition 6 is for a nonempty safety
  property). Here a step must respect control, so "`W` has a trace" does not
  give "`W` has a play". It is the price of difference 1.
- Condition 4 is the condition of AL93 on each property (section 2). The
  formulas of this library can have the operator "next", so the condition is
  a part of the check, not of the type of a property.
-/

@[expose] public section

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Models (Trace S) (F S)]
variable {Γ : Context F}

/-- The domains `M` as a side of the game, with the agent `true`. The side
controls the phenomena of the classes `sv` and `sh` for the machine `M`, and
it sees all but the class `eh`. -/
def Context.machinePlayer (Γ : Context F) (M : Finset Γ.diagram.Dom) :
    Game.Player Γ.signature Bool where
  agents := {true}
  controls := {p | Γ.diagram.classOf M p ∈ machineControls}
  sees := {p | Γ.diagram.classOf M p ∈ machineReads}
  controls_sees := by
    intro p hp
    have hp' : Γ.diagram.classOf M p ∈ machineControls := hp
    show Γ.diagram.classOf M p ∈ machineReads
    revert hp'
    cases Γ.diagram.classOf M p <;> decide

/-- The other domains as a side of the game, with the agent `false`. The
side controls the phenomena of the classes `eh` and `ev` for the machine `M`,
and it sees all but the class `sh`. -/
def Context.envPlayer (Γ : Context F) (M : Finset Γ.diagram.Dom) :
    Game.Player Γ.signature Bool where
  agents := {false}
  controls := {p | Γ.diagram.classOf M p ∈ envControls}
  sees := {p | Γ.diagram.classOf M p ∈ envReads}
  controls_sees := by
    intro p hp
    have hp' : Γ.diagram.classOf M p ∈ envControls := hp
    show Γ.diagram.classOf M p ∈ envReads
    revert hp'
    cases Γ.diagram.classOf M p <;> decide

/-- The machine of a problem as a side of the game. -/
abbrev Problem.machinePlayer (P : Problem Γ) : Game.Player Γ.signature Bool :=
  Γ.machinePlayer P.machine

/-- The environment of a problem as a side of the game. -/
abbrev Problem.envPlayer (P : Problem Γ) : Game.Player Γ.signature Bool :=
  Γ.envPlayer P.machine

/-- The traces that satisfy the domain knowledge of a problem. -/
def Problem.knowledge (P : Problem Γ) (i : Γ.Interp Trace) : Set (Trace Γ.signature) :=
  {t | Holds (⟨i, t⟩ : Γ.Model Trace) Γ.stmts P.W}

/-- The traces that satisfy a specification. -/
def Solution.traces (Sol : Solution Γ.K) (i : Γ.Interp Trace) : Set (Trace Γ.signature) :=
  {t | Holds (⟨i, t⟩ : Γ.Model Trace) Γ.stmts Sol.S}

/-- The game form of "consistent", at one interpretation of the informal
statements. See the header of this file. -/
structure Solution.GameConsistentAt (P : Problem Γ) (Sol : Solution Γ.K) (i : Γ.Interp Trace) :
    Prop where
  /-- `W ⇒ S` is realizable for the machine. -/
  machine : P.machinePlayer.Realizable {t | t ∈ P.knowledge i → t ∈ Sol.traces i}
  /-- `W` is receptive for the environment, apart from its condition on the
  first state. -/
  environment : P.envPlayer.Receptive (Game.fromInit (P.knowledge i))
  /-- Some play that respects control satisfies `W`. -/
  play : P.envPlayer.HasPlay (P.knowledge i)
  /-- `W` is closed under stuttering. -/
  knowledgeClosed : StutterClosed (P.knowledge i)
  /-- `S` is closed under stuttering. -/
  solutionClosed : StutterClosed (Sol.traces i)

end
