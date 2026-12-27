module

public import DarkCorners.Trace.GameJudgment
public import DarkCorners.Problems.Narrowing
public import DarkCorners.Evidence.Proof

/-!
# The game form as a consistency notion

`ConsistencyNotion.game` is the second consistency notion, for traces. Its
check is the sentence `Judgment.gameConsistent`
(`DarkCorners.Trace.GameJudgment`): its meaning is
`Solution.GameConsistentAt` (`DarkCorners.Trace.GameForm`). Source: M. Abadi
and L. Lamport, "Composing Specifications", ACM TOPLAS 15(1), 1993 (AL93).

This file gives the notion, its two properties (`Semantic`,
`RefinementInvariant`) and its `Narrowing`.

## The claims of the `Narrowing`

- `Claim.gameEnvironment P S`: the domain knowledge of `P` is receptive for
  the environment of `P`, apart from its condition on the first state; some
  play that respects control satisfies it; and `W` and `S` are closed under
  stuttering. These are the conditions of the check on the environment.
- `Claim.realizableParts G removed S`: the domains `removed` have a strategy
  that wins `G.W ⇒ S`. The rule `narrow` uses it for the parts that leave the
  machine, with the domain knowledge of the smaller problem as `S`.

The `Narrowing` has no condition on the two problems (`ok` is true).

## Statements about the environment

For relative consistency, the rule `refineAssume` adds a statement about the
environment with the claim "the statement excludes no behavior of the
environment". The game form has no such claim: if a specification needs the
statement, no strategy of the machine wins without it. So the `Narrowing` of
`refineAssume` is the `Narrowing` of `narrow`: the parts that leave the
machine must have a strategy for each added statement. A statement that only
the world can make true is domain knowledge of the first problem.
-/

@[expose] public section

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Models (Trace S) (F S)]
variable [Subst F Trace] {Γ : Context F}

/-! ## The claims -/

namespace Claim

/-- The conditions of the game form on the environment of `P`. -/
def gameEnvironment (P : Problem Γ) (S : Solution Γ.K) : Claim Trace Γ where
  kind := "receptive for the environment, with a play, and closed under stuttering"
  problem := P
  sentence := Judgment.gameEnvironment P S

/-- The domains `removed` have a strategy that wins `G.W ⇒ S`. -/
def realizableParts (G : Problem Γ) (removed : Finset Γ.diagram.Dom) (S : Solution Γ.K) :
    Claim Trace Γ where
  kind := "realizable for the parts"
  problem := G
  subject := S.S
  sentence := Judgment.realizable removed G.W S.S

end Claim

/-! ## The notion -/

/-- The game form of "consistent", for traces. See the header of this
file. -/
def ConsistencyNotion.game : ConsistencyNotion F Trace where
  name := "consistent in the game form"
  check := fun P S => Judgment.gameConsistent P S

theorem ConsistencyNotion.game_checkAt (P : Problem Γ) (S : Solution Γ.K) (i : Γ.Interp Trace) :
    (ConsistencyNotion.game (F := F)).checkAt P S i ↔ S.GameConsistentAt P i :=
  Judgment.holds_gameConsistent i P S

/-- The game form reads only the machine and the traces of the domain
knowledge. -/
instance ConsistencyNotion.game.semantic : (ConsistencyNotion.game (F := F)).Semantic where
  same := fun H L S i machine hW h =>
    (ConsistencyNotion.game_checkAt H S i).mpr
      (((ConsistencyNotion.game_checkAt L S i).mp h).same machine hW)

/-- The game form has the same answer in a finer context: the check of a
lifted problem is the lifted sentence. -/
instance ConsistencyNotion.game.refinementInvariant :
    (ConsistencyNotion.game (F := F)).RefinementInvariant :=
  .of_liftSentence _ fun ρ P S => Judgment.gameConsistent_lift ρ P S

/-- A proof of the game form at each interpretation, as evidence. -/
def ByProof.ofGameConsistent {P : Problem Γ} {S : Solution Γ.K}
    (h : ∀ i : Γ.Interp Trace, S.GameConsistentAt P i) :
    ByProof (Γ.Interp Trace) (Claim.consistent .game P S) where
  valid := fun i => (ConsistencyNotion.game_checkAt P S i).mpr (h i)

/-- The game form of a problem, from the game form of the problem in a finer
context. -/
theorem Solution.GameConsistentAt.of_lift {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)
    {i₀ : Γ₀.Interp Trace} {i₁ : Γ₁.Interp Trace} {P : Problem Γ₀} {Sol : Solution Γ₀.K}
    (along : Interpretation.Along ρ.hom i₀ i₁) (h : (Sol.lift ρ).GameConsistentAt (P.lift ρ) i₁) :
    Sol.GameConsistentAt P i₀ :=
  (ConsistencyNotion.game_checkAt P Sol i₀).mp
    ((ConsistencyNotion.RefinementInvariant.lift (N := ConsistencyNotion.game) ρ (P := P) (S := Sol)
      along).mp
      ((ConsistencyNotion.game_checkAt (P.lift ρ) (Sol.lift ρ) i₁).mpr h))

/-- The game form of a problem at each interpretation, from the game form of
the problem in a finer context at each interpretation. Use it for a problem
of a part, whose proof is in the context of the whole. -/
theorem Solution.GameConsistentAt.of_lift_each {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)
    {P : Problem Γ₀} {Sol : Solution Γ₀.K}
    (h : ∀ i₁ : Γ₁.Interp Trace, (Sol.lift ρ).GameConsistentAt (P.lift ρ) i₁)
    (i₀ : Γ₀.Interp Trace) : Sol.GameConsistentAt P i₀ :=
  .of_lift ρ (Interpretation.extend_along _ ρ.diagram.phenomenon_inj i₀) (h _)

omit [Subst F Trace] in
/-- The conditions of the game form on the environment: the claim of `narrow`
about the goal (`Claim.gameEnvironment`). -/
theorem Solution.GameConsistentAt.environmentSide {P : Problem Γ} {S : Solution Γ.K}
    {i : Γ.Interp Trace} (h : S.GameConsistentAt P i) :
    P.envPlayer.Receptive (Game.fromInit (P.knowledge i)) ∧
      P.envPlayer.HasPlay (P.knowledge i) ∧
      StutterClosed (P.knowledge i) ∧ StutterClosed (S.traces i) :=
  ⟨h.environment, h.play, h.knowledgeClosed, h.solutionClosed⟩

/-! ## Narrowing -/

/-- The `Narrowing` of the game form.

- No condition on the two problems.
- The claim about the part that moved: the parts that leave the machine have
  a strategy that wins `G.W ⇒ L.W` (`Claim.realizableParts`).
- The claim about the goal: the conditions on the environment of the goal
  (`Claim.gameEnvironment`). -/
def ConsistencyNotion.game.narrowing : Narrowing (ConsistencyNotion.game (F := F)) where
  ok := fun _ _ => True
  decOk := fun _ _ => inferInstanceAs (Decidable True)
  goal := fun G D => .gameEnvironment G D
  part := fun G L => .realizableParts G (G.machine \ L.machine) ⟨L.name, L.W⟩
  goal_lift := fun ρ _ _ P S along h =>
    (ρ.holds_liftSentence along (Judgment.gameEnvironment P S)).mpr h
  sound := fun G L D S i requires sub _ _ adequate consistent part goal =>
    (ConsistencyNotion.game_checkAt G D i).mpr
      (Solution.GameConsistentAt.below G L D S i requires sub adequate
        ((ConsistencyNotion.game_checkAt L S i).mp consistent) part goal.1 goal.2.1 goal.2.2.1
        goal.2.2.2)

instance : HasNarrowing (ConsistencyNotion.game (F := F)) :=
  ⟨ConsistencyNotion.game.narrowing⟩

instance : HasAssumeNarrowing (ConsistencyNotion.game (F := F)) :=
  ⟨ConsistencyNotion.game.narrowing⟩

end
