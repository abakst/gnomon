module

public import DarkCorners.Trace.GameSides
public import DarkCorners.Problems.Judgment

/-!
# The quantifiers and the operator of traces

A judgment (`DarkCorners.Core.Judgment`) is a formula of quantifiers with
properties. The traces give four quantifiers (`GameQuantifier`) and one
operator (`TraceOp`). They are the conditions of the game of AL93
(`DarkCorners.Trace.Game`).

| Quantifier | Meaning | Monotone |
|---|---|---|
| `realizable s` | the side `s` has a strategy, and each fair outcome of it is in the set | yes |
| `receptive s` | each play in the set that respects control is in the realizable part of the set, for the side `s` | no |
| `hasPlay s` | some play that respects control, for the side `s`, is in the set | yes |
| `stutterClosed` | the set is closed under stuttering | no |

The operator `fromInit` gives the traces that are in the set, or whose first
state is the first state of no trace of the set (`Game.fromInit`).

A side (`Context.Side`) is a set of domains as the machine, or the other
domains as the environment.

`realizable` is the modality of a coalition (M. Pauly, "A modal logic for
coalitional power in games", J. Logic and Computation 12(1), 2002): its
meaning is the family of the sets that the side can enforce.
-/

@[expose] public section

open DarkCorners

/-- The operators on sets of traces. -/
inductive TraceOp where
  /-- The traces of the set, and the traces whose first state is the first
  state of no trace of the set. -/
  | fromInit
  deriving DecidableEq

instance {Sig : Signature} : Operates (Trace Sig) TraceOp where
  apply
    | .fromInit, P => Game.fromInit P

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Models (Trace S) (F S)]

/-- A side of the game of a context: the domains `M` as the machine, or the
other domains as the environment of the machine `M`. -/
inductive Context.Side (Γ : Context F) where
  | machine (M : Finset Γ.diagram.Dom)
  | env (M : Finset Γ.diagram.Dom)
  deriving DecidableEq

/-- The quantifiers of traces. See the header of this file. -/
inductive GameQuantifier (Γ : Context F) where
  | realizable (side : Γ.Side)
  | receptive (side : Γ.Side)
  | hasPlay (side : Γ.Side)
  | stutterClosed
  deriving DecidableEq

variable {Γ : Context F}

/-- A side as a player of the game. -/
def Context.Side.player : Γ.Side → Game.Player Γ.signature Bool
  | .machine M => Γ.machinePlayer M
  | .env M => Γ.envPlayer M

/-- The agent of the other side. -/
def Context.Side.other : Γ.Side → Bool
  | .machine _ => false
  | .env _ => true

omit [∀ S, Models (Trace S) (F S)] in
theorem Context.Side.other_not_mem (s : Γ.Side) : s.other ∉ s.player.agents := by
  cases s <;> simp [Context.Side.other, Context.Side.player, Context.machinePlayer,
    Context.envPlayer]

instance : Quantifies (Trace Γ.signature) (GameQuantifier Γ) where
  holds
    | .realizable s, P => s.player.Realizable P
    | .receptive s, P => s.player.Receptive P
    | .hasPlay s, P => s.player.HasPlay P
    | .stutterClosed, P => StutterClosed P

omit [∀ S, Models (Trace S) (F S)] in
theorem GameQuantifier.realizable_monotone (s : Γ.Side) :
    (Quantifier.other (GameQuantifier.realizable s)).Monotone (Trace Γ.signature) :=
  fun _ _ h hP => Game.Player.Realizable.mono hP h

omit [∀ S, Models (Trace S) (F S)] in
theorem GameQuantifier.hasPlay_monotone (s : Γ.Side) :
    (Quantifier.other (GameQuantifier.hasPlay s)).Monotone (Trace Γ.signature) :=
  fun _ _ h ⟨σ, hl, hσ⟩ => ⟨σ, hl, h hσ⟩

/-- The judgments of a context for traces. -/
abbrev Context.GameJudgment (Γ : Context F) : Type := Γ.Judgment TraceOp (GameQuantifier Γ)

namespace Judgment

/-- The domains `who` have a strategy that wins `W ⇒ S`. -/
def realizable (who : Finset Γ.diagram.Dom) (W S : List Γ.K) : Γ.GameJudgment :=
  .is (.other (.realizable (.machine who))) (.imp (.stmts W) (.stmts S))

/-- `W` is receptive for the environment of the machine `M`, apart from its
condition on the first state. -/
def receptive (M : Finset Γ.diagram.Dom) (W : List Γ.K) : Γ.GameJudgment :=
  .is (.other (.receptive (.env M))) (.op .fromInit (.stmts W))

/-- Some play that respects control, for the environment of the machine `M`,
satisfies `W`. -/
def hasPlay (M : Finset Γ.diagram.Dom) (W : List Γ.K) : Γ.GameJudgment :=
  .is (.other (.hasPlay (.env M))) (.stmts W)

/-- The statements `ks` are closed under stuttering. -/
def stutterClosed (ks : List Γ.K) : Γ.GameJudgment :=
  .is (.other .stutterClosed) (.stmts ks)

/-- The conditions of the game form on the environment: `W` is receptive and
has a play, and `W` and `S` are closed under stuttering. -/
def gameEnvironment (P : Problem Γ) (S : Solution Γ.K) : Γ.GameJudgment :=
  .and (receptive P.machine P.W)
    (.and (hasPlay P.machine P.W) (.and (stutterClosed P.W) (stutterClosed S.S)))

/-- The game form of "consistent": `W ⇒ S` is realizable for the machine, and
the conditions on the environment. -/
def gameConsistent (P : Problem Γ) (S : Solution Γ.K) : Γ.GameJudgment :=
  .and (realizable P.machine P.W S.S) (gameEnvironment P S)

variable (i : Γ.Interp Trace)

theorem holds_realizable (who : Finset Γ.diagram.Dom) (W S : List Γ.K) :
    Γ.holds i (realizable who W S) ↔
      (Γ.machinePlayer who).Realizable {t |
        Holds (⟨i, t⟩ : Γ.Model Trace) Γ.stmts W → Holds (⟨i, t⟩ : Γ.Model Trace) Γ.stmts S} :=
  Iff.rfl

theorem holds_gameEnvironment (P : Problem Γ) (S : Solution Γ.K) :
    Γ.holds i (gameEnvironment P S) ↔
      P.envPlayer.Receptive (Game.fromInit (P.knowledge i)) ∧ P.envPlayer.HasPlay (P.knowledge i) ∧
        StutterClosed (P.knowledge i) ∧ StutterClosed (S.traces i) :=
  Iff.rfl

theorem holds_gameConsistent (P : Problem Γ) (S : Solution Γ.K) :
    Γ.holds i (gameConsistent P S) ↔ S.GameConsistentAt P i :=
  ⟨fun ⟨m, e, p, k, s⟩ => ⟨m, e, p, k, s⟩, fun ⟨m, e, p, k, s⟩ => ⟨m, e, p, k, s⟩⟩

end Judgment

/-! ## Along a refinement -/

variable [Subst F Trace] {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)

/-- A side of `Γ₀`, as a side of `Γ₁`: the fibre of its domains. -/
def Context.Side.lift : Γ₀.Side → Γ₁.Side
  | .machine M => .machine (ρ.diagram.fiber M)
  | .env M => .env (ρ.diagram.fiber M)

/-- A quantifier of `Γ₀`, as a quantifier of `Γ₁`. -/
def GameQuantifier.lift : GameQuantifier Γ₀ → GameQuantifier Γ₁
  | .realizable s => .realizable (s.lift ρ)
  | .receptive s => .receptive (s.lift ρ)
  | .hasPlay s => .hasPlay (s.lift ρ)
  | .stutterClosed => .stutterClosed

theorem Context.Side.other_lift (s : Γ₀.Side) : (s.lift ρ).other = s.other := by
  cases s <;> rfl

/-- The lifted side is the side with more phenomena. -/
theorem Context.Side.over (s : Γ₀.Side) :
    Game.Player.Over ρ.hom s.player (s.lift ρ).player := by
  cases s with
  | machine M => exact ρ.machineOver M
  | env M => exact ρ.envOver M

/-- The operator of a set of traces and of the traces that restrict to the
set agree. -/
theorem TraceOp.preimage (o : TraceOp) {P : Set (Trace Γ₀.signature)}
    {P' : Set (Trace Γ₁.signature)} (h : Restrict.Preimage ρ.hom P P') :
    Restrict.Preimage ρ.hom (Operates.apply o P) (Operates.apply o P') := by
  obtain rfl : P' = {t | t.restrict ρ.hom ∈ P} := Set.ext h
  cases o
  intro t
  show t ∈ Game.fromInit _ ↔ t.restrict ρ.hom ∈ Game.fromInit P
  rw [Game.fromInit_restrict ρ.diagram.phenomenon_inj]
  exact Iff.rfl

/-- A quantifier is true of a set of traces exactly when its lift is true of
the traces that restrict to the set. -/
theorem GameQuantifier.holds_lift (q : GameQuantifier Γ₀) {P : Set (Trace Γ₀.signature)}
    {P' : Set (Trace Γ₁.signature)} (h : Restrict.Preimage ρ.hom P P') :
    Quantifies.holds (q.lift ρ) P' ↔ Quantifies.holds q P := by
  obtain rfl : P' = {t | t.restrict ρ.hom ∈ P} := Set.ext h
  have inj := ρ.diagram.phenomenon_inj
  cases q with
  | realizable s =>
    exact ⟨(s.over ρ).realizable_lower inj s.other_not_mem,
      (s.over ρ).realizable_lift inj s.other_not_mem⟩
  | receptive s => exact ⟨(s.over ρ).receptive_lower inj, (s.over ρ).receptive_lift inj⟩
  | hasPlay s => exact ⟨(s.over ρ).hasPlay_lower, (s.over ρ).hasPlay_lift inj⟩
  | stutterClosed =>
    exact ⟨StutterClosed.of_restrict ρ.hom inj, StutterClosed.restrict ρ.hom⟩

/-- The vocabulary of traces: the operator `fromInit` and the quantifiers of
the game. -/
instance : Vocabulary F Trace where
  Op := fun _ => TraceOp
  Quant := fun Γ => GameQuantifier Γ
  liftOp := fun _ => id
  liftQuant := fun ρ => GameQuantifier.lift ρ
  liftOp_preimage := fun ρ o _ _ h => o.preimage ρ h
  liftQuant_holds := fun ρ q _ _ h => q.holds_lift ρ h

/-- The game form of "consistent" for a lifted problem is the lifted
sentence. -/
theorem Judgment.gameConsistent_lift (P : Problem Γ₀) (S : Solution Γ₀.K) :
    Judgment.gameConsistent (P.lift ρ) (S.lift ρ) =
      ρ.liftSentence (B := Trace) (Judgment.gameConsistent P S) :=
  rfl

/-- The conditions on the environment for a lifted problem are the lifted
sentence. -/
theorem Judgment.gameEnvironment_lift (P : Problem Γ₀) (S : Solution Γ₀.K) :
    Judgment.gameEnvironment (P.lift ρ) (S.lift ρ) =
      ρ.liftSentence (B := Trace) (Judgment.gameEnvironment P S) :=
  rfl

end
