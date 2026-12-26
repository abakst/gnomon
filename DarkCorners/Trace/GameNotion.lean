import DarkCorners.Trace.GameForm
import DarkCorners.Trace.GameMaps
import DarkCorners.Problems.Notion

/-!
# The game form as a consistency notion

`ConsistencyNotion.game` is the second instance of `ConsistencyNotion`, for
traces. Its check is `Solution.GameConsistentAt`
(`DarkCorners.Trace.GameForm`). Source: M. Abadi and L. Lamport, "Composing
Specifications", ACM TOPLAS 15(1), 1993 (AL93).

## The side claims

- `GameSide.receptive P`: the domain knowledge of `P` is receptive for the
  environment of `P`, apart from its condition on the first state, and some
  play that respects control satisfies it. These are conditions 2 and 3 of
  the check.
- `GameSide.parts G removed S`: the domains `removed` have a strategy that
  wins `G.W ⇒ S`. The rule `narrow` uses it for the parts that leave the
  machine, with the domain knowledge of the smaller problem as `S`.

## The laws

1. **The same meaning** (`same`): the check reads only the machine and the
   traces of `W` and `S`.
2. **Transport along a refinement** (`lift`, `ofLift`): a strategy of one
   context gives a strategy of the other (`Game.Strategy.lift`,
   `Game.Strategy.lower`). The second is the construction of the proof of
   Proposition 10 of AL93.
3. **Composition for a smaller machine** (`below`): the strategy of the
   smaller machine and the strategy of the parts that leave the machine are
   joined (`Game.Strategy.join`, from the proof of Proposition 11 of AL93).
   Each fair outcome of the joined strategy is a fair outcome of the two. So
   in it `G.W` gives `L.W`, then `S`, and adequacy gives `D`.

   The law has no condition on the two problems (`narrowOK` is true). The
   machine does not need to see what the smaller machine sees.

## The second form of the side claim

For relative consistency, a rule can add a statement about the environment
with the side claim "the statement excludes no behavior of the environment".
The game form has no such side claim: if a specification needs the statement,
no strategy of the machine wins without it. So `assumeSide` is `partSide`:
the parts that leave the machine must have a strategy for each added
statement. A statement that only the world can make true is domain knowledge
of the first problem.
-/

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Models (Trace S) (F S)]

/-! ## Two sides as one side -/

namespace Game

variable {Sig : Signature}

theorem Player.Realizable.mono {A : Type} {X : Player Sig A} {P Q : Set (Trace Sig)}
    (h : X.Realizable P) (hPQ : P ⊆ Q) : X.Realizable Q :=
  Set.Nonempty.mono (X.realizablePart_mono hPQ) h

/-- Two sides with no controlled phenomenon in common, as one side `X`. If
`P₁` is realizable for the first and `P₂` is realizable for the second, then
`P₁ ∩ P₂` is realizable for `X`. Each side has one agent. The proof uses
three agents: the first side, the second side, and the others. (AL93,
Proposition 11.) -/
theorem Player.realizable_join {X₁ X₂ X : Player Sig Bool}
    (a₁ : X₁.agents = {true}) (a₂ : X₂.agents = {true}) (a : X.agents = {true})
    (hc : X.controls = X₁.controls ∪ X₂.controls)
    (hd : ∀ p, p ∈ X₁.controls → p ∈ X₂.controls → False)
    (hs₁ : X₁.sees ⊆ X.sees) (hs₂ : X₂.sees ⊆ X.sees)
    {P₁ P₂ : Set (Trace Sig)} (h₁ : X₁.Realizable P₁) (h₂ : X₂.Realizable P₂) :
    X.Realizable (P₁ ∩ P₂) := by
  obtain ⟨f₁, w₁⟩ := (X₁.realizable_iff (e := false) (by simp [a₁]) P₁).mp h₁
  obtain ⟨f₂, w₂⟩ := (X₂.realizable_iff (e := false) (by simp [a₂]) P₂).mp h₂
  -- The three agents: `some true` is the first side, `some false` is the
  -- second side, `none` is the others.
  let n₁ : Option Bool → Bool := fun x => decide (x = some true)
  let n₂ : Option Bool → Bool := fun x => decide (x = some false)
  let n : Option Bool → Bool := Option.isSome
  have k₁ : ∀ b ∈ X₁.agents, n₁ ((fun _ => some true) b) = b := by
    intro b hb
    rw [a₁] at hb
    simp [n₁, Set.mem_singleton_iff.mp hb]
  have k₂ : ∀ b ∈ X₂.agents, n₂ ((fun _ => some false) b) = b := by
    intro b hb
    rw [a₂] at hb
    simp [n₂, Set.mem_singleton_iff.mp hb]
  let g₁ := f₁.comap n₁ (fun _ => some true) k₁
  let g₂ := f₂.comap n₂ (fun _ => some false) k₂
  have hA : ∀ x, x ∈ (X₁.comap n₁).agents → x ∈ (X₂.comap n₂).agents → False := by
    intro x h h'
    have e₁ : n₁ x = true := by
      have : n₁ x ∈ X₁.agents := h
      rwa [a₁] at this
    have e₂ : n₂ x = true := by
      have : n₂ x ∈ X₂.agents := h'
      rwa [a₂] at this
    simp only [n₁, n₂, decide_eq_true_eq] at e₁ e₂
    rw [e₁] at e₂
    exact absurd e₂ (by decide)
  have agents : (X.comap n).agents = ((X₁.comap n₁).join (X₂.comap n₂)).agents := by
    ext x
    show n x ∈ X.agents ↔ n₁ x ∈ X₁.agents ∨ n₂ x ∈ X₂.agents
    rw [a, a₁, a₂]
    rcases x with _ | _ | _ <;> simp [n, n₁, n₂]
  let g := (g₁.join g₂).cast (Y := X.comap n) agents hc (Set.union_subset hs₁ hs₂)
  have k : ∀ b : Bool, n ((fun b : Bool => if b then some true else none) b) = b := by
    intro b
    cases b <;> rfl
  refine (X.realizable_iff (e := false) (by simp [a]) _).mpr ⟨g.rename _ k, fun σ hσ => ?_⟩
  obtain ⟨σ', hσ', e⟩ := g.rename_fairOutcomes _ k hσ
  have both := Strategy.join_fairOutcomes g₁ g₂ hA hd
    (Strategy.cast_fairOutcomes (g₁.join g₂) agents hc (Set.union_subset hs₁ hs₂) hσ')
  rw [← e]
  exact ⟨w₁ _ (f₁.comap_fairOutcomes n₁ _ k₁ both.1), w₂ _ (f₂.comap_fairOutcomes n₂ _ k₂ both.2)⟩

end Game

/-! ## The sides of a context -/

/-- The domains `M` control a phenomenon exactly when one of them is its
controller. -/
theorem ContextDiagram.classOf_mem_machineControls (C : ContextDiagram) (M : Finset C.Dom)
    (p : C.Phenomenon) : C.classOf M p ∈ machineControls ↔ C.controller p ∈ M := by
  unfold ContextDiagram.classOf
  by_cases hc : C.controller p ∈ M
  · by_cases ho : ∃ d ∈ C.observers p, d ∉ M <;> simp [hc, ho, machineControls]
  · by_cases ho : ∃ d ∈ C.observers p, d ∈ M <;> simp [hc, ho, machineControls]

variable [Subst F Trace] {Γ Γ₀ Γ₁ : Context F}

/-- The side of the fibre of `M`, in a finer context, is the side of `M` with
more phenomena. -/
theorem Context.Refinement.machineOver (ρ : Context.Refinement Γ₀ Γ₁)
    (M : Finset Γ₀.diagram.Dom) :
    Game.Player.Over ρ.hom (Γ₀.machinePlayer M) (Γ₁.machinePlayer (ρ.diagram.fiber M)) where
  agents := rfl
  controls := fun p => by
    show Γ₁.diagram.classOf (ρ.diagram.fiber M) (ρ.diagram.hom.map p) ∈ machineControls ↔ _
    rw [classOf_eq]
    rfl
  sees := fun p => by
    show Γ₁.diagram.classOf (ρ.diagram.fiber M) (ρ.diagram.hom.map p) ∈ machineReads ↔ _
    rw [classOf_eq]
    rfl

/-- The same for the other side. -/
theorem Context.Refinement.envOver (ρ : Context.Refinement Γ₀ Γ₁)
    (M : Finset Γ₀.diagram.Dom) :
    Game.Player.Over ρ.hom (Γ₀.envPlayer M) (Γ₁.envPlayer (ρ.diagram.fiber M)) where
  agents := rfl
  controls := fun p => by
    show Γ₁.diagram.classOf (ρ.diagram.fiber M) (ρ.diagram.hom.map p) ∈ envControls ↔ _
    rw [classOf_eq]
    rfl
  sees := fun p => by
    show Γ₁.diagram.classOf (ρ.diagram.fiber M) (ρ.diagram.hom.map p) ∈ envReads ↔ _
    rw [classOf_eq]
    rfl

section Transport
variable (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp Trace} {i₁ : Γ₁.Interp Trace}

/-- The traces of lifted statements: the traces that give a trace of the
statements in the first context. -/
theorem Context.Refinement.traces_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (ks : List Γ₀.K) :
    {t : Trace Γ₁.signature | Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (ks.map ρ.key)} =
      {t | t.restrict ρ.hom ∈
        {t₀ : Trace Γ₀.signature | Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts ks}} :=
  Set.ext fun t => ρ.holds_lift along ks t

/-- "`W` gives `S`" for lifted statements. -/
theorem Context.Refinement.implies_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (W S : List Γ₀.K) :
    {t : Trace Γ₁.signature | Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key) →
        Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (S.map ρ.key)} =
      {t | t.restrict ρ.hom ∈ {t₀ : Trace Γ₀.signature |
        Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W →
        Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts S}} :=
  Set.ext fun t => imp_congr (ρ.holds_lift along W t) (ρ.holds_lift along S t)

/-- "`W ⇒ S` is realizable for the domains `M`", from a context to a finer
context. -/
theorem Context.Refinement.realizable_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (M : Finset Γ₀.diagram.Dom) (W S : List Γ₀.K)
    (h : (Γ₀.machinePlayer M).Realizable {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W →
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts S}) :
    (Γ₁.machinePlayer (ρ.diagram.fiber M)).Realizable {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key) →
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (S.map ρ.key)} := by
  rw [ρ.implies_lift along]
  exact (ρ.machineOver M).realizable_lift ρ.diagram.phenomenon_inj (e := false)
    (by simp [Context.machinePlayer]) h

/-- The same, from the finer context. -/
theorem Context.Refinement.realizable_lower (along : Interpretation.Along ρ.hom i₀ i₁)
    (M : Finset Γ₀.diagram.Dom) (W S : List Γ₀.K)
    (h : (Γ₁.machinePlayer (ρ.diagram.fiber M)).Realizable {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key) →
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (S.map ρ.key)}) :
    (Γ₀.machinePlayer M).Realizable {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W →
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts S} := by
  rw [ρ.implies_lift along] at h
  exact (ρ.machineOver M).realizable_lower ρ.diagram.phenomenon_inj (e := false)
    (by simp [Context.machinePlayer]) h

/-- "`W` is receptive for the other side, apart from the first state", from a
context to a finer context. -/
theorem Context.Refinement.receptive_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (M : Finset Γ₀.diagram.Dom) (W : List Γ₀.K)
    (h : (Γ₀.envPlayer M).Receptive (Game.fromInit {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W})) :
    (Γ₁.envPlayer (ρ.diagram.fiber M)).Receptive (Game.fromInit {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key)}) := by
  rw [ρ.traces_lift along, Game.fromInit_restrict ρ.diagram.phenomenon_inj]
  exact (ρ.envOver M).receptive_lift ρ.diagram.phenomenon_inj h

/-- The same, from the finer context. -/
theorem Context.Refinement.receptive_lower (along : Interpretation.Along ρ.hom i₀ i₁)
    (M : Finset Γ₀.diagram.Dom) (W : List Γ₀.K)
    (h : (Γ₁.envPlayer (ρ.diagram.fiber M)).Receptive (Game.fromInit {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key)})) :
    (Γ₀.envPlayer M).Receptive (Game.fromInit {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W}) := by
  rw [ρ.traces_lift along, Game.fromInit_restrict ρ.diagram.phenomenon_inj] at h
  exact (ρ.envOver M).receptive_lower ρ.diagram.phenomenon_inj h

/-- "Some play satisfies `W`", from a context to a finer context. -/
theorem Context.Refinement.hasPlay_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (M : Finset Γ₀.diagram.Dom) (W : List Γ₀.K)
    (h : (Γ₀.envPlayer M).HasPlay {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W}) :
    (Γ₁.envPlayer (ρ.diagram.fiber M)).HasPlay {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key)} := by
  rw [ρ.traces_lift along]
  exact (ρ.envOver M).hasPlay_lift ρ.diagram.phenomenon_inj h

/-- The same, from the finer context. -/
theorem Context.Refinement.hasPlay_lower (along : Interpretation.Along ρ.hom i₀ i₁)
    (M : Finset Γ₀.diagram.Dom) (W : List Γ₀.K)
    (h : (Γ₁.envPlayer (ρ.diagram.fiber M)).HasPlay {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key)}) :
    (Γ₀.envPlayer M).HasPlay {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W} := by
  rw [ρ.traces_lift along] at h
  exact (ρ.envOver M).hasPlay_lower h

/-- "The statements are closed under stuttering", from a context to a finer
context. -/
theorem Context.Refinement.closed_lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (W : List Γ₀.K)
    (h : StutterClosed {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W}) :
    StutterClosed {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key)} := by
  rw [ρ.traces_lift along]
  exact h.restrict ρ.hom

/-- The same, from the finer context. -/
theorem Context.Refinement.closed_lower (along : Interpretation.Along ρ.hom i₀ i₁)
    (W : List Γ₀.K)
    (h : StutterClosed {t : Trace Γ₁.signature |
      Holds (⟨i₁, t⟩ : Γ₁.Model Trace) Γ₁.stmts (W.map ρ.key)}) :
    StutterClosed {t₀ : Trace Γ₀.signature |
      Holds (⟨i₀, t₀⟩ : Γ₀.Model Trace) Γ₀.stmts W} := by
  rw [ρ.traces_lift along] at h
  exact h.of_restrict ρ.hom ρ.diagram.phenomenon_inj

end Transport

/-! ## The side claims -/

/-- A side claim of the game form. See the header of this file. -/
inductive GameSide (Γ : Context F) where
  /-- The domain knowledge of `P` is receptive for the environment of `P`,
  apart from its condition on the first state, and some play that respects
  control satisfies it. The domain knowledge and the specification `S` are
  closed under stuttering. -/
  | receptive (P : Problem Γ) (S : Solution Γ.K)
  /-- The domains `removed` have a strategy that wins `G.W ⇒ S`. -/
  | parts (G : Problem Γ) (removed : Finset Γ.diagram.Dom) (S : Solution Γ.K)
  deriving DecidableEq

namespace GameSide

/-- The problem of a side claim. -/
def problem : GameSide Γ → Problem Γ
  | receptive P _ => P
  | parts G _ _ => G

/-- The statements of a side claim. -/
def solution : GameSide Γ → Solution Γ.K
  | receptive _ S => S
  | parts _ _ S => S

/-- The name of the kind of a side claim, for a report. -/
def name : GameSide Γ → String
  | receptive _ _ => "receptive for the environment, with a play, and closed under stuttering"
  | parts _ _ _ => "realizable for the parts"

/-- A side claim as one line of a report. -/
def text : GameSide Γ → String → String → Option String
  | receptive _ _, _, _ => none
  | parts _ _ _, problem, statements =>
    some s!"the parts that leave the machine of {problem} have a strategy for {statements}"

/-- The meaning of a side claim, at one interpretation. -/
def holdsAt (i : Γ.Interp Trace) : GameSide Γ → Prop
  | receptive P S => P.envPlayer.Receptive (Game.fromInit (P.knowledge i)) ∧
      P.envPlayer.HasPlay (P.knowledge i) ∧
      StutterClosed (P.knowledge i) ∧ StutterClosed (S.traces i)
  | parts G removed S =>
    (Γ.machinePlayer removed).Realizable {t | t ∈ G.knowledge i → t ∈ S.traces i}

/-- A side claim, as a side claim of a finer context. -/
def lift (ρ : Context.Refinement Γ₀ Γ₁) : GameSide Γ₀ → GameSide Γ₁
  | receptive P S => receptive (P.lift ρ) (S.lift ρ)
  | parts G removed S => parts (G.lift ρ) (ρ.diagram.fiber removed) (S.lift ρ)

end GameSide

/-! ## The laws -/

/-- Law 2, from a context to a finer context. -/
theorem Solution.GameConsistentAt.lift (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp Trace}
    {i₁ : Γ₁.Interp Trace} {P : Problem Γ₀} {Sol : Solution Γ₀.K}
    (along : Interpretation.Along ρ.hom i₀ i₁) (h : Sol.GameConsistentAt P i₀) :
    (Sol.lift ρ).GameConsistentAt (P.lift ρ) i₁ :=
  ⟨ρ.realizable_lift along P.machine P.W Sol.S h.machine,
    ρ.receptive_lift along P.machine P.W h.environment,
    ρ.hasPlay_lift along P.machine P.W h.play,
    ρ.closed_lift along P.W h.knowledgeClosed,
    ρ.closed_lift along Sol.S h.solutionClosed⟩

/-- Law 2, from the finer context. -/
theorem Solution.GameConsistentAt.of_lift (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp Trace}
    {i₁ : Γ₁.Interp Trace} {P : Problem Γ₀} {Sol : Solution Γ₀.K}
    (along : Interpretation.Along ρ.hom i₀ i₁) (h : (Sol.lift ρ).GameConsistentAt (P.lift ρ) i₁) :
    Sol.GameConsistentAt P i₀ :=
  ⟨ρ.realizable_lower along P.machine P.W Sol.S h.machine,
    ρ.receptive_lower along P.machine P.W h.environment,
    ρ.hasPlay_lower along P.machine P.W h.play,
    ρ.closed_lower along P.W h.knowledgeClosed,
    ρ.closed_lower along Sol.S h.solutionClosed⟩

omit [Subst F Trace] in
/-- Law 1: the check reads only the machine and the traces of `W` and `S`. -/
theorem Solution.GameConsistentAt.same {H L : Problem Γ} {Sol : Solution Γ.K} {i : Γ.Interp Trace}
    (machine : H.machine = L.machine)
    (hW : ∀ t : Trace Γ.signature, Holds (⟨i, t⟩ : Γ.Model Trace) Γ.stmts H.W ↔
      Holds (⟨i, t⟩ : Γ.Model Trace) Γ.stmts L.W)
    (h : Sol.GameConsistentAt L i) : Sol.GameConsistentAt H i := by
  have e : H.knowledge i = L.knowledge i := Set.ext hW
  refine ⟨?_, ?_, ?_, e ▸ h.knowledgeClosed, h.solutionClosed⟩
  · show (Γ.machinePlayer H.machine).Realizable _
    rw [machine, e]
    exact h.machine
  · show (Γ.envPlayer H.machine).Receptive _
    rw [machine, e]
    exact h.environment
  · show (Γ.envPlayer H.machine).HasPlay _
    rw [machine, e]
    exact h.play

omit [Subst F Trace] in
/-- Law 3. `L` has a smaller machine than `G`, and the specification `D` of
`G` as its requirements. If `S` is adequate and consistent for `L`, and the
parts that leave the machine have a strategy that wins `G.W ⇒ L.W`, a
strategy of the machine of `G` wins `G.W ⇒ D`. (AL93, Proposition 11, and
Proposition 3.) -/
theorem Solution.GameConsistentAt.below (G L : Problem Γ) (D S : Solution Γ.K)
    (i : Γ.Interp Trace) (hR : L.R = D.S) (sub : L.machine ⊆ G.machine)
    (adequate : S.AdequateAt L i) (consistent : S.GameConsistentAt L i)
    (part : (Γ.machinePlayer (G.machine \ L.machine)).Realizable
      {t | t ∈ G.knowledge i → t ∈ L.knowledge i})
    (goal : G.envPlayer.Receptive (Game.fromInit (G.knowledge i)))
    (play : G.envPlayer.HasPlay (G.knowledge i))
    (knowledgeClosed : StutterClosed (G.knowledge i))
    (solutionClosed : StutterClosed (D.traces i)) :
    D.GameConsistentAt G i := by
  refine ⟨?_, goal, play, knowledgeClosed, solutionClosed⟩
  have controls : (Γ.machinePlayer G.machine).controls =
      (Γ.machinePlayer L.machine).controls ∪
        (Γ.machinePlayer (G.machine \ L.machine)).controls := by
    ext p
    show Γ.diagram.classOf _ p ∈ machineControls ↔
      Γ.diagram.classOf _ p ∈ machineControls ∨ Γ.diagram.classOf _ p ∈ machineControls
    simp only [ContextDiagram.classOf_mem_machineControls, Finset.mem_sdiff]
    constructor
    · intro h
      by_cases hL : Γ.diagram.controller p ∈ L.machine
      · exact Or.inl hL
      · exact Or.inr ⟨h, hL⟩
    · rintro (h | h)
      · exact sub h
      · exact h.1
  have disjoint : ∀ p, p ∈ (Γ.machinePlayer L.machine).controls →
      p ∈ (Γ.machinePlayer (G.machine \ L.machine)).controls → False := by
    intro p h₁ h₂
    have h₁' := (Γ.diagram.classOf_mem_machineControls _ p).mp h₁
    have h₂' := (Γ.diagram.classOf_mem_machineControls _ p).mp h₂
    exact (Finset.mem_sdiff.mp h₂').2 h₁'
  have both := Game.Player.realizable_join (X := Γ.machinePlayer G.machine) rfl rfl rfl
    controls disjoint
    (fun p hp => (Γ.diagram.classOf_narrow sub p).2.2 hp)
    (fun p hp => (Γ.diagram.classOf_narrow Finset.sdiff_subset p).2.2 hp)
    consistent.machine part
  refine both.mono fun t ht hG => ?_
  have hL := ht.2 hG
  have hS := ht.1 hL
  exact fun k hk => adequate k (hR ▸ hk) t ((holds_union _ _ _ _).mpr ⟨hL, hS⟩)

/-! ## The instance -/

/-- The game form of "consistent", for traces. See the header of this
file. -/
def ConsistencyNotion.game : ConsistencyNotion F Trace where
  name := "consistent in the game form"
  check := fun P S i => S.GameConsistentAt P i
  Side := GameSide
  sideEq := fun _ => inferInstance
  sideHolds := fun i s => s.holdsAt i
  sideProblem := GameSide.problem
  sideSolution := GameSide.solution
  sideName := GameSide.name
  sideText := GameSide.text
  same := fun _ _ _ _ machine hW h => h.same machine hW
  lift := fun ρ _ _ _ _ along h => h.lift ρ along
  ofLift := fun ρ _ _ _ _ along h => h.of_lift ρ along
  sideLift := GameSide.lift
  sideLift_problem := fun _ s => by cases s <;> rfl
  sideLift_holds := fun ρ _ _ s along h => by
    cases s with
    | receptive P S =>
      exact ⟨ρ.receptive_lift along P.machine P.W h.1, ρ.hasPlay_lift along P.machine P.W h.2.1,
        ρ.closed_lift along P.W h.2.2.1, ρ.closed_lift along S.S h.2.2.2⟩
    | parts G removed S => exact ρ.realizable_lift along removed G.W S.S h
  narrowOK := fun _ _ => True
  narrowDec := fun _ _ => inferInstanceAs (Decidable True)
  goalSide := fun G D => .receptive G D
  partSide := fun G L => .parts G (G.machine \ L.machine) ⟨L.name, L.W⟩
  assumeSide := fun G L => .parts G (G.machine \ L.machine) ⟨L.name, L.W⟩
  assume_part := fun _ _ _ h => h
  goalSide_lift := fun _ _ _ => rfl
  below := fun G L D S i hR sub _ _ adequate consistent part goal =>
    Solution.GameConsistentAt.below G L D S i hR sub adequate consistent part goal.1 goal.2.1
      goal.2.2.1 goal.2.2.2

end
