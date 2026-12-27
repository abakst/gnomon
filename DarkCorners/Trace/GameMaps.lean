module

public import DarkCorners.Trace.Game

/-!
# Strategies along a map

A strategy of one game gives a strategy of a second game, in three cases.
The game form of the consistency check uses them for its properties
(`DarkCorners.Trace.GameConsistency`).

1. **The same game for a player that sees more** (`Strategy.cast`).
2. **Other names for the agents.** A map `h` of the agents gives the player
   `X.comap h`. A strategy of `X` gives a strategy of `X.comap h`
   (`Strategy.comap`), and a strategy of `X.comap h` gives a strategy of `X`
   (`Strategy.rename`). In the words of AL93 (section 2): a property that
   does not read the agents is μ-abstract, and for one specification two
   agents are sufficient.
3. **More phenomena.** A map `φ` of phenomena, from a signature `S` to a
   signature `S'` with more phenomena. A strategy over `S` gives a strategy
   over `S'` (`Strategy.lift`), and a strategy over `S'` gives a strategy
   over `S` (`Strategy.lower`). `Strategy.lower` is the construction of the
   proof of Proposition 10 of AL93: the strategy over `S` keeps the values of
   the other phenomena as its internal state.

Source: M. Abadi and L. Lamport, "Composing Specifications", ACM TOPLAS 15(1),
1993 (AL93).
-/

@[expose] public section

open Classical

noncomputable section

namespace Game

variable {Sig : Signature} {A A' : Type}

/-! ## A player that sees more -/

theorem Player.sameMove_of_controls {X Y : Player Sig A} (h : Y.controls ⊆ X.controls)
    {m m' : Option (A × State Sig)} (hm : X.SameMove m m') : Y.SameMove m m' := by
  cases m with
  | none =>
    cases m' with
    | none => trivial
    | some m' => exact False.elim hm
  | some m =>
    cases m' with
    | none => exact False.elim hm
    | some m' => exact ⟨hm.1, fun p hp => hm.2 p (h hp)⟩

/-- A strategy of `X`, as a strategy of a player with the same agents and the
same control, that sees more. -/
def Strategy.cast {X : Player Sig A} (f : Strategy X) {Y : Player Sig A}
    (ha : Y.agents = X.agents) (hc : Y.controls = X.controls) (hs : X.sees ⊆ Y.sees) :
    Strategy Y where
  move := f.move
  agent_mem := fun h => ha ▸ f.agent_mem h
  sameMove := fun h =>
    Player.sameMove_of_controls (le_of_eq hc)
      (f.sameMove (Player.sameView_mono (le_of_eq ha.symm) hs h))

theorem Strategy.cast_fairOutcomes {X : Player Sig A} (f : Strategy X) {Y : Player Sig A}
    (ha : Y.agents = X.agents) (hc : Y.controls = X.controls) (hs : X.sees ⊆ Y.sees)
    {σ : Play Sig A} (h : σ ∈ (f.cast ha hc hs).fairOutcomes) : σ ∈ f.fairOutcomes := by
  obtain ⟨hl, ho, hf⟩ := h
  refine ⟨fun m => ?_, fun m hm => ?_, fun n => ?_⟩
  · have := hl m
    simp only [Player.StepOK, ha, hc] at this
    exact this
  · obtain ⟨s, hs', hc'⟩ := ho m (ha ▸ hm)
    exact ⟨s, hs', fun p hp => hc' p (hc ▸ hp)⟩
  · obtain ⟨m, hm, hx⟩ := hf n
    exact ⟨m, hm, hx.imp (fun h' => ha ▸ h') id⟩

/-! ## Other names for the agents -/

/-- The prefix with the agent `h a` for each agent `a`. -/
def Prefix.map (h : A' → A) : Prefix Sig A' → Prefix Sig A
  | .init s => .init s
  | .step ρ a s => .step (ρ.map h) (h a) s

@[simp] theorem Prefix.last_map (h : A' → A) (ρ : Prefix Sig A') : (ρ.map h).last = ρ.last := by
  cases ρ <;> rfl

/-- The play with the agent `h a` for each agent `a`. -/
def Play.map (h : A' → A) (σ : Play Sig A') : Play Sig A :=
  ⟨σ.state, fun n => h (σ.agent n)⟩

theorem Play.take_map (h : A' → A) (σ : Play Sig A') (m : Nat) :
    (σ.map h).take m = (σ.take m).map h := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show Prefix.step _ _ _ = Prefix.step _ _ _
    rw [ih]
    rfl

/-- The player `X`, for agents with other names: `a` is an agent of the
player if `h a` is an agent of `X`. -/
def Player.comap (X : Player Sig A) (h : A' → A) : Player Sig A' where
  agents := h ⁻¹' X.agents
  controls := X.controls
  sees := X.sees
  controls_sees := X.controls_sees

theorem Player.sameView_map (X : Player Sig A) (h : A' → A) {ρ ρ' : Prefix Sig A'}
    (hv : (X.comap h).SameView ρ ρ') : X.SameView (ρ.map h) (ρ'.map h) := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' => exact hv
    | step ρ' a' s' => exact False.elim hv
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim hv
    | step ρ' a' s' =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
      exact ⟨ih h₁, h₂, fun ha => congrArg h (h₃ ha), h₄⟩

namespace Strategy

variable {X : Player Sig A}

/-- A strategy of `X`, as a strategy for agents with other names. `k` gives a
name to each agent of `X`. -/
def comap (f : Strategy X) (h : A' → A) (k : A → A') (hk : ∀ a ∈ X.agents, h (k a) = a) :
    Strategy (X.comap h) where
  move := fun ρ => (f.move (ρ.map h)).map fun m => (k m.1, m.2)
  agent_mem := by
    intro ρ m hm
    obtain ⟨m₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hm
    show h (k m₀.1) ∈ X.agents
    rw [hk _ (f.agent_mem h₀)]
    exact f.agent_mem h₀
  sameMove := by
    intro ρ ρ' hv
    have s := f.sameMove (X.sameView_map h hv)
    cases h₁ : f.move (ρ.map h) with
    | none =>
      cases h₂ : f.move (ρ'.map h) with
      | none => trivial
      | some m' => rw [h₁, h₂] at s; exact False.elim s
    | some m =>
      cases h₂ : f.move (ρ'.map h) with
      | none => rw [h₁, h₂] at s; exact False.elim s
      | some m' =>
        rw [h₁, h₂] at s
        exact ⟨congrArg k s.1, s.2⟩

/-- A fair outcome of the strategy with other names is, with the names of
`X`, a fair outcome of the strategy. -/
theorem comap_fairOutcomes (f : Strategy X) (h : A' → A) (k : A → A')
    (hk : ∀ a ∈ X.agents, h (k a) = a) {σ : Play Sig A'}
    (hσ : σ ∈ (f.comap h k hk).fairOutcomes) : σ.map h ∈ f.fairOutcomes := by
  obtain ⟨hl, ho, hf⟩ := hσ
  refine ⟨fun m => hl m, fun m hm => ?_, fun n => ?_⟩
  · obtain ⟨s, hs, hc⟩ := ho m hm
    obtain ⟨m₀, h₀, he⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    refine ⟨s, ?_, hc⟩
    rw [Play.take_map, h₀]
    have : m₀.1 = h (σ.agent m) := by rw [← e₁, hk _ (f.agent_mem h₀)]
    exact congrArg some (Prod.ext this e₂)
  · obtain ⟨m, hm, hx⟩ := hf n
    refine ⟨m, hm, hx.imp id fun hn => ?_⟩
    rw [Play.take_map]
    exact Option.map_eq_none_iff.mp hn

variable {h : A' → A}

/-- The agent with the other names, for a step of the agent `a` after the
prefix `ρ'`: the agent of the move of the strategy, or `k a`. -/
def renameAgent (g : Strategy (X.comap h)) (k : A → A') (ρ' : Prefix Sig A') (a : A) : A' :=
  if a ∈ X.agents then
    match g.move ρ' with
    | some m => m.1
    | none => k a
  else k a

/-- A prefix with the other names: each step of the player has the agent of
the move of the strategy. -/
def renamePrefix (g : Strategy (X.comap h)) (k : A → A') : Prefix Sig A → Prefix Sig A'
  | .init s => .init s
  | .step ρ a s => .step (renamePrefix g k ρ) (renameAgent g k (renamePrefix g k ρ) a) s

@[simp] theorem last_renamePrefix (g : Strategy (X.comap h)) (k : A → A') (ρ : Prefix Sig A) :
    (renamePrefix g k ρ).last = ρ.last := by
  cases ρ <;> rfl

theorem sameView_renamePrefix (g : Strategy (X.comap h)) (k : A → A') (hk : ∀ a, h (k a) = a)
    {ρ ρ' : Prefix Sig A} (hv : X.SameView ρ ρ') :
    (X.comap h).SameView (renamePrefix g k ρ) (renamePrefix g k ρ') := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' => exact hv
    | step ρ' a' s' => exact False.elim hv
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim hv
    | step ρ' a' s' =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
      have hv' := ih h₁
      refine ⟨hv', ?_⟩
      by_cases ha : a ∈ X.agents
      · -- A step of the player: the two moves have the same agent.
        have ha' : a' ∈ X.agents := h₂.mp ha
        have e : renameAgent g k (renamePrefix g k ρ) a =
            renameAgent g k (renamePrefix g k ρ') a' := by
          have s := g.sameMove hv'
          simp only [renameAgent, ha, ha', ite_true]
          cases e₁ : g.move (renamePrefix g k ρ) with
          | none =>
            cases e₂ : g.move (renamePrefix g k ρ') with
            | none => exact congrArg k (h₃ ha)
            | some m' => rw [e₁, e₂] at s; exact False.elim s
          | some m =>
            cases e₂ : g.move (renamePrefix g k ρ') with
            | none => rw [e₁, e₂] at s; exact False.elim s
            | some m' => rw [e₁, e₂] at s; exact s.1
        rw [e]
        exact ⟨Iff.rfl, fun _ => rfl, h₄⟩
      · -- A step of the other side: neither name is a name of the player.
        have ha' : a' ∉ X.agents := fun h' => ha (h₂.mpr h')
        have n₁ : renameAgent g k (renamePrefix g k ρ) a ∉ (X.comap h).agents := by
          simp only [renameAgent, ha, ite_false]
          show h (k a) ∉ X.agents
          rw [hk]
          exact ha
        have n₂ : renameAgent g k (renamePrefix g k ρ') a' ∉ (X.comap h).agents := by
          simp only [renameAgent, ha', ite_false]
          show h (k a') ∉ X.agents
          rw [hk]
          exact ha'
        exact ⟨⟨fun h' => absurd h' n₁, fun h' => absurd h' n₂⟩, fun h' => absurd h' n₁, h₄⟩

/-- A strategy for agents with other names, as a strategy of `X`. `k` gives a
name to each agent. -/
def rename (g : Strategy (X.comap h)) (k : A → A') (hk : ∀ a, h (k a) = a) : Strategy X where
  move := fun ρ => (g.move (renamePrefix g k ρ)).map fun m => (h m.1, m.2)
  agent_mem := by
    intro ρ m hm
    obtain ⟨m₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact g.agent_mem h₀
  sameMove := by
    intro ρ ρ' hv
    have s := g.sameMove (sameView_renamePrefix g k hk hv)
    cases h₁ : g.move (renamePrefix g k ρ) with
    | none =>
      cases h₂ : g.move (renamePrefix g k ρ') with
      | none => trivial
      | some m' => rw [h₁, h₂] at s; exact False.elim s
    | some m =>
      cases h₂ : g.move (renamePrefix g k ρ') with
      | none => rw [h₁, h₂] at s; exact False.elim s
      | some m' =>
        rw [h₁, h₂] at s
        exact ⟨congrArg h s.1, s.2⟩

/-- Each fair outcome of the strategy `g.rename` has other names for its
agents, with which it is a fair outcome of `g`. The states are the same. -/
theorem rename_fairOutcomes (g : Strategy (X.comap h)) (k : A → A') (hk : ∀ a, h (k a) = a)
    {σ : Play Sig A} (hσ : σ ∈ (g.rename k hk).fairOutcomes) :
    ∃ σ' : Play Sig A', σ' ∈ g.fairOutcomes ∧ σ'.state = σ.state := by
  obtain ⟨hl, ho, hf⟩ := hσ
  let σ' : Play Sig A' :=
    ⟨σ.state, fun n => renameAgent g k (renamePrefix g k (σ.take n)) (σ.agent n)⟩
  have take : ∀ n, σ'.take n = renamePrefix g k (σ.take n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show Prefix.step _ _ _ = Prefix.step _ _ _
      rw [ih]
  -- With the names of `X`, the agents are the agents of `σ`.
  have agent : ∀ n, h (σ'.agent n) = σ.agent n := by
    intro n
    show h (renameAgent g k (renamePrefix g k (σ.take n)) (σ.agent n)) = σ.agent n
    by_cases ha : σ.agent n ∈ X.agents
    · obtain ⟨s, hs, -⟩ := ho n ha
      obtain ⟨m₀, h₀, he⟩ := Option.map_eq_some_iff.mp hs
      simp only [renameAgent, ha, ite_true, h₀]
      exact (Prod.mk.inj he).1
    · simp only [renameAgent, ha, ite_false]
      exact hk _
  refine ⟨σ', ⟨fun m => ?_, fun m hm => ?_, fun n => ?_⟩, rfl⟩
  · have := hl m
    show X.StepOK (h (σ'.agent m)) _ _
    rw [agent]
    exact this
  · have hm' : σ.agent m ∈ X.agents := by
      rw [← agent]
      exact hm
    obtain ⟨s, hs, hc⟩ := ho m hm'
    obtain ⟨m₀, h₀, he⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨s, ?_, hc⟩
    rw [take, h₀]
    have e : σ'.agent m = m₀.1 := by
      show renameAgent g k (renamePrefix g k (σ.take m)) (σ.agent m) = m₀.1
      simp only [renameAgent, hm', ite_true, h₀]
    exact congrArg some (Prod.ext e.symm (Prod.mk.inj he).2)
  · obtain ⟨m, hm, hx⟩ := hf n
    refine ⟨m, hm, hx.imp (fun h' => ?_) (fun h' => ?_)⟩
    · show h (σ'.agent m) ∈ X.agents
      rw [agent]
      exact h'
    · rw [take]
      exact Option.map_eq_none_iff.mp h'

end Strategy

/-! ## More phenomena -/

section Phenomena

variable {S S' : Signature} (φ : S.Hom S') (hφ : Function.Injective φ.map)

theorem State.restrict_eq_iff (s s' : State S') (p : S.Phenomenon) :
    s.restrict φ p = s'.restrict φ p ↔ s (φ.map p) = s' (φ.map p) :=
  cast_inj (φ.denotation p)

theorem State.restrict_extend (s : State S) (b : State S') :
    (s.extend φ hφ b).restrict φ = s := by
  funext p
  simp [State.restrict, State.extend_image φ hφ]

/-- A phenomenon of `S'` is an image, or it is not in the image. -/
theorem image_or_fresh (q : S'.Phenomenon) :
    (∃ p, φ.map p = q) ∨ q ∉ Finset.univ.image φ.map := by
  by_cases h : ∃ p, φ.map p = q
  · exact Or.inl h
  · exact Or.inr fun hq => h (by
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp⟩)

/-- Two states of `S'` are equal if they are equal at each image and at each
other phenomenon. -/
theorem State.ext_image {s s' : State S'} (h₁ : s.restrict φ = s'.restrict φ)
    (h₂ : ∀ q, q ∉ Finset.univ.image φ.map → s q = s' q) : s = s' := by
  funext q
  rcases image_or_fresh φ q with ⟨p, rfl⟩ | hq
  · exact (State.restrict_eq_iff φ s s' p).mp (congrFun h₁ p)
  · exact h₂ q hq

theorem State.extend_restrict (s : State S') : (s.restrict φ).extend φ hφ s = s :=
  State.ext_image φ (State.restrict_extend φ hφ _ _)
    (fun q hq => State.extend_fresh φ hφ _ _ q hq)

theorem State.extend_congr (s : State S) {b b' : State S'}
    (h : ∀ q, q ∉ Finset.univ.image φ.map → b q = b' q) :
    s.extend φ hφ b = s.extend φ hφ b' :=
  State.ext_image φ (by rw [State.restrict_extend, State.restrict_extend])
    (fun q hq => by rw [State.extend_fresh φ hφ _ _ q hq, State.extend_fresh φ hφ _ _ q hq, h q hq])

/-- The prefix over `S` that reads each phenomenon at its image. -/
def Prefix.restrict : Prefix S' A → Prefix S A
  | .init s => .init (s.restrict φ)
  | .step ρ a s => .step (restrict ρ) a (s.restrict φ)

@[simp] theorem Prefix.last_restrict (ρ : Prefix S' A) :
    (ρ.restrict φ).last = ρ.last.restrict φ := by
  cases ρ <;> rfl

/-- The play over `S` that reads each phenomenon at its image. -/
def Play.restrict (σ : Play S' A) : Play S A :=
  ⟨σ.state.restrict φ, σ.agent⟩

theorem Play.take_restrict (σ : Play S' A) (m : Nat) :
    (σ.restrict φ).take m = (σ.take m).restrict φ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show Prefix.step _ _ _ = Prefix.step _ _ _
    rw [ih]
    rfl

/-- The player `X₁` over `S'` is the player `X₀` over `S`, with more
phenomena: the same agents, and an image is controlled or seen exactly when
its phenomenon is. -/
structure Player.Over (X₀ : Player S A) (X₁ : Player S' A) : Prop where
  agents : X₁.agents = X₀.agents
  controls : ∀ p, φ.map p ∈ X₁.controls ↔ p ∈ X₀.controls
  sees : ∀ p, φ.map p ∈ X₁.sees ↔ p ∈ X₀.sees

variable {φ} {X₀ : Player S A} {X₁ : Player S' A}

theorem Player.Over.sameView (O : Player.Over φ X₀ X₁) {ρ ρ' : Prefix S' A}
    (h : X₁.SameView ρ ρ') : X₀.SameView (ρ.restrict φ) (ρ'.restrict φ) := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' =>
      exact fun p hp => (State.restrict_eq_iff φ s s' p).mpr (h _ ((O.sees p).mpr hp))
    | step ρ' a' s' => exact False.elim h
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim h
    | step ρ' a' s' =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      rw [O.agents] at h₂ h₃
      exact ⟨ih h₁, h₂, h₃,
        fun p hp => (State.restrict_eq_iff φ s s' p).mpr (h₄ _ ((O.sees p).mpr hp))⟩

/-- A play over `S'` that respects control gives a play over `S` that
respects control. -/
theorem Player.Over.legal (O : Player.Over φ X₀ X₁) {τ : Play S' A} (h : X₁.Legal τ) :
    X₀.Legal (τ.restrict φ) := by
  intro m
  refine ⟨fun ha p hp => ?_, fun ha p hp => ?_⟩
  · exact (State.restrict_eq_iff φ _ _ p).mpr
      ((h m).1 (O.agents ▸ ha) _ (fun h' => hp ((O.controls p).mp h')))
  · exact (State.restrict_eq_iff φ _ _ p).mpr
      ((h m).2 (fun h' => ha (O.agents ▸ h')) _ ((O.controls p).mpr hp))

namespace Strategy

/-- A strategy over `S`, as a strategy over `S'`. A move gives each image the
value of the move over `S`. For the other phenomena it follows the play
`seed`, while the view is the view of `seed`; after that it does not change
them. -/
def lift (f₀ : Strategy X₀) (O : Player.Over φ X₀ X₁) (hφ : Function.Injective φ.map)
    (seed : Play S' A) : Strategy X₁ where
  move := fun ρ => (f₀.move (ρ.restrict φ)).map fun m =>
    (m.1, m.2.extend φ hφ
      (if X₁.SameView ρ (seed.take ρ.length) then seed.state (ρ.length + 1) else ρ.last))
  agent_mem := by
    intro ρ m hm
    obtain ⟨m₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact O.agents ▸ f₀.agent_mem h₀
  sameMove := by
    intro ρ ρ' hv
    have s := f₀.sameMove (O.sameView hv)
    have hl := X₁.sameView_length hv
    have hc : X₁.SameView ρ (seed.take ρ.length) ↔ X₁.SameView ρ' (seed.take ρ'.length) := by
      rw [← hl]
      exact ⟨fun h' => X₁.sameView_trans (X₁.sameView_symm hv) h',
        fun h' => X₁.sameView_trans hv h'⟩
    cases h₁ : f₀.move (ρ.restrict φ) with
    | none =>
      cases h₂ : f₀.move (ρ'.restrict φ) with
      | none => trivial
      | some m' => rw [h₁, h₂] at s; exact False.elim s
    | some m =>
      cases h₂ : f₀.move (ρ'.restrict φ) with
      | none => rw [h₁, h₂] at s; exact False.elim s
      | some m' =>
        rw [h₁, h₂] at s
        refine ⟨s.1, fun q hq => ?_⟩
        show (m.2.extend φ hφ _) q = (m'.2.extend φ hφ _) q
        rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
        · rw [State.extend_image φ hφ, State.extend_image φ hφ, s.2 p ((O.controls p).mp hq)]
        · rw [State.extend_fresh φ hφ _ _ q hfresh, State.extend_fresh φ hφ _ _ q hfresh]
          by_cases hcond : X₁.SameView ρ (seed.take ρ.length)
          · rw [ite_eq_left hcond, ite_eq_left (hc.mp hcond), hl]
          · rw [ite_eq_right hcond, ite_eq_right (fun h' => hcond (hc.mpr h'))]
            exact X₁.sameView_last hv q (X₁.controls_sees hq)

/-- A fair outcome of the lifted strategy gives a fair outcome of the
strategy. -/
theorem lift_fairOutcomes (f₀ : Strategy X₀) (O : Player.Over φ X₀ X₁)
    (hφ : Function.Injective φ.map) (seed : Play S' A) {τ : Play S' A}
    (hτ : τ ∈ (f₀.lift O hφ seed).fairOutcomes) : τ.restrict φ ∈ f₀.fairOutcomes := by
  obtain ⟨hl, ho, hf⟩ := hτ
  refine ⟨O.legal hl, fun m hm => ?_, fun n => ?_⟩
  · obtain ⟨s, hs, hc⟩ := ho m (O.agents ▸ hm)
    obtain ⟨m₀, h₀, he⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    refine ⟨m₀.2, ?_, fun p hp => ?_⟩
    · rw [Play.take_restrict, h₀]
      exact congrArg some (Prod.ext e₁ rfl)
    · show (τ.state (m + 1)).restrict φ p = m₀.2 p
      have := hc _ ((O.controls p).mpr hp)
      rw [← e₂] at this
      have e : (τ.state (m + 1)).restrict φ p = (m₀.2.extend φ hφ _).restrict φ p :=
        (State.restrict_eq_iff φ _ _ p).mpr this
      rw [e, State.restrict_extend]
  · obtain ⟨m, hm, hx⟩ := hf n
    refine ⟨m, hm, hx.imp (fun h' => O.agents ▸ h') (fun h' => ?_)⟩
    rw [Play.take_restrict]
    exact Option.map_eq_none_iff.mp h'

/-- The play `seed` is a fair outcome of the strategy lifted with `seed`, if
it respects control and gives a fair outcome of the strategy. -/
theorem seed_mem_lift (f₀ : Strategy X₀) (O : Player.Over φ X₀ X₁)
    (hφ : Function.Injective φ.map) {seed : Play S' A} (hl : X₁.Legal seed)
    (h : seed.restrict φ ∈ f₀.fairOutcomes) : seed ∈ (f₀.lift O hφ seed).fairOutcomes := by
  obtain ⟨-, ho, hf⟩ := h
  refine ⟨hl, fun m hm => ?_, fun n => ?_⟩
  · obtain ⟨s, hs, hc⟩ := ho m (O.agents ▸ hm)
    rw [Play.take_restrict] at hs
    refine ⟨_, by show Option.map _ _ = _; rw [hs]; rfl, fun q hq => ?_⟩
    show seed.state (m + 1) q = (s.extend φ hφ _) q
    rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
    · have := hc p ((O.controls p).mp hq)
      have e : (seed.state (m + 1)).restrict φ p = (s.extend φ hφ
          (if X₁.SameView (seed.take m) (seed.take (seed.take m).length) then
            seed.state ((seed.take m).length + 1) else (seed.take m).last)).restrict φ p := by
        rw [State.restrict_extend]
        exact this
      exact (State.restrict_eq_iff φ _ _ p).mp e
    · rw [State.extend_fresh φ hφ _ _ q hfresh, Play.length_take,
        ite_eq_left (X₁.sameView_refl _)]
  · obtain ⟨m, hm, hx⟩ := hf n
    refine ⟨m, hm, hx.imp (fun h' => O.agents ▸ h') (fun h' => ?_)⟩
    rw [Play.take_restrict] at h'
    show Option.map _ _ = none
    rw [h']
    rfl

/-- The values of the phenomena that are not images, after a step of the
agent `a` from the prefix `ρ₁`: a move of the strategy gives the values of
those that the player controls, and the others do not change. -/
def lowerBase (f₁ : Strategy X₁) (ρ₁ : Prefix S' A) (a : A) : State S' :=
  if a ∈ X₁.agents then
    match f₁.move ρ₁ with
    | some m => X₁.merge ρ₁.last m.2
    | none => ρ₁.last
  else ρ₁.last

/-- A prefix over `S`, as a prefix over `S'`. The first values of the other
phenomena are the values of `base`. After that, `lowerBase` gives them.
(AL93, proof of Proposition 10: the strategy keeps the internal state.) -/
def raise (f₁ : Strategy X₁) (hφ : Function.Injective φ.map) (base : State S') :
    Prefix S A → Prefix S' A
  | .init s => .init (s.extend φ hφ base)
  | .step ρ a s =>
    .step (raise f₁ hφ base ρ) a (s.extend φ hφ (lowerBase f₁ (raise f₁ hφ base ρ) a))

theorem sameView_raise (f₁ : Strategy X₁) (O : Player.Over φ X₀ X₁)
    (hφ : Function.Injective φ.map) (base : State S') {ρ ρ' : Prefix S A}
    (hv : X₀.SameView ρ ρ') : X₁.SameView (raise f₁ hφ base ρ) (raise f₁ hφ base ρ') := by
  induction ρ generalizing ρ' with
  | init s =>
    cases ρ' with
    | init s' =>
      intro q hq
      show (s.extend φ hφ base) q = (s'.extend φ hφ base) q
      rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
      · rw [State.extend_image φ hφ, State.extend_image φ hφ, hv p ((O.sees p).mp hq)]
      · rw [State.extend_fresh φ hφ _ _ q hfresh, State.extend_fresh φ hφ _ _ q hfresh]
    | step ρ' a' s' => exact False.elim hv
  | step ρ a s ih =>
    cases ρ' with
    | init s' => exact False.elim hv
    | step ρ' a' s' =>
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
      have hv' := ih h₁
      have last := X₁.sameView_last hv'
      refine ⟨hv', by rw [O.agents]; exact h₂, by rw [O.agents]; exact h₃, fun q hq => ?_⟩
      show (s.extend φ hφ _) q = (s'.extend φ hφ _) q
      rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
      · rw [State.extend_image φ hφ, State.extend_image φ hφ, h₄ p ((O.sees p).mp hq)]
      · rw [State.extend_fresh φ hφ _ _ q hfresh, State.extend_fresh φ hφ _ _ q hfresh]
        by_cases ha : a ∈ X₁.agents
        · have ha₀ : a ∈ X₀.agents := O.agents ▸ ha
          obtain rfl : a = a' := h₃ ha₀
          have sm := f₁.sameMove hv'
          simp only [lowerBase, ha, ite_true]
          cases e₁ : f₁.move (raise f₁ hφ base ρ) with
          | none =>
            cases e₂ : f₁.move (raise f₁ hφ base ρ') with
            | none => exact last q hq
            | some m' => rw [e₁, e₂] at sm; exact False.elim sm
          | some m =>
            cases e₂ : f₁.move (raise f₁ hφ base ρ') with
            | none => rw [e₁, e₂] at sm; exact False.elim sm
            | some m' =>
              rw [e₁, e₂] at sm
              show X₁.merge _ m.2 q = X₁.merge _ m'.2 q
              by_cases hqc : q ∈ X₁.controls
              · rw [X₁.merge_of_mem hqc, X₁.merge_of_mem hqc]
                exact sm.2 q hqc
              · rw [X₁.merge_of_not_mem hqc, X₁.merge_of_not_mem hqc]
                exact last q hq
        · have ha' : a' ∉ X₁.agents := by
            rw [O.agents] at ha ⊢
            exact fun h' => ha (h₂.mpr h')
          simp only [lowerBase, ha, ha', ite_false]
          exact last q hq

/-- A strategy over `S'`, as a strategy over `S`. (AL93, proof of
Proposition 10.) -/
def lower (f₁ : Strategy X₁) (O : Player.Over φ X₀ X₁) (hφ : Function.Injective φ.map)
    (base : State S') : Strategy X₀ where
  move := fun ρ => (f₁.move (raise f₁ hφ base ρ)).map fun m => (m.1, m.2.restrict φ)
  agent_mem := by
    intro ρ m hm
    obtain ⟨m₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact O.agents ▸ f₁.agent_mem h₀
  sameMove := by
    intro ρ ρ' hv
    have s := f₁.sameMove (sameView_raise f₁ O hφ base hv)
    cases h₁ : f₁.move (raise f₁ hφ base ρ) with
    | none =>
      cases h₂ : f₁.move (raise f₁ hφ base ρ') with
      | none => trivial
      | some m' => rw [h₁, h₂] at s; exact False.elim s
    | some m =>
      cases h₂ : f₁.move (raise f₁ hφ base ρ') with
      | none => rw [h₁, h₂] at s; exact False.elim s
      | some m' =>
        rw [h₁, h₂] at s
        exact ⟨s.1, fun p hp =>
          (State.restrict_eq_iff φ _ _ p).mpr (s.2 _ ((O.controls p).mpr hp))⟩

/-- Each fair outcome of the lowered strategy is what a fair outcome of the
strategy gives over `S`. -/
theorem lower_fairOutcomes (f₁ : Strategy X₁) (O : Player.Over φ X₀ X₁)
    (hφ : Function.Injective φ.map) (base : State S') {σ : Play S A}
    (hσ : σ ∈ (f₁.lower O hφ base).fairOutcomes) :
    ∃ τ : Play S' A, τ ∈ f₁.fairOutcomes ∧ τ.restrict φ = σ := by
  obtain ⟨hl, ho, hf⟩ := hσ
  let τ : Play S' A := ⟨fun n => (raise f₁ hφ base (σ.take n)).last, σ.agent⟩
  have take : ∀ n, τ.take n = raise f₁ hφ base (σ.take n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show Prefix.step _ _ _ = Prefix.step _ _ _
      rw [ih]
      rfl
  have state : ∀ n, τ.state (n + 1) =
      (σ.state (n + 1)).extend φ hφ (lowerBase f₁ (τ.take n) (σ.agent n)) := by
    intro n
    rw [take]
    rfl
  have restrict : ∀ n, (τ.state n).restrict φ = σ.state n := by
    intro n
    cases n with
    | zero => exact State.restrict_extend φ hφ _ _
    | succ n => rw [state, State.restrict_extend]
  have last : ∀ n, (τ.take n).last = τ.state n := fun n => Play.last_take τ n
  refine ⟨τ, ⟨fun m => ⟨fun ha q hq => ?_, fun ha q hq => ?_⟩, fun m hm => ?_, fun n => ?_⟩, ?_⟩
  · -- A step of the player changes only what the player controls.
    rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
    · have := (hl m).1 (O.agents ▸ ha) p (fun h' => hq ((O.controls p).mpr h'))
      rw [← restrict, ← restrict] at this
      exact (State.restrict_eq_iff φ _ _ p).mp this
    · rw [state, State.extend_fresh φ hφ _ _ q hfresh]
      have ha' : σ.agent m ∈ X₁.agents := ha
      simp only [lowerBase, ha', ite_true]
      cases e : f₁.move (τ.take m) with
      | none => exact congrFun (last m) q
      | some m₁ =>
        show X₁.merge _ m₁.2 q = _
        rw [X₁.merge_of_not_mem hq]
        exact congrFun (last m) q
  · -- A step of the other side does not change what the player controls.
    rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
    · have := (hl m).2 (fun h' => ha (O.agents ▸ h')) p ((O.controls p).mp hq)
      rw [← restrict, ← restrict] at this
      exact (State.restrict_eq_iff φ _ _ p).mp this
    · rw [state, State.extend_fresh φ hφ _ _ q hfresh]
      have ha' : σ.agent m ∉ X₁.agents := ha
      simp only [lowerBase, ha', ite_false]
      exact congrFun (last m) q
  · -- A step of the player is the move of the strategy.
    obtain ⟨s, hs, hc⟩ := ho m (O.agents ▸ hm)
    obtain ⟨m₁, h₁, he⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
    rw [← take] at h₁
    refine ⟨m₁.2, by rw [h₁]; exact congrArg some (Prod.ext e₁ rfl), fun q hq => ?_⟩
    rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
    · have := hc p ((O.controls p).mp hq)
      rw [← restrict, ← e₂] at this
      exact (State.restrict_eq_iff φ _ _ p).mp this
    · rw [state, State.extend_fresh φ hφ _ _ q hfresh]
      have hm' : σ.agent m ∈ X₁.agents := hm
      simp only [lowerBase, hm', ite_true, h₁]
      exact X₁.merge_of_mem hq
  · obtain ⟨m, hm, hx⟩ := hf n
    refine ⟨m, hm, hx.imp (fun h' => O.agents ▸ h') (fun h' => ?_)⟩
    rw [take]
    exact Option.map_eq_none_iff.mp h'
  · show (⟨τ.state.restrict φ, τ.agent⟩ : Play S A) = σ
    have : τ.state.restrict φ = σ.state := funext restrict
    rw [this]

/-- The play `σ` is a fair outcome of the lowered strategy, if `σ` with the
values of `base` for the other phenomena is a fair outcome of the
strategy. -/
theorem mem_lower (f₁ : Strategy X₁) (O : Player.Over φ X₀ X₁)
    (hφ : Function.Injective φ.map) (base : State S') {σ : Play S A}
    (h : (⟨fun n => (σ.state n).extend φ hφ base, σ.agent⟩ : Play S' A) ∈ f₁.fairOutcomes) :
    σ ∈ (f₁.lower O hφ base).fairOutcomes := by
  obtain ⟨hl, ho, hf⟩ := h
  set τ : Play S' A := ⟨fun n => (σ.state n).extend φ hφ base, σ.agent⟩ with hτ
  have fresh : ∀ n q, q ∉ Finset.univ.image φ.map → τ.state n q = base q :=
    fun n q hq => State.extend_fresh φ hφ _ _ q hq
  have take : ∀ n, raise f₁ hφ base (σ.take n) = τ.take n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show Prefix.step _ _ _ = Prefix.step _ _ _
      rw [ih]
      congr 1
      refine State.extend_congr φ hφ _ fun q hq => ?_
      by_cases ha : σ.agent n ∈ X₁.agents
      · obtain ⟨s, hs, hc⟩ := ho n ha
        simp only [lowerBase, ha, ite_true, hs]
        show X₁.merge _ s q = base q
        by_cases hqc : q ∈ X₁.controls
        · rw [X₁.merge_of_mem hqc, ← hc q hqc]
          exact fresh (n + 1) q hq
        · rw [X₁.merge_of_not_mem hqc, Play.last_take]
          exact fresh n q hq
      · simp only [lowerBase, ha, ite_false]
        rw [Play.last_take]
        exact fresh n q hq
  have restrict : τ.restrict φ = σ := by
    show (⟨τ.state.restrict φ, τ.agent⟩ : Play S A) = σ
    have : τ.state.restrict φ = σ.state := funext fun n => State.restrict_extend φ hφ _ _
    rw [this]
  refine ⟨restrict ▸ O.legal hl, fun m hm => ?_, fun n => ?_⟩
  · obtain ⟨s, hs, hc⟩ := ho m (O.agents ▸ hm)
    refine ⟨s.restrict φ, by show Option.map _ _ = _; rw [take, hs]; rfl, fun p hp => ?_⟩
    have := hc _ ((O.controls p).mpr hp)
    have e := (State.restrict_eq_iff φ _ _ p).mpr this
    rw [← e]
    show σ.state (m + 1) p = ((σ.state (m + 1)).extend φ hφ base).restrict φ p
    rw [State.restrict_extend]
  · obtain ⟨m, hm, hx⟩ := hf n
    refine ⟨m, hm, hx.imp (fun h' => O.agents ▸ h') (fun h' => ?_)⟩
    show Option.map _ _ = none
    rw [take, h']
    rfl

end Strategy

/-! ### Realizable and receptive along the map -/

namespace Player.Over

variable (O : Player.Over φ X₀ X₁) (hφ : Function.Injective φ.map)

include O hφ

/-- A property that is realizable over `S` is realizable over `S'`. -/
theorem realizable_lift {e : A} (he : e ∉ X₀.agents) {P : Set (Trace S)}
    (h : X₀.Realizable P) : X₁.Realizable {t : Trace S' | t.restrict φ ∈ P} := by
  obtain ⟨f₀, hf⟩ := (X₀.realizable_iff he P).mp h
  have seed : Play S' A := ⟨fun _ _ => Classical.choice inferInstance, fun _ => e⟩
  exact (X₁.realizable_iff (O.agents ▸ he) _).mpr
    ⟨f₀.lift O hφ seed, fun τ hτ => hf _ (f₀.lift_fairOutcomes O hφ seed hτ)⟩

/-- A property that is realizable over `S'` is realizable over `S`. -/
theorem realizable_lower {e : A} (he : e ∉ X₀.agents) {P : Set (Trace S)}
    (h : X₁.Realizable {t : Trace S' | t.restrict φ ∈ P}) : X₀.Realizable P := by
  obtain ⟨f₁, hf⟩ := (X₁.realizable_iff (O.agents ▸ he) _).mp h
  have base : State S' := fun _ => Classical.choice inferInstance
  refine (X₀.realizable_iff he P).mpr ⟨f₁.lower O hφ base, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, rfl⟩ := f₁.lower_fairOutcomes O hφ base hσ
  exact hf τ hτ

/-- A property that is receptive over `S` is receptive over `S'`. -/
theorem receptive_lift {Q : Set (Trace S)} (h : X₀.Receptive Q) :
    X₁.Receptive {t : Trace S' | t.restrict φ ∈ Q} := by
  intro τ hl hQ
  obtain ⟨f₀, hτ, hf⟩ := h (τ.restrict φ) (O.legal hl) hQ
  exact ⟨f₀.lift O hφ τ, f₀.seed_mem_lift O hφ hl hτ,
    fun τ' hτ' => hf _ (f₀.lift_fairOutcomes O hφ τ hτ')⟩

/-- A property that is receptive over `S'` is receptive over `S`. -/
theorem receptive_lower {Q : Set (Trace S)}
    (h : X₁.Receptive {t : Trace S' | t.restrict φ ∈ Q}) : X₀.Receptive Q := by
  intro σ hl hQ
  have base : State S' := fun _ => Classical.choice inferInstance
  let τ : Play S' A := ⟨fun n => (σ.state n).extend φ hφ base, σ.agent⟩
  have restrict : τ.state.restrict φ = σ.state :=
    funext fun n => State.restrict_extend φ hφ _ _
  have legal : X₁.Legal τ := by
    intro m
    refine ⟨fun ha q hq => ?_, fun ha q hq => ?_⟩
    · show ((σ.state (m + 1)).extend φ hφ base) q = ((σ.state m).extend φ hφ base) q
      rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
      · rw [State.extend_image φ hφ, State.extend_image φ hφ,
          (hl m).1 (O.agents ▸ ha) p (fun h' => hq ((O.controls p).mpr h'))]
      · rw [State.extend_fresh φ hφ _ _ q hfresh, State.extend_fresh φ hφ _ _ q hfresh]
    · show ((σ.state (m + 1)).extend φ hφ base) q = ((σ.state m).extend φ hφ base) q
      rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
      · rw [State.extend_image φ hφ, State.extend_image φ hφ,
          (hl m).2 (fun h' => ha (O.agents ▸ h')) p ((O.controls p).mp hq)]
      · rw [State.extend_fresh φ hφ _ _ q hfresh, State.extend_fresh φ hφ _ _ q hfresh]
  obtain ⟨f₁, hτ, hf⟩ := h τ legal (by show τ.state.restrict φ ∈ Q; rw [restrict]; exact hQ)
  refine ⟨f₁.lower O hφ base, f₁.mem_lower O hφ base hτ, fun σ' hσ' => ?_⟩
  obtain ⟨τ', hτ', rfl⟩ := f₁.lower_fairOutcomes O hφ base hσ'
  exact hf τ' hτ'

end Player.Over

namespace Player.Over

variable {φ : S.Hom S'} {X₀ : Player S A} {X₁ : Player S' A}

/-- A property that has a play over `S'` has a play over `S`. -/
theorem hasPlay_lower (O : Player.Over φ X₀ X₁) {Q : Set (Trace S)}
    (h : X₁.HasPlay {t : Trace S' | t.restrict φ ∈ Q}) : X₀.HasPlay Q := by
  obtain ⟨τ, hl, hQ⟩ := h
  exact ⟨τ.restrict φ, O.legal hl, hQ⟩

/-- A property that has a play over `S` has a play over `S'`: the other
phenomena do not change. -/
theorem hasPlay_lift (O : Player.Over φ X₀ X₁) (hφ : Function.Injective φ.map)
    {Q : Set (Trace S)} (h : X₀.HasPlay Q) :
    X₁.HasPlay {t : Trace S' | t.restrict φ ∈ Q} := by
  obtain ⟨σ, hl, hQ⟩ := h
  have base : State S' := fun _ => Classical.choice inferInstance
  refine ⟨⟨fun n => (σ.state n).extend φ hφ base, σ.agent⟩, ?_, ?_⟩
  · intro m
    refine ⟨fun ha q hq => ?_, fun ha q hq => ?_⟩
    · show ((σ.state (m + 1)).extend φ hφ base) q = ((σ.state m).extend φ hφ base) q
      rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
      · rw [State.extend_image φ hφ, State.extend_image φ hφ,
          (hl m).1 (O.agents ▸ ha) p (fun h' => hq ((O.controls p).mpr h'))]
      · rw [State.extend_fresh φ hφ _ _ q hfresh, State.extend_fresh φ hφ _ _ q hfresh]
    · show ((σ.state (m + 1)).extend φ hφ base) q = ((σ.state m).extend φ hφ base) q
      rcases image_or_fresh φ q with ⟨p, rfl⟩ | hfresh
      · rw [State.extend_image φ hφ, State.extend_image φ hφ,
          (hl m).2 (fun h' => ha (O.agents ▸ h')) p ((O.controls p).mp hq)]
      · rw [State.extend_fresh φ hφ _ _ q hfresh, State.extend_fresh φ hφ _ _ q hfresh]
  · show Trace.restrict φ (fun n => (σ.state n).extend φ hφ base) ∈ Q
    have e : Trace.restrict φ (fun n => (σ.state n).extend φ hφ base) = σ.state :=
      funext fun n => State.restrict_extend φ hφ _ _
    rw [e]
    exact hQ

end Player.Over

/-- `fromInit` and the map: a trace over `S'` has its first state in common
with a trace of the property exactly when this is so over `S`. -/
theorem fromInit_restrict (hφ : Function.Injective φ.map) (P : Set (Trace S)) :
    fromInit {t : Trace S' | t.restrict φ ∈ P} = {t : Trace S' | t.restrict φ ∈ fromInit P} := by
  ext t
  constructor
  · rintro h ⟨t₀, ht₀, e⟩
    refine h ⟨fun n => (t₀ n).extend φ hφ (t n), ?_, ?_⟩
    · show Trace.restrict φ _ ∈ P
      have : Trace.restrict φ (fun n => (t₀ n).extend φ hφ (t n)) = t₀ :=
        funext fun n => State.restrict_extend φ hφ _ _
      rw [this]
      exact ht₀
    · show (t₀ 0).extend φ hφ (t 0) = t 0
      rw [e]
      exact State.extend_restrict φ hφ (t 0)
  · rintro h ⟨t', ht', e⟩
    exact h ⟨t'.restrict φ, ht', by show (t' 0).restrict φ = (t 0).restrict φ; rw [e]⟩

end Phenomena

end Game
