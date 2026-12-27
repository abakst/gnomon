module

public import DarkCorners.Trace.GameForm
public import DarkCorners.Trace.GameMaps
public import DarkCorners.Problems.Refinement

/-!
# The sides of the game of a context

Facts about the game form (`DarkCorners.Trace.GameForm`) that the consistency
notion of the game form uses (`DarkCorners.Trace.GameConsistency`). Source:
M. Abadi and L. Lamport, "Composing Specifications", ACM TOPLAS 15(1), 1993
(AL93).

- **Two sides as one side** (`Game.Player.realizable_join`): two strategies
  are joined (`Game.Strategy.join`, from the proof of Proposition 11 of
  AL93). Each fair outcome of the joined strategy is a fair outcome of the
  two.
- **The sides along a refinement** (`Context.Refinement.machineOver`,
  `envOver`): a side of a context, in a finer context, is the side with more
  phenomena. So a strategy of one context gives a strategy of the other
  (`Game.Strategy.lift`, `Game.Strategy.lower`). The second is the
  construction of the proof of Proposition 10 of AL93.
- **The same meaning** (`Solution.GameConsistentAt.same`): the check reads
  only the machine and the traces of `W` and `S`.
- **A smaller machine** (`Solution.GameConsistentAt.below`): the strategy of
  the smaller machine and the strategy of the parts that leave the machine
  are joined. In each fair outcome `G.W` gives `L.W`, then `S`, and adequacy
  gives `D`. The machine does not need to see what the smaller machine sees.
-/

@[expose] public section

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

omit [Subst F Trace] in
/-- The check reads only the machine and the traces of `W` and `S`. -/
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
/-- `L` has a smaller machine than `G`, and the specification `D` of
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

end
