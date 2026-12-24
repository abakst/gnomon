import DarkCorners.Problems.Notion

/-!
# Relative consistency

The first consistency notion: relative consistency of the reference model
(Gunter, Gunter, Jackson, Zave, "A Reference Model for Requirements and
Specifications", IEEE Software 2000).

    ∀ e_v. (∃ e_h s. W) ⇒ (∃ s. S) ∧ (∀ s. S ⇒ ∃ e_h. W)

It needs no time: a behavior is abstract. The definitions are in
`DarkCorners.Problems.Basic` (`Solution.RelativelyConsistentAt` and its two
parts). This file gives the side claims and the three laws.

**Difference from the source.** The source has one check. The library also
has its two parts as claims (`envFeasible`, `specFeasible`), because law 3
proves the first part from below and has the second part as an obligation.
`conservative` is not in the source: it is a stronger form of
`specFeasible`, for statements about the environment.
-/

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)]

variable (Γ : Context F) in
/-- The side claims of relative consistency. -/
inductive RelativeSide where
  /-- The machine cannot make `W` false. This is the second part of the
  check. -/
  | envFeasible (P : Problem Γ) (S : Solution Γ.K)
  /-- The machine can satisfy `S`. This is the first part of the check. -/
  | specFeasible (P : Problem Γ) (S : Solution Γ.K)
  /-- `S` excludes no behavior of the environment: for each behavior that
  satisfies `W`, a behavior satisfies `W` and `S` and has the same values for
  each phenomenon that the environment controls. This is stronger than
  `specFeasible`. -/
  | conservative (P : Problem Γ) (S : Solution Γ.K)

namespace RelativeSide
variable {Γ : Context F}

/-- The problem of a side claim. -/
def problem : RelativeSide Γ → Problem Γ
  | envFeasible P _ | specFeasible P _ | conservative P _ => P

/-- The solution of a side claim. -/
def solution : RelativeSide Γ → Solution Γ.K
  | envFeasible _ S | specFeasible _ S | conservative _ S => S

/-- The kind of a side claim, as a number. -/
def tag : RelativeSide Γ → Nat
  | envFeasible _ _ => 0 | specFeasible _ _ => 1 | conservative _ _ => 2

/-- Lean can decide if two side claims are the same. -/
instance : DecidableEq (RelativeSide Γ) := fun c d =>
  decidable_of_iff (c.tag = d.tag ∧ c.problem = d.problem ∧ c.solution = d.solution)
    ⟨fun h => by cases c <;> cases d <;> simp_all [tag, problem, solution],
     fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

/-- The name of the kind of a side claim. -/
def name : RelativeSide Γ → String
  | envFeasible _ _ => "environment feasible"
  | specFeasible _ _ => "can satisfy"
  | conservative _ _ => "excludes no behavior of the environment"

/-- A side claim as one line of a report. `envFeasible` has no line of its
own. -/
def text : RelativeSide Γ → String → String → Option String
  | envFeasible _ _, _, _ => none
  | specFeasible _ _, problem, statements =>
    some s!"the machine of {problem} can make {statements} true"
  | conservative _ _, problem, statements =>
    some s!"for each behavior of the environment of {problem}, {statements} can be true"

end RelativeSide

variable {B : Signature → Type} [∀ S, Behavior S (B S)] [∀ S, Models (B S) (F S)]

/-- The meaning of a side claim at the interpretation `i`. -/
def RelativeSide.holdsAt {Γ : Context F} (i : Γ.Interp B) : RelativeSide Γ → Prop
  | envFeasible P S =>
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.EnvFeasibleAt P i b
  | specFeasible P S =>
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.SpecFeasibleAt P i b
  | conservative P S =>
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.ConservativeAt P i b

/-- **The machine can satisfy `D`, from below.**

`G` has the specification `D`. `L` has `D` as its requirements, and the
specification `S`. If

- `S` is in the scope of `L`, adequate and relatively consistent,
- the machine of `G` can make the domain knowledge of `L` true (`can`), and
- the machine of `L` sees each phenomenon of the environment that the machine
  of `G` sees (`visible`),

then the machine of `G` can satisfy `D`. -/
theorem Solution.specFeasible_of_below {Γ : Context F}
    [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (G L : Problem Γ) (D S : Solution Γ.K) (i : Γ.Interp B)
    (requires : L.R = D.S)
    (visible : G.envVisible ⊆ L.envVisible)
    (scope : S.ScopeOK L) (adequate : S.AdequateAt L i)
    (relativelyConsistent : S.RelativelyConsistentAt L i)
    (can : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts G.W →
      (⟨L.name, L.W⟩ : Solution Γ.K).SpecFeasibleAt G i b) :
    ∀ b : B Γ.signature,
      Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts G.W → D.SpecFeasibleAt G i b := by
  intro b hW
  -- 1. The machine of `G` makes the knowledge of `L` true.
  obtain ⟨b₀, a₀, hK⟩ := can b hW
  -- 2. The machine of `L` satisfies `S`.
  obtain ⟨⟨b₁, a₁, hS₁⟩, envFeasible⟩ := relativelyConsistent b₀ hK
  -- 3. The knowledge of `L` is true again.
  obtain ⟨b₂, a₂, hK₂⟩ := envFeasible b₁ a₁ hS₁
  -- 4. `S` is still true: it reads nothing that step 3 changed.
  have seen : L.envVisible ⊆ L.notEnvHidden := fun p hp => by
    have ev := (Finset.mem_filter.mp hp).2
    simp only [Problem.notEnvHidden, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ev]; decide
  have hS₂ : Holds (⟨i, b₂⟩ : Γ.Model B) Γ.stmts S.S := fun k hk =>
    (Formula.depends i (Γ.stmts k).statement b₁ b₂ (Behavior.agree_mono (fun p hp => by
      have := scope k hk p hp
      simp only [Problem.notEnvHidden, Finset.mem_filter, Finset.mem_univ, true_and]
      intro eh
      rw [eh] at this
      exact absurd this (by decide)) a₂)).mp (hS₁ k hk)
  -- 5. The knowledge of `L` and `S` give `D`.
  refine ⟨b₂, ?_, fun r hr => adequate r (requires ▸ hr) b₂ ((holds_union _ _ _ _).mpr ⟨hK₂, hS₂⟩)⟩
  -- 6. What the machine of `G` sees of the environment did not change.
  exact (Behavior.equiv _).trans a₀ ((Behavior.equiv _).trans
    (Behavior.agree_mono visible a₁) (Behavior.agree_mono (visible.trans seen) a₂))

/-- Law 1 for relative consistency. -/
theorem Solution.RelativelyConsistentAt.same {Γ : Context F} {H L : Problem Γ}
    {S : Solution Γ.K} {i : Γ.Interp B} (machine : H.machine = L.machine)
    (hW : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts H.W ↔
      Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts L.W)
    (h : S.RelativelyConsistentAt L i) : S.RelativelyConsistentAt H i := by
  -- The same machine gives the same class to each phenomenon.
  have hc : H.phenomenonClass = L.phenomenonClass := by
    unfold Problem.phenomenonClass
    rw [machine]
  have hv : H.envVisible = L.envVisible := by
    unfold Problem.envVisible
    rw [hc]
  have hn : H.notEnvHidden = L.notEnvHidden := by
    unfold Problem.notEnvHidden
    rw [hc]
  intro b hWb
  have below := h b ((hW b).mp hWb)
  refine ⟨?_, ?_⟩
  · obtain ⟨b', agree, hS⟩ := below.1
    exact ⟨b', hv ▸ agree, hS⟩
  · intro b' agree hS
    obtain ⟨b'', agree', hW'⟩ := below.2 b' (hv ▸ agree) hS
    exact ⟨b'', hn ▸ agree', (hW b'').mpr hW'⟩

variable [Restrict B] [Subst F B]

/-- A side claim over `Γ₀`, as a side claim over `Γ₁`. -/
def RelativeSide.lift {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) :
    RelativeSide Γ₀ → RelativeSide Γ₁
  | envFeasible P S => envFeasible (P.lift ρ) (S.lift ρ)
  | specFeasible P S => specFeasible (P.lift ρ) (S.lift ρ)
  | conservative P S => conservative (P.lift ρ) (S.lift ρ)

/-- A side claim that is true at the upper level gives a lifted side claim
that is true at the lower level. -/
theorem RelativeSide.holds_lift [Extend B] {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)
    {i₀ : Γ₀.Interp B} {i₁ : Γ₁.Interp B} (along : Interpretation.Along ρ.hom i₀ i₁)
    {s : RelativeSide Γ₀} (h : s.holdsAt i₀) : (s.lift ρ).holdsAt i₁ := by
  cases s with
  | envFeasible P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  | specFeasible P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  | conservative P S =>
    exact fun b hW => (h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along

variable (B) in
/-- Relative consistency, as a consistency notion.

- The check is `Solution.RelativelyConsistentAt`.
- The condition of law 3: the smaller machine sees each phenomenon of the
  environment that the machine of the goal sees.
- The side claims of law 3: the machine of the goal can make the domain
  knowledge of the smaller problem true (`specFeasible`, or `conservative`),
  and it cannot make its own domain knowledge false (`envFeasible`). -/
def ConsistencyNotion.relative [Extend B] : ConsistencyNotion F B where
  name := "relatively consistent"
  check := fun P S i => S.RelativelyConsistentAt P i
  Side := RelativeSide
  sideEq := fun _ => inferInstance
  sideHolds := RelativeSide.holdsAt
  sideProblem := RelativeSide.problem
  sideSolution := RelativeSide.solution
  sideName := RelativeSide.name
  sideText := RelativeSide.text
  same := fun _ _ _ _ machine hW h => h.same machine hW
  lift := fun ρ _ _ _ _ along h => h.lift ρ along
  ofLift := fun ρ _ _ _ _ along h => h.of_lift ρ along
  sideLift := RelativeSide.lift
  sideLift_problem := fun _ s => by cases s <;> rfl
  sideLift_holds := fun ρ _ _ _ along h => RelativeSide.holds_lift ρ along h
  narrowOK := fun G L => G.envVisible ⊆ L.envVisible
  narrowDec := fun _ _ => inferInstance
  goalSide := fun G D => .envFeasible G D
  partSide := fun G L => .specFeasible G ⟨L.name, L.W⟩
  assumeSide := fun G L => .conservative G ⟨L.name, L.W⟩
  assume_part := fun _ _ _ h b hW => (h b hW).specFeasible
  goalSide_lift := fun _ _ _ => rfl
  below := fun G L D S i requires _ visible scope adequate consistent part goal b hW =>
    ⟨Solution.specFeasible_of_below G L D S i requires visible scope adequate consistent part b hW,
      goal b hW⟩

end
