import DarkCorners.Problems.Narrowing

/-!
# Relative consistency

The first consistency notion: relative consistency of the reference model
(Gunter, Gunter, Jackson, Zave, "A Reference Model for Requirements and
Specifications", IEEE Software 2000).

    ∀ e_v. (∃ e_h s. W) ⇒ (∃ s. S) ∧ (∀ s. S ⇒ ∃ e_h. W)

It needs no time: a behavior is abstract. The definitions are in
`DarkCorners.Problems.Basic` (`Solution.RelativelyConsistentAt` and its two
parts). The sentences are in `DarkCorners.Problems.Judgment`: they use the
quantifier `all` and hidden parts only, so they are for each behavior type.

This file gives the notion (`ConsistencyNotion.relative`), its two properties
(`Semantic`, `RefinementInvariant`) and its two `Narrowing`s.

**Difference from the source.** The source has one check. The library also
has its two parts as claims (`Claim.envFeasible`, `Claim.specFeasible`),
because the rule `narrow` proves the first part from below and has the second
part as an obligation. `Claim.conservative` is not in the source: it is a
stronger form of `Claim.specFeasible`, for statements about the environment.

The two parts are the two conditions of a contract: the machine can satisfy
`S` (the contract has an implementation), and the machine cannot make `W`
false (the contract has an environment). See A. Benveniste et al., "Contracts
for System Design", Foundations and Trends in Electronic Design Automation
12(2-3), 2018.
-/

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)]
variable {B : Signature → Type} [∀ S, Behavior S (B S)] [∀ S, Models (B S) (F S)]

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

/-- Relative consistency has the same answer for two problems with the same
machine, if their domain knowledge is true in the same behaviors. -/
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


variable [Restrict B] [Subst F B] [Vocabulary F B]

/-! ## The claims -/

namespace Claim
variable {Γ : Context F}

/-- The machine cannot make `W` false. This is the second part of the
check. -/
def envFeasible (P : Problem Γ) (S : Solution Γ.K) : Claim B Γ where
  kind := "environment feasible"
  problem := P
  sentence := Judgment.envFeasible P S

/-- The machine can satisfy `S`. This is the first part of the check. -/
def specFeasible (P : Problem Γ) (S : Solution Γ.K) : Claim B Γ where
  kind := "can satisfy"
  problem := P
  subject := S.S
  sentence := Judgment.specFeasible P S

/-- `S` excludes no behavior of the environment: for each behavior that
satisfies `W`, a behavior satisfies `W` and `S` and has the same values for
each phenomenon that the environment controls. This is stronger than
`specFeasible`. -/
def conservative (P : Problem Γ) (S : Solution Γ.K) : Claim B Γ where
  kind := "excludes no behavior of the environment"
  problem := P
  subject := S.S
  sentence := Judgment.conservative P S

variable (i : Γ.Interp B) (P : Problem Γ) (S : Solution Γ.K)

theorem satisfies_envFeasible :
    Models.satisfies i (envFeasible (B := B) P S) ↔
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.EnvFeasibleAt P i b :=
  Judgment.holds_envFeasible i P S

theorem satisfies_specFeasible :
    Models.satisfies i (specFeasible (B := B) P S) ↔
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.SpecFeasibleAt P i b :=
  Judgment.holds_specFeasible i P S

theorem satisfies_conservative :
    Models.satisfies i (conservative (B := B) P S) ↔
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.ConservativeAt P i b :=
  Judgment.holds_conservative i P S

end Claim

/-! ## The notion -/

variable (B) in
/-- Relative consistency, as a consistency notion. The check is the sentence
`Judgment.relativelyConsistent`: its meaning is
`Solution.RelativelyConsistentAt`. -/
def ConsistencyNotion.relative : ConsistencyNotion F B where
  name := "relatively consistent"
  check := fun P S => Judgment.relativelyConsistent P S

theorem ConsistencyNotion.relative_checkAt {Γ : Context F} (P : Problem Γ) (S : Solution Γ.K)
    (i : Γ.Interp B) :
    (ConsistencyNotion.relative B).checkAt P S i ↔ S.RelativelyConsistentAt P i :=
  Judgment.holds_relativelyConsistent i P S

/-- Relative consistency reads only the machine and the meaning of the
domain knowledge. -/
instance ConsistencyNotion.relative.semantic : (ConsistencyNotion.relative (F := F) B).Semantic where
  same := fun H L S i machine hW h =>
    (ConsistencyNotion.relative_checkAt H S i).mpr
      (((ConsistencyNotion.relative_checkAt L S i).mp h).same machine hW)

/-- Relative consistency has the same answer in a finer context. -/
instance ConsistencyNotion.relative.refinementInvariant [Extend B] :
    (ConsistencyNotion.relative (F := F) B).RefinementInvariant where
  lift := fun ρ _ _ P S along =>
    ⟨fun h => (ConsistencyNotion.relative_checkAt P S _).mpr
        (((ConsistencyNotion.relative_checkAt _ _ _).mp h).of_lift ρ along),
      fun h => (ConsistencyNotion.relative_checkAt _ _ _).mpr
        (((ConsistencyNotion.relative_checkAt P S _).mp h).lift ρ along)⟩

/-! ## Narrowing -/

/-- The `Narrowing` of relative consistency.

- The condition: the smaller machine sees each phenomenon of the environment
  that the machine of the goal sees.
- The claim about the part that moved: the machine of the goal can make the
  domain knowledge of the smaller problem true (`Claim.specFeasible`).
- The claim about the goal: the machine of the goal cannot make its own
  domain knowledge false (`Claim.envFeasible`). -/
def ConsistencyNotion.relative.narrowing [Extend B] :
    Narrowing (ConsistencyNotion.relative (F := F) B) where
  ok := fun G L => G.envVisible ⊆ L.envVisible
  decOk := fun _ _ => inferInstance
  goal := fun G D => .envFeasible G D
  part := fun G L => .specFeasible G ⟨L.name, L.W⟩
  goal_lift := fun ρ _ _ P S along h =>
    (Claim.satisfies_envFeasible _ _ _).mpr fun b hW =>
      ((Claim.satisfies_envFeasible _ P S).mp h _ ((ρ.holds_lift along P.W b).mp hW)).lift ρ along
  sound := fun G L D S i requires _ visible scope adequate consistent part goal =>
    (ConsistencyNotion.relative_checkAt G D i).mpr fun b hW =>
      ⟨Solution.specFeasible_of_below G L D S i requires visible scope adequate
          ((ConsistencyNotion.relative_checkAt L S i).mp consistent)
          ((Claim.satisfies_specFeasible i G ⟨L.name, L.W⟩).mp part) b hW,
        (Claim.satisfies_envFeasible i G D).mp goal b hW⟩

/-- The second `Narrowing` of relative consistency, for statements about the
environment. The claim about the part that moved is `Claim.conservative`:
the domain knowledge of the smaller problem excludes no behavior of the
environment. It gives the claim of the first `Narrowing`. -/
def ConsistencyNotion.relative.assumeNarrowing [Extend B] :
    Narrowing (ConsistencyNotion.relative (F := F) B) where
  ok := ConsistencyNotion.relative.narrowing.ok
  decOk := ConsistencyNotion.relative.narrowing.decOk
  goal := ConsistencyNotion.relative.narrowing.goal
  part := fun G L => .conservative G ⟨L.name, L.W⟩
  goal_lift := ConsistencyNotion.relative.narrowing.goal_lift
  sound := fun G L D S i requires sub visible scope adequate consistent part goal =>
    ConsistencyNotion.relative.narrowing.sound G L D S i requires sub visible scope adequate
      consistent
      ((Claim.satisfies_specFeasible i G ⟨L.name, L.W⟩).mpr fun b hW =>
        ((Claim.satisfies_conservative i G ⟨L.name, L.W⟩).mp part b hW).specFeasible)
      goal

instance [Extend B] : HasNarrowing (ConsistencyNotion.relative (F := F) B) :=
  ⟨ConsistencyNotion.relative.narrowing⟩

instance [Extend B] : HasAssumeNarrowing (ConsistencyNotion.relative (F := F) B) :=
  ⟨ConsistencyNotion.relative.assumeNarrowing⟩

end
