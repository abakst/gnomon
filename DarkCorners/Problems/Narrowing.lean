module

public import DarkCorners.Problems.Claim

/-!
# Narrowing: the check for a goal, from a smaller machine

The rule `narrow` moves a part of the machine of a goal `G` to the
environment. `G` has the specification `D`. The smaller problem `L` has `D`
as its requirements. The check of the notion for `G` and `D` is not an
obligation of the rule: it follows from the solution of `L`, and two other
claims. The two claims are different for each notion. A `Narrowing` of a
notion gives them, with the proof:

- `part G L`: a claim about the part that moved;
- `goal G D`: a claim about the goal;
- `ok G L`: a condition on the two problems, which Lean decides;
- `sound`: if `S` solves `L` and the two claims are true, the check is true
  for `G` and `D`.

A notion can have more than one `Narrowing`. `HasNarrowing` selects the one
of the rules `narrow` and `refineNarrow`. `HasAssumeNarrowing` selects the
one of the rule `refineAssume`: its claim about the part that moved is for
statements about the environment.

A notion needs no `Narrowing`: without one, a development for the notion
does not use these rules.
-/

@[expose] public section

open DarkCorners

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B] [Vocabulary F B]

/-- One way to get the check of the notion `N` for a goal from a problem with
a smaller machine. See the header of this file. -/
structure Narrowing (N : ConsistencyNotion F B) : Type 1 where
  /-- The condition on the goal `G` and the smaller problem `L`. -/
  ok : {Γ : Context F} → Problem Γ → Problem Γ → Prop
  /-- Lean can decide the condition. -/
  decOk : ∀ {Γ : Context F} (G L : Problem Γ), Decidable (ok G L)
  /-- The claim about the goal `G` and its specification `D`. -/
  goal : {Γ : Context F} → Problem Γ → Solution Γ.K → Claim B Γ
  /-- The claim about the part that moved: from the goal `G` and the smaller
  problem `L`. -/
  part : {Γ : Context F} → Problem Γ → Problem Γ → Claim B Γ
  /-- The claim about a goal gives the claim about the goal in a finer
  context. -/
  goal_lift : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp B}
    {i₁ : Γ₁.Interp B} (P : Problem Γ₀) (S : Solution Γ₀.K),
    Interpretation.Along ρ.hom i₀ i₁ → Models.satisfies i₀ (goal P S) →
    Models.satisfies i₁ (goal (P.lift ρ) (S.lift ρ))
  /-- `L` has a smaller machine than `G`, and the specification `D` of `G` as
  its requirements. If `S` solves `L`, and the two claims are true, the check
  is true for `G` and `D`. -/
  sound : ∀ {Γ : Context F} [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (G L : Problem Γ) (D S : Solution Γ.K) (i : Γ.Interp B),
    L.R = D.S → L.machine ⊆ G.machine → ok G L →
    S.ScopeOK L → S.AdequateAt L i → N.checkAt L S i →
    Models.satisfies i (part G L) → Models.satisfies i (goal G D) →
    N.checkAt G D i

instance {N : ConsistencyNotion F B} (how : Narrowing N) {Γ : Context F} (G L : Problem Γ) :
    Decidable (how.ok G L) :=
  how.decOk G L

/-- The `Narrowing` of the rules `narrow` and `refineNarrow`, for the notion
`N`. -/
class HasNarrowing (N : ConsistencyNotion F B) : Type 1 where
  narrowing : Narrowing N

/-- The `Narrowing` of the rule `refineAssume`, for the notion `N`: its claim
about the part that moved is for statements about the environment. -/
class HasAssumeNarrowing (N : ConsistencyNotion F B) : Type 1 where
  narrowing : Narrowing N

end
