import DarkCorners.Problems.Refinement

/-!
# The consistency notion

A solution solves a problem if it is in scope, it is adequate, and it is
*consistent*: a machine can have the specification, and the machine does not
get it by making the domain knowledge false. There is more than one notion of
"consistent". A `ConsistencyNotion` is one of them.

A notion gives:

- the check (`check`): a proposition for a problem, a solution and an
  interpretation of the informal statements;
- its side claims (`Side`): the other obligations that the rules need, with
  their meaning (`sideHolds`);
- three laws, which the rules use;
- names, for a report.

## The laws

1. **The same meaning gives the same answer** (`same`). The check has the
   same answer for two problems with the same machine, if their domain
   knowledge is true in the same behaviors. The rule `formalize` uses it.
2. **Transport along a refinement** (`lift`, `ofLift`, `sideLift_holds`,
   `goalSide_lift`). The check and the side claims have the same answer for
   a problem and for the lifted problem. The rules `refine`, `project`,
   `refineNarrow` and `refineAssume` use it.
3. **Composition for a smaller machine** (`below`). `G` has the
   specification `D`. `L` has a smaller machine, and `D` as its requirements.
   If `S` solves `L`, and two side claims are true, the check is true for `G`
   and `D`. The two side claims are `partSide G L`, about the part that
   moved, and `goalSide G D`, about the goal. The rules `narrow`,
   `refineNarrow` and `refineAssume` use it.

   A notion can have a condition on the two problems (`narrowOK`), which
   Lean decides. A notion can have a second form of the side claim about the
   part that moved (`assumeSide`), for a rule that adds statements about the
   environment. It must give the first form (`assume_part`).

The rule `join` and an open problem use the check only as an obligation.

One development uses one notion.

The instances are `ConsistencyNotion.relative`
(`DarkCorners.Problems.Relative`) and the game form.
-/

open DarkCorners

section
variable (F B : Signature → Type) [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]

/-- A notion of "consistent", with the laws that the rules use. See the
header of this file. -/
structure ConsistencyNotion : Type 1 where
  /-- The name of the check, for a report. -/
  name : String
  /-- The check, at one interpretation of the informal statements. -/
  check : {Γ : Context F} → Problem Γ → Solution Γ.K → Γ.Interp B → Prop
  /-- The side claims of a context. -/
  Side : Context F → Type
  /-- Lean can decide if two side claims are the same. -/
  sideEq : ∀ Γ, DecidableEq (Side Γ)
  /-- The meaning of a side claim, at one interpretation. -/
  sideHolds : {Γ : Context F} → Γ.Interp B → Side Γ → Prop
  /-- The problem of a side claim. -/
  sideProblem : {Γ : Context F} → Side Γ → Problem Γ
  /-- The statements of a side claim, as a solution. -/
  sideSolution : {Γ : Context F} → Side Γ → Solution Γ.K
  /-- The name of the kind of a side claim, for a report. -/
  sideName : {Γ : Context F} → Side Γ → String
  /-- A side claim as one line of a report, from the name of its problem and
  the names of its statements. With no line, a report shows `W, S ⊢ R`. -/
  sideText : {Γ : Context F} → Side Γ → String → String → Option String
  /-- Law 1. -/
  same : ∀ {Γ : Context F} (H L : Problem Γ) (S : Solution Γ.K) (i : Γ.Interp B),
    H.machine = L.machine →
    (∀ b : B Γ.signature, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts H.W ↔
      Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts L.W) →
    check L S i → check H S i
  /-- Law 2, from a context to a finer context. -/
  lift : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp B}
    {i₁ : Γ₁.Interp B} {P : Problem Γ₀} {S : Solution Γ₀.K},
    Interpretation.Along ρ.hom i₀ i₁ → check P S i₀ → check (P.lift ρ) (S.lift ρ) i₁
  /-- Law 2, from the finer context. -/
  ofLift : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp B}
    {i₁ : Γ₁.Interp B} {P : Problem Γ₀} {S : Solution Γ₀.K},
    Interpretation.Along ρ.hom i₀ i₁ → check (P.lift ρ) (S.lift ρ) i₁ → check P S i₀
  /-- A side claim, as a side claim of a finer context. -/
  sideLift : ∀ {Γ₀ Γ₁ : Context F}, Context.Refinement Γ₀ Γ₁ → Side Γ₀ → Side Γ₁
  /-- The problem of the lifted side claim is the lifted problem. -/
  sideLift_problem : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) (s : Side Γ₀),
    sideProblem (sideLift ρ s) = (sideProblem s).lift ρ
  /-- Law 2, for a side claim. -/
  sideLift_holds : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp B}
    {i₁ : Γ₁.Interp B} {s : Side Γ₀},
    Interpretation.Along ρ.hom i₀ i₁ → sideHolds i₀ s → sideHolds i₁ (sideLift ρ s)
  /-- The condition of law 3 on the goal `G` and the smaller problem `L`. -/
  narrowOK : {Γ : Context F} → Problem Γ → Problem Γ → Prop
  /-- Lean can decide the condition of law 3. -/
  narrowDec : ∀ {Γ : Context F} (G L : Problem Γ), Decidable (narrowOK G L)
  /-- The side claim of law 3 about the goal `G` and its specification `D`. -/
  goalSide : {Γ : Context F} → Problem Γ → Solution Γ.K → Side Γ
  /-- The side claim of law 3 about the part that moved: from the goal `G`
  and the smaller problem `L`. -/
  partSide : {Γ : Context F} → Problem Γ → Problem Γ → Side Γ
  /-- A second form of `partSide`, for statements about the environment. -/
  assumeSide : {Γ : Context F} → Problem Γ → Problem Γ → Side Γ
  /-- The second form gives the first form. -/
  assume_part : ∀ {Γ : Context F} (G L : Problem Γ) (i : Γ.Interp B),
    sideHolds i (assumeSide G L) → sideHolds i (partSide G L)
  /-- The side claim about a lifted goal is the lifted side claim. -/
  goalSide_lift : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀)
    (S : Solution Γ₀.K), goalSide (P.lift ρ) (S.lift ρ) = sideLift ρ (goalSide P S)
  /-- Law 3. -/
  below : ∀ {Γ : Context F} [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (G L : Problem Γ) (D S : Solution Γ.K) (i : Γ.Interp B),
    L.R = D.S → L.machine ⊆ G.machine → narrowOK G L →
    S.ScopeOK L → S.AdequateAt L i → check L S i →
    sideHolds i (partSide G L) → sideHolds i (goalSide G D) →
    check G D i

end

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable (N : ConsistencyNotion F B)

instance (Γ : Context F) : DecidableEq (N.Side Γ) := N.sideEq Γ

instance {Γ : Context F} (G L : Problem Γ) : Decidable (N.narrowOK G L) := N.narrowDec G L

/-- A solution solves a problem at the interpretation `i`: it is in scope,
adequate, and consistent for the notion `N`.

That the end-to-end claim is not empty is not a part of this. One witness
for the complete development shows it: see `CompletedDevelopment`. -/
def Solution.SolvesAt {Γ : Context F} (Sol : Solution Γ.K) (P : Problem Γ) (i : Γ.Interp B) :
    Prop :=
    Sol.ScopeOK P
  ∧ Sol.AdequateAt P i
  ∧ N.check P Sol i

variable {N} {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)
variable {i₀ : Γ₀.Interp B} {i₁ : Γ₁.Interp B} {P : Problem Γ₀} {Sol : Solution Γ₀.K}

/-- If the lifted solution solves the lifted problem, the solution solves the
problem. -/
theorem Solution.SolvesAt.of_lift [Extend B] (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : (Sol.lift ρ).SolvesAt N (P.lift ρ) i₁) : Sol.SolvesAt N P i₀ :=
  ⟨.of_lift ρ h.1, .of_lift ρ along h.2.1, N.ofLift ρ along h.2.2⟩

/-- If a solution solves a problem, the lifted solution solves the lifted
problem. -/
theorem Solution.SolvesAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : Sol.SolvesAt N P i₀) : (Sol.lift ρ).SolvesAt N (P.lift ρ) i₁ :=
  ⟨h.1.lift ρ, h.2.1.lift ρ along, N.lift ρ along h.2.2⟩

end
