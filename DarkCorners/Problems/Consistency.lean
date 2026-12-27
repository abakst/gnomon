module

public import DarkCorners.Problems.Judgment

/-!
# The consistency notion

A solution solves a problem if it is in scope, it is adequate, and it is
*consistent*: a machine can have the specification, and the machine does not
get it by making the domain knowledge false. There is more than one notion of
"consistent". A `ConsistencyNotion` is one of them.

A notion gives a name, for a report, and one claim: the check (`check`). The
check is a sentence (`Context.Sentence`): a judgment about the behaviors of
the context, as data. A notion says nothing about the rules of a development.

A rule can need a property of the notion. Each property is a class:

- `ConsistencyNotion.Semantic`: the check reads only the machine and the
  meaning of the domain knowledge. The rule `formalize` needs it.
- `ConsistencyNotion.RefinementInvariant`: the check has the same answer for
  a problem and for the problem in a finer context. The rules `refine` and
  `project` need it.
- `Narrowing` (`DarkCorners.Problems.Narrowing`): the check for a goal
  follows from the check for a problem with a smaller machine, and two other
  claims. The rule `narrow` needs it.

The rule `join` and an open problem use the check only as an obligation.

One development uses one notion.

The instances are `ConsistencyNotion.relative`
(`DarkCorners.Problems.RelativeConsistency`) and `ConsistencyNotion.game`
(`DarkCorners.Trace.GameConsistency`).
-/

@[expose] public section

open DarkCorners

section
variable (F B : Signature → Type) [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B] [Vocabulary F B]

/-- A notion of "consistent": its name, and its check. See the header of
this file. -/
structure ConsistencyNotion : Type 1 where
  /-- The name of the check, for a report. -/
  name : String
  /-- The check: a sentence about the behaviors of the context. -/
  check : {Γ : Context F} → Problem Γ → Solution Γ.K → Γ.Sentence B

end

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B] [Vocabulary F B]
variable (N : ConsistencyNotion F B)

/-- The check is true at the interpretation `i`. -/
def ConsistencyNotion.checkAt {Γ : Context F} (P : Problem Γ) (S : Solution Γ.K)
    (i : Γ.Interp B) : Prop :=
  Γ.holds i (N.check P S)

/-- The check reads only the machine and the meaning of the domain
knowledge: it has the same answer for two problems with the same machine, if
their domain knowledge is true in the same behaviors. -/
class ConsistencyNotion.Semantic : Prop where
  same : ∀ {Γ : Context F} (H L : Problem Γ) (S : Solution Γ.K) (i : Γ.Interp B),
    H.machine = L.machine →
    (∀ b : B Γ.signature, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts H.W ↔
      Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts L.W) →
    N.checkAt L S i → N.checkAt H S i

/-- The check has the same answer for a problem and for the problem in a
finer context. -/
class ConsistencyNotion.RefinementInvariant : Prop where
  lift : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) {i₀ : Γ₀.Interp B}
    {i₁ : Γ₁.Interp B} {P : Problem Γ₀} {S : Solution Γ₀.K},
    Interpretation.Along ρ.hom i₀ i₁ →
    (N.checkAt (P.lift ρ) (S.lift ρ) i₁ ↔ N.checkAt P S i₀)

/-- The check of a lifted problem is the lifted sentence of the check: so the
notion has the same answer in a finer context. -/
theorem ConsistencyNotion.RefinementInvariant.of_liftSentence [Extend B]
    (N : ConsistencyNotion F B)
    (h : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀)
      (S : Solution Γ₀.K), N.check (P.lift ρ) (S.lift ρ) = ρ.liftSentence (N.check P S)) :
    N.RefinementInvariant where
  lift := fun ρ _ _ P S along => by
    unfold ConsistencyNotion.checkAt
    rw [h ρ P S]
    exact ρ.holds_liftSentence along _

/-- A solution solves a problem at the interpretation `i`: it is in scope,
adequate, and consistent for the notion `N`.

That the end-to-end claim is not empty is not a part of this. One witness
for the complete development shows it: see `CompletedDevelopment`. -/
def Solution.SolvesAt {Γ : Context F} (Sol : Solution Γ.K) (P : Problem Γ) (i : Γ.Interp B) :
    Prop :=
    Sol.ScopeOK P
  ∧ Sol.AdequateAt P i
  ∧ N.checkAt P Sol i

variable {N} {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)
variable {i₀ : Γ₀.Interp B} {i₁ : Γ₁.Interp B} {P : Problem Γ₀} {Sol : Solution Γ₀.K}
variable [N.RefinementInvariant]

/-- If the lifted solution solves the lifted problem, the solution solves the
problem. -/
theorem Solution.SolvesAt.of_lift [Extend B] (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : (Sol.lift ρ).SolvesAt N (P.lift ρ) i₁) : Sol.SolvesAt N P i₀ :=
  ⟨.of_lift ρ h.1, .of_lift ρ along h.2.1,
    (ConsistencyNotion.RefinementInvariant.lift ρ along).mp h.2.2⟩

/-- If a solution solves a problem, the lifted solution solves the lifted
problem. -/
theorem Solution.SolvesAt.lift (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : Sol.SolvesAt N P i₀) : (Sol.lift ρ).SolvesAt N (P.lift ρ) i₁ :=
  ⟨h.1.lift ρ, h.2.1.lift ρ along,
    (ConsistencyNotion.RefinementInvariant.lift ρ along).mpr h.2.2⟩

end
