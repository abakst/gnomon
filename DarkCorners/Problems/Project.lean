import DarkCorners.Problems.Refine

/-! # Project: a problem in a context that has less

A refinement `ρ : Context.Refinement Γ₀ Γ₁` says that `Γ₁` has each
phenomenon and each statement of `Γ₀`, and possibly more. The rule `refine`
goes from `Γ₀` to `Γ₁`. The rule `project` goes the other way: the goal is in
`Γ₁`, and the subproblem is in `Γ₀`, which forgets a part of `Γ₁`.

    S solves P                         (in the context Γ₀)
    ──────────────────────────────
    S.lift ρ solves P.lift ρ           (in the context Γ₁)

Use it for a part of a `join`: the part is written in a context that has only
what the part is about. A statement of the part cannot read a phenomenon
that its context does not have.

## What a use must prove

Only that `ρ` is a refinement. The rule has no obligation, and it introduces
no statement. A refinement gives all that the rule needs:

- the map of the phenomena is injective, and a phenomenon has the same type
  of values in the two contexts;
- each statement of `Γ₀` is in the table of `Γ₁`, after substitution;
- a phenomenon of `Γ₀` has the same class in `Γ₁`, for the same machine
  (`Problem.phenomenonClass_lift`).

So `join` over projected parts needs no new proof: the parts of the `join`
are the lifted problems, in the context of the goal, and each one has a
`project` below it. The two obligations of the `join` stay in the context of
the goal, where all the phenomena are.

## Classes

- A phenomenon that the part keeps has the same class in the part as in the
  goal. So the scope checks of the part are those of the goal.
- A phenomenon that the part forgets has no name in the part. The part
  cannot say a thing about it.
- If the machine controls a phenomenon and the part forgets it, the
  specification of the part permits each value of it. The lifted
  specification is relatively consistent if the specification is
  (`Solution.RelativelyConsistentAt.lift`). That the parts together are
  relatively consistent is obligation 2 of the `join`.

## A limit

The map of a refinement keeps the type of the values. So a part cannot have
a coarser view of one phenomenon, for example "the call is `wait_period`, or
it is not". It keeps a phenomenon whole, or it forgets it.
-/

open DarkCorners

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable {Γ₀ Γ₁ : Context F}

namespace Context.Refinement
variable (ρ : Context.Refinement Γ₀ Γ₁)

/-- The link from a problem to a problem in a context that has less. It is
`ρ.link` in the other direction.

- The interpretations agree: an informal statement and its substitution are
  true in the same behaviors.
- The behaviors agree: the behavior of `Γ₀` is the restriction of the behavior
  of `Γ₁`.
- The machine is the set of the parents of the machine.
- A phenomenon of `Γ₁` is the phenomenon of `Γ₀` whose image it is, or it
  has none. -/
abbrev forget : Link B Γ₁ :=
  .to Γ₀ (fun i i' => Interpretation.Along ρ.hom i' i)
    (fun b b' => Restrict.restrict ρ.hom b = b')
    (fun M => M.image ρ.diagram.parent) (fun p q => ρ.hom.map q = p)

end Context.Refinement

/-- If a solution solves a problem, the lifted solution solves the lifted
problem. -/
theorem Solution.SolvesAt.lift [Extend B] (ρ : Context.Refinement Γ₀ Γ₁)
    {i₀ : Interpretation Γ₀.signature (B Γ₀.signature)}
    {i₁ : Interpretation Γ₁.signature (B Γ₁.signature)}
    {P : Problem Γ₀} {Sol : Solution Γ₀.K} (along : Interpretation.Along ρ.hom i₀ i₁)
    (h : Sol.SolvesAt P i₀) : (Sol.lift ρ).SolvesAt (P.lift ρ) i₁ :=
  ⟨h.1.lift ρ, h.2.1.lift ρ along, h.2.2.lift ρ along⟩

/-- If the lifted problem is not vacuous, the problem is not vacuous: the
restriction of the witness is a witness. -/
theorem Problem.NonVacuous.of_lift (ρ : Context.Refinement Γ₀ Γ₁) {P : Problem Γ₀}
    (h : (P.lift ρ).NonVacuous (B := B Γ₁.signature)) : P.NonVacuous (B := B Γ₀.signature) := by
  obtain ⟨⟨i, b⟩, hW, hR⟩ := h
  exact ⟨⟨i.restrict ρ.hom, Restrict.restrict ρ.hom b⟩,
    (ρ.holds_lift (i.restrict_along _) _ b).mp hW,
    fun h => hR ((ρ.holds_lift (i.restrict_along _) _ b).mpr h)⟩

/-- Solve a lifted problem in the context that it comes from. See the header
of this file. -/
def Rule.project [Extend B] (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) : Rule B Γ₁ where
  name := "project"
  goal := P.lift ρ
  arity := 1
  link := fun _ => ρ.forget
  subproblem := fun _ => P
  combine := fun S => (S 0).lift ρ
  obligations := fun _ => []
  introduced := ∅
  solvesAt := fun _ _ _ hi _ _ _ h => (h 0).lift ρ (hi 0)
  knows := fun _ _ _ hi hb _ _ hW _ j =>
    (ρ.holds_of_agree (hi j) (hb j) P.W).mp (hW.mono Finset.subset_union_left)
  refines := fun _ _ S hi hb _ _ _ _ _ _ hS =>
    (ρ.holds_of_agree (hi 0) (hb 0) (S 0).S).mpr (hS 0)

/-- The lifted problem, with a development of the problem in its own
context. -/
def Development.project [Extend B] (ρ : Context.Refinement Γ₀ Γ₁) {P : Problem Γ₀}
    (sub : Development B P) : Development B (P.lift ρ) :=
  .apply (Rule.project ρ P) (fun _ => sub)

/-- Evidence for a use of `project`: the evidence for the development below
it. -/
def Development.Evidence.project [Extend B] {J : ∀ Γ : Context F, Justification (Claim Γ)}
    {ρ : Context.Refinement Γ₀ Γ₁} {P : Problem Γ₀} {sub : Development B P} {s : sub.Solutions}
    (below : sub.Evidence J s) :
    (Development.project ρ sub).Evidence J (fun _ => s) :=
  (.nil, fun _ => (.nil, below))

end
