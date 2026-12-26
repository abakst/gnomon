import DarkCorners.Problems.Refinement
import DarkCorners.Problems.Soundness

/-! # Refinement as a rule

A rule can replace a problem by the same problem in a finer context.

- `Rule.refine`: the subproblem is the lifted problem.
- `Rule.refineNarrow`: the subproblem is the lifted problem with a smaller
  machine. It is `refine` and `narrow` in one step. -/

open DarkCorners

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable {Γ₀ Γ₁ : Context F}

namespace Context.Refinement
variable (ρ : Context.Refinement Γ₀ Γ₁)

/-- The link from a problem to a problem in a finer context.

- The interpretations agree: an informal statement and its substitution are
  true in the same behaviors.
- The behaviors agree: the behavior of `Γ₀` is the restriction of the behavior
  of `Γ₁`.
- The machine is the fibre of the machine.
- A phenomenon is its image. -/
abbrev link : Link B Γ₀ :=
  .to Γ₁ (Interpretation.Along ρ.hom) (fun b b' => Restrict.restrict ρ.hom b' = b)
    ρ.diagram.fiber (fun p q => ρ.hom.map p = q)

/-- In models that agree, a list of statements and the lifted list are true
together. -/
theorem holds_of_agree {m : Γ₀.Model B} {m' : Γ₁.Model B}
    (interp : Interpretation.Along ρ.hom m.interpretation m'.interpretation)
    (behavior : Restrict.restrict ρ.hom m'.behavior = m.behavior) (ks : List Γ₀.K) :
    Holds m' Γ₁.stmts (ks.map ρ.key) ↔ Holds m Γ₀.stmts ks := by
  obtain ⟨i, b⟩ := m
  obtain rfl := behavior
  exact ρ.holds_lift interp ks m'.behavior

/-- A model for each context, from a model `m` of the finer context: `Γ₀` has
the restriction of `m`. -/
noncomputable def models (m : Γ₁.Model B) : ∀ Γ : Context F, Γ.Model B :=
  open Classical in
  Function.update m.everywhere Γ₀
    ⟨m.interpretation.restrict ρ.hom, Restrict.restrict ρ.hom m.behavior⟩

theorem models_upper (m : Γ₁.Model B) :
    ρ.models m Γ₀ = ⟨m.interpretation.restrict ρ.hom, Restrict.restrict ρ.hom m.behavior⟩ :=
  open Classical in Function.update_self ..

theorem models_lower (differ : Γ₀ ≠ Γ₁) (m : Γ₁.Model B) : ρ.models m Γ₁ = m :=
  open Classical in (Function.update_of_ne differ.symm ..).trans m.everywhere_self

/-- These models agree along the link of the refinement. -/
theorem models_agree (differ : Γ₀ ≠ Γ₁) (m : Γ₁.Model B) :
    Interpretation.Along ρ.hom (ρ.models m Γ₀).interpretation (ρ.models m Γ₁).interpretation ∧
      Restrict.restrict ρ.hom (ρ.models m Γ₁).behavior = (ρ.models m Γ₀).behavior := by
  rw [models_upper, models_lower ρ differ]
  exact ⟨m.interpretation.restrict_along ρ.hom, rfl⟩

end Context.Refinement

/-! ## The rules -/

variable [Vocabulary F B] {N : ConsistencyNotion F B}

/-- Refine the context of a problem.

    the lifted problem, in the finer context, has the solution `S.lift ρ`
    ─────────────────────────────────────────────────────────────────────
                             S solves P

`P` is the goal, and `S` is its specification, in the words of `Γ₀`. The rule
has one subproblem, `P.lift ρ`. It accepts only the solution `S.lift ρ`: a
different specification of the subproblem has perhaps no form in `Γ₀`. So a
rule below this one, for example `narrow`, must give a problem with this
solution.

The rule has no obligation, and it introduces no statement. -/
def Rule.refine [Extend B] [N.RefinementInvariant] (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) (S : Solution Γ₀.K) :
    Rule N Γ₀ where
  name := "refine"
  goal := P
  arity := 1
  link := fun _ => ρ.link
  subproblem := fun _ => P.lift ρ
  combine := fun _ => S
  accepts := fun S' => S' 0 = S.lift ρ
  decideAccepts := fun S' => inferInstanceAs (Decidable ((S' 0 : Solution Γ₁.K) = S.lift ρ))
  obligations := fun _ => []
  introduced := ∅
  solvesAt := fun _ _ _ hi accepted _ _ h => .of_lift ρ (hi 0) (accepted ▸ h 0)
  knows := fun _ _ _ hi hb _ _ hW _ j =>
    (ρ.holds_of_agree (hi j) (hb j) P.W).mpr (hW.mono Keys.subset_union_left)
  refines := fun _ _ _ hi hb accepted _ _ _ _ _ hS =>
    (ρ.holds_of_agree (hi 0) (hb 0) S.S).mp (by
      have h := hS 0
      rwa [accepted] at h)

/-- `P` in a finer context, with a smaller machine: the domains `removed` are
now in the environment. `W` is what is known about them. The requirements are
the specification `S` of `P`. -/
def Problem.refineNarrow (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) (S : Solution Γ₀.K)
    (removed : Finset Γ₁.diagram.Dom) (name : String) (W : List Γ₁.K)
    (scope : S.ScopeOK P := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads := by decide) : Problem Γ₁ :=
  (P.lift ρ).narrow (S.lift ρ) removed name W (scope.lift ρ) W_scope

/-- Refine the context, and move a part of the machine to the environment.

    P.W, S ⊢ P.R      W, S' ⊢ S.lift ρ      (in the finer context)
    ─────────────────────────────────
              S solves P

`P` is the goal, and `S` is its specification, in the words of `Γ₀`. The
subproblem is `P.refineNarrow ρ S removed name W`.

The obligations about `P` and `S` are in the context of `P`:

- `adequate`: the domain knowledge of `P` and `S` give the requirements;
- the claim of the `Narrowing` about the goal (`how.goal`). For relative
  consistency: the machine cannot make the domain knowledge of `P` false.

One obligation is in the finer context, because it is about the new parts:

- the claim of the `Narrowing` about the part that moved (`how.part`). For
  relative consistency: the machine can make `W` true.

The statements of `W` that are not domain knowledge of `P` are introduced, in
the finer context. As for `narrow`, the `Narrowing` can have a condition on
the two problems (`ok`).

The rule is `narrow` in the finer context, below `refine`. The claim about
the goal goes to the finer context (`Narrowing.goal_lift`).

`how` is the `Narrowing`: see `Rule.refineNarrow` and `Rule.refineAssume`.
`assumed` has the statements of `W` that are about the environment. -/
def Rule.refineNarrowWith [Extend B] [N.RefinementInvariant]
    [DependsOnScope Γ₁.signature (B Γ₁.signature) (F Γ₁.signature)]
    (how : Narrowing N)
    (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) (S : Solution Γ₀.K)
    (removed : Finset Γ₁.diagram.Dom) (name : String) (W assumed : List Γ₁.K)
    (ruleName : String)
    (scope : S.ScopeOK P := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads := by decide)
    (ok : how.ok (P.lift ρ)
      (P.refineNarrow ρ S removed name W scope W_scope) := by decide) :
    Rule N Γ₀ :=
  let L := P.refineNarrow ρ S removed name W scope W_scope
  -- The rule `narrow` in the finer context.
  let below : Rule N Γ₁ :=
    .narrow how (P.lift ρ) (S.lift ρ) removed name W (scope.lift ρ) W_scope ok
  -- The obligations of `narrow` follow from the obligations of this rule.
  have side {i : Γ₀.Interp B} {i' : Γ₁.Interp B} (along : Interpretation.Along ρ.hom i i')
      (upper : ∀ o ∈ [Claim.adequate P S, how.goal P S], Models.satisfies i o)
      (lower : ∀ o ∈ [how.part (P.lift ρ) L], Models.satisfies i' o)
      (S' : Fin 1 → Solution Γ₁.K) : ∀ o ∈ below.obligations S', Models.satisfies i' o := by
    intro o ho
    simp only [below, Rule.narrow, Rule.within, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact (Claim.satisfies_adequate _ _ _).mpr (Solution.AdequateAt.lift ρ along
        ((Claim.satisfies_adequate _ _ _).mp (upper (.adequate P S) (by simp))))
    · exact lower _ (List.mem_singleton_self _)
    · exact how.goal_lift ρ P S along (upper (how.goal P S) (by simp))
  { name := ruleName
    goal := P
    arity := 1
    link := fun _ => ρ.link
    subproblem := fun _ => L
    combine := fun _ => S
    obligations := fun _ => [.adequate P S, how.goal P S]
    below := fun _ _ => [how.part (P.lift ρ) L]
    introduced := ∅
    introducedBelow := fun _ => Keys.sdiff W (P.lift ρ).W
    assumedBelow := fun _ => assumed
    solvesAt := fun _ i' S' hi _ upper lower h =>
      .of_lift ρ (hi 0) (below.solvesAt (i' 0) (fun _ => i' 0) S' (fun _ => rfl) trivial
        (side (hi 0) upper (lower 0) S') (fun _ => nofun) (Fin.forall_fin_one.mpr (h 0)))
    knows := fun _ m' S' hi hb upper lower hW hI => Fin.forall_fin_one.mpr
      (below.knows (m' 0) (fun _ => m' 0) S' (fun _ => rfl) (fun _ => rfl)
        (side (hi 0) upper (lower 0) S') (fun _ => nofun)
        ((holds_union _ _ _ _).mpr
          ⟨(ρ.holds_of_agree (hi 0) (hb 0) P.W).mpr (hW.mono Keys.subset_union_left), hI 0⟩)
        (fun _ => (holds_empty _ _).mpr trivial) (0 : Fin 1))
    refines := fun _ m' S' hi hb _ upper lower h hW hI hS =>
      (ρ.holds_of_agree (hi 0) (hb 0) S.S).mp
        (below.refines (m' 0) (fun _ => m' 0) S' (fun _ => rfl) (fun _ => rfl) trivial
          (side (hi 0) upper (lower 0) S') (fun _ => nofun) (Fin.forall_fin_one.mpr (h 0))
          ((holds_union _ _ _ _).mpr
            ⟨(ρ.holds_of_agree (hi 0) (hb 0) P.W).mpr (hW.mono Keys.subset_union_left), hI 0⟩)
          (fun _ => (holds_empty _ _).mpr trivial) (Fin.forall_fin_one.mpr (hS 0))) }

/-- Refine the context, and move a part of the machine to the environment.
See `Rule.refineNarrowWith`: this is the rule with the `Narrowing` of the
notion (`HasNarrowing`), and with no statement about the environment. -/
def Rule.refineNarrow [Extend B] [N.RefinementInvariant] [how : HasNarrowing N]
    [DependsOnScope Γ₁.signature (B Γ₁.signature) (F Γ₁.signature)]
    (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) (S : Solution Γ₀.K)
    (removed : Finset Γ₁.diagram.Dom) (name : String) (W : List Γ₁.K)
    (scope : S.ScopeOK P := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads := by decide)
    (ok : how.narrowing.ok (P.lift ρ)
      (P.refineNarrow ρ S removed name W scope W_scope) := by decide) :
    Rule N Γ₀ :=
  .refineNarrowWith how.narrowing ρ P S removed name W ∅ "refine and narrow" scope W_scope ok

/-- As `Rule.refineNarrow`, with statements about the environment.

`W` can have statements that are not about the removed parts: they relate the
environment to the new phenomena. `assumed` names them. Example: "while the
legs deploy, the radar does not sense 40 m before the next tick of the
clock".

The obligation in the finer context is the claim of the second `Narrowing` of
the notion (`HasAssumeNarrowing`). For relative consistency it is
`Claim.conservative`:
`W` excludes no behavior of the environment. For each behavior that
satisfies the domain knowledge of `P`, a behavior satisfies `W` and has the
same values for each phenomenon that the environment of `P` controls,
visible or hidden.

So a statement of `W` can read a phenomenon that the machine of `P` does not
see. The scope check of a completed development (`platformScope`) does not
apply to the statements of `assumed`, and a report shows them apart from the
statements about the inside of the machine. A person must still review them:
they are a hypothesis of the end-to-end claim. -/
def Rule.refineAssume [Extend B] [N.RefinementInvariant] [how : HasAssumeNarrowing N]
    [DependsOnScope Γ₁.signature (B Γ₁.signature) (F Γ₁.signature)]
    (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) (S : Solution Γ₀.K)
    (removed : Finset Γ₁.diagram.Dom) (name : String) (W assumed : List Γ₁.K)
    (scope : S.ScopeOK P := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads := by decide)
    (ok : how.narrowing.ok (P.lift ρ)
      (P.refineNarrow ρ S removed name W scope W_scope) := by decide) :
    Rule N Γ₀ :=
  .refineNarrowWith how.narrowing ρ P S removed name W assumed "refine, narrow and assume"
    scope W_scope ok

/-! ## Developments -/

/-- `P` with the specification `S`, and a development of `P` in a finer
context. The solution of that development must be `S.lift ρ`. -/
def Development.refine [Extend B] [N.RefinementInvariant] (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀)
    (S : Solution Γ₀.K) (sub : Development N (P.lift ρ)) : Development N P :=
  .apply (Rule.refine ρ P S) (fun _ => sub)

/-- `P` with the specification `S`, and a development of `P` in a finer
context with a smaller machine. Lean finds the removed domains, the name and
the domain knowledge of the smaller problem from the problem of `sub`. -/
def Development.refineNarrow [Extend B] [N.RefinementInvariant] [how : HasNarrowing N]
    [DependsOnScope Γ₁.signature (B Γ₁.signature) (F Γ₁.signature)]
    (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) (S : Solution Γ₀.K)
    {removed : Finset Γ₁.diagram.Dom} {name : String} {W : List Γ₁.K}
    {scope : S.ScopeOK P}
    {W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads}
    (sub : Development N (P.refineNarrow ρ S removed name W scope W_scope))
    (ok : how.narrowing.ok (P.lift ρ)
      (P.refineNarrow ρ S removed name W scope W_scope) := by decide) :
    Development N P :=
  .apply (Rule.refineNarrow ρ P S removed name W scope W_scope ok) (fun _ => sub)

/-- As `Development.refineNarrow`, for the rule `refineAssume`. `assumed` has
the statements of the domain knowledge of the smaller problem that are about
the environment. -/
def Development.refineAssume [Extend B] [N.RefinementInvariant] [how : HasAssumeNarrowing N]
    [DependsOnScope Γ₁.signature (B Γ₁.signature) (F Γ₁.signature)]
    (ρ : Context.Refinement Γ₀ Γ₁) (P : Problem Γ₀) (S : Solution Γ₀.K)
    (assumed : List Γ₁.K)
    {removed : Finset Γ₁.diagram.Dom} {name : String} {W : List Γ₁.K}
    {scope : S.ScopeOK P}
    {W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads}
    (sub : Development N (P.refineNarrow ρ S removed name W scope W_scope))
    (ok : how.narrowing.ok (P.lift ρ)
      (P.refineNarrow ρ S removed name W scope W_scope) := by decide) :
    Development N P :=
  .apply (Rule.refineAssume ρ P S removed name W assumed scope W_scope ok) (fun _ => sub)

variable {J : ∀ Γ : Context F, Justification (Claim B Γ)}

/-- Evidence for a use of `refine`: the evidence for the development below
it. -/
def Development.Evidence.refine [Extend B] [N.RefinementInvariant] {ρ : Context.Refinement Γ₀ Γ₁} {P : Problem Γ₀}
    {S : Solution Γ₀.K} {sub : Development N (P.lift ρ)} {s : sub.Solutions}
    (below : sub.Evidence J s) :
    (Development.refine ρ P S sub).Evidence J (fun _ => s) :=
  (.nil, fun _ => (.nil, below))

/-- Evidence for a use of `refineNarrow`: for its two obligations in the
context of the goal, for its obligation in the finer context, and for the
development of the smaller problem. -/
def Development.Evidence.refineNarrow [Extend B] [N.RefinementInvariant] [how : HasNarrowing N]
    [DependsOnScope Γ₁.signature (B Γ₁.signature) (F Γ₁.signature)]
    {ρ : Context.Refinement Γ₀ Γ₁} {P : Problem Γ₀} {S : Solution Γ₀.K}
    {removed : Finset Γ₁.diagram.Dom} {name : String} {W : List Γ₁.K}
    {scope : S.ScopeOK P}
    {W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads}
    {sub : Development N (P.refineNarrow ρ S removed name W scope W_scope)} {s : sub.Solutions}
    {ok : how.narrowing.ok (P.lift ρ) (P.refineNarrow ρ S removed name W scope W_scope)}
    (adequate : J Γ₀ (.adequate P S)) (goal : J Γ₀ (how.narrowing.goal P S))
    (part : J Γ₁ (how.narrowing.part (P.lift ρ)
      (P.refineNarrow ρ S removed name W scope W_scope)))
    (below : sub.Evidence J s) :
    (Development.refineNarrow ρ P S sub ok).Evidence J (fun _ => s) :=
  (.cons adequate (.cons goal .nil), fun _ => (.cons part .nil, below))

/-- Evidence for a use of `refineAssume`: as for `refineNarrow`, but the
obligation in the finer context is the claim of the second `Narrowing`. -/
def Development.Evidence.refineAssume [Extend B] [N.RefinementInvariant]
    [how : HasAssumeNarrowing N]
    [DependsOnScope Γ₁.signature (B Γ₁.signature) (F Γ₁.signature)]
    {ρ : Context.Refinement Γ₀ Γ₁} {P : Problem Γ₀} {S : Solution Γ₀.K}
    {assumed : List Γ₁.K}
    {removed : Finset Γ₁.diagram.Dom} {name : String} {W : List Γ₁.K}
    {scope : S.ScopeOK P}
    {W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ₁.stmts k) : PhenSet Γ₁.signature),
      Γ₁.diagram.classOf ((P.lift ρ).machine \ removed) p ∈ envReads}
    {sub : Development N (P.refineNarrow ρ S removed name W scope W_scope)} {s : sub.Solutions}
    {ok : how.narrowing.ok (P.lift ρ) (P.refineNarrow ρ S removed name W scope W_scope)}
    (adequate : J Γ₀ (.adequate P S)) (goal : J Γ₀ (how.narrowing.goal P S))
    (part : J Γ₁ (how.narrowing.part (P.lift ρ)
      (P.refineNarrow ρ S removed name W scope W_scope)))
    (below : sub.Evidence J s) :
    (Development.refineAssume ρ P S assumed sub ok).Evidence J (fun _ => s) :=
  (.cons adequate (.cons goal .nil), fun _ => (.cons part .nil, below))

end
