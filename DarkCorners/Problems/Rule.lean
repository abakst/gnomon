import DarkCorners.Core
import DarkCorners.Problems.Basic

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] {Γ : Context F}
variable {B : Type} [Behavior Γ.signature B] [Models B (F Γ.signature)]

/-- The statement is one informal statement: a sentence with no formula. -/
def Stmt.is_informal_statement {A : Type} {Sig : Signature} (s : Stmt Sig A) : Bool :=
  match s.statement with
  | .atom (.informal _) => true
  | _ => false

variable (Γ) in
/-- The claims that a development uses as obligations. A claim is about a
problem and a solution, or it is a reading of a statement of a problem. -/
inductive Claim where
  /-- In each behavior, `W` and `S` give `R`. -/
  | adequate (P : Problem Γ) (S : Solution Γ.K)
  /-- The machine can satisfy `S`, and it cannot make `W` false. -/
  | realizable (P : Problem Γ) (S : Solution Γ.K)
  /-- The machine cannot make `W` false. This is the second part of
  `realizable`. -/
  | envFeasible (P : Problem Γ) (S : Solution Γ.K)
  /-- The machine can satisfy `S`. This is the first part of `realizable`. -/
  | specFeasible (P : Problem Γ) (S : Solution Γ.K)
  /-- `read` is a reading of the informal statement `informal`: the two are
  true in the same behaviors. A reading is only of an informal statement, and
  it reads no phenomenon outside the scope of that statement. -/
  | reading (P : Problem Γ) (informal read : Γ.K)
      (isInformal : (Γ.stmts informal).is_informal_statement)
      (scope : (Scope.scope (Γ.stmts read) : PhenSet Γ.signature) ⊆
        Scope.scope (Γ.stmts informal))

/-- The problem of a claim. -/
def Claim.problem : Claim Γ -> Problem Γ
  | adequate P _ | realizable P _ | envFeasible P _ | specFeasible P _ | reading P _ _ _ _ => P

/-- The solution of a claim. A reading has no solution: the value is a
solution with no statement. -/
def Claim.solution : Claim Γ -> Solution Γ.K
  | adequate _ S | realizable _ S | envFeasible _ S | specFeasible _ S => S
  | reading P _ _ _ _ => ⟨P.name, ∅⟩

/-- The two statements of a reading. -/
def Claim.statements : Claim Γ -> Option (Γ.K × Γ.K)
  | reading _ informal read _ _ => some (informal, read)
  | _ => none

/-- The kind of a claim, as a number. -/
def Claim.tag : Claim Γ -> Nat
  | adequate _ _ => 0 | realizable _ _ => 1 | envFeasible _ _ => 2 | reading _ _ _ _ _ => 3
  | specFeasible _ _ => 4

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (Claim Γ) := fun c d =>
  decidable_of_iff (c.tag = d.tag ∧ c.problem = d.problem ∧ c.solution = d.solution ∧
      c.statements = d.statements)
    ⟨fun h => by
      cases c <;> cases d <;>
        simp_all [Claim.tag, Claim.problem, Claim.solution, Claim.statements],
     fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The meaning of a claim at the interpretation `i`. -/
def Claim.holdsAt (i : Interpretation Γ.signature B) : Claim Γ -> Prop
  | adequate P S => S.AdequateAt P i
  | realizable P S => S.RealizableAt P i
  | envFeasible P S =>
      ∀ b, Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts P.W -> S.EnvFeasibleAt P i b
  | specFeasible P S =>
      ∀ b, Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts P.W -> S.SpecFeasibleAt P i b
  | reading _ informal read _ _ =>
      ∀ b : B, Models.satisfies (⟨i, b⟩ : Structure Γ.signature B) (Γ.stmts informal) ↔
        Models.satisfies (⟨i, b⟩ : Structure Γ.signature B) (Γ.stmts read)

instance : Models (Interpretation Γ.signature B) (Claim Γ) where
  satisfies := Claim.holdsAt

end

variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)]
variable [∀ S, Models (B S) (F S)] {Γ : Context F}

variable (B Γ) in
/-- A rule changes a problem (the goal) into subproblems. It gives a function
that makes a solution of the goal from solutions of the subproblems.

A rule has obligations: claims about the solutions of the subproblems. A claim
is true or false at an interpretation of the informal statements. Each use of
the rule must give evidence for each obligation.

`solvesAt` is at one interpretation `i`: if the obligations are true at `i`
and each solution solves its subproblem at `i`, then the combined solution
solves the goal at `i`.

The specification of the goal can be different from the specifications of the
subproblems. The last three fields connect them, for the end-to-end claim:

- `introduced`: statements that the rule adds for its subproblems, and that
  are not domain knowledge of the goal. They are about the machine of the
  goal;
- `knows`: the domain knowledge of the goal and the introduced statements
  give the domain knowledge of each subproblem;
- `refines`: with these, the specifications of the subproblems give the
  specification of the goal. -/
structure Rule where
  /-- The name of the reasoning step, for example "formalize". -/
  name : String
  goal : Problem Γ
  arity : Nat
  subproblem : Fin arity -> Problem Γ
  combine : (Fin arity -> Solution Γ.K) -> Solution Γ.K
  obligations : (Fin arity -> Solution Γ.K) -> List (Claim Γ)
  solvesAt :
    ∀ (i : Interpretation Γ.signature (B Γ.signature)) (S : Fin arity -> Solution Γ.K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, Solution.SolvesAt (S j) (subproblem j) i) ->
      Solution.SolvesAt (combine S) goal i
  introduced : Finset Γ.K
  knows :
    ∀ (i : Interpretation Γ.signature (B Γ.signature)) (S : Fin arity -> Solution Γ.K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      ∀ b : B Γ.signature,
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (goal.W ∪ introduced) ->
        ∀ j, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (subproblem j).W
  refines :
    ∀ (i : Interpretation Γ.signature (B Γ.signature)) (S : Fin arity -> Solution Γ.K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, Solution.SolvesAt (S j) (subproblem j) i) ->
      ∀ b : B Γ.signature,
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (goal.W ∪ introduced) ->
        (∀ j, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (S j).S) ->
          Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (combine S).S

/-! ## Narrow -/

/-- `G` with a smaller machine: the domains `removed` are now in the
environment. `W` is what is known about them. The requirements are the
specification `D` of `G`.

`D` is in the scope of `G`, so its statements are in the scope of the
requirements of the smaller problem: what the environment of `G` reads, the
environment of a smaller machine reads. -/
def Problem.narrow (G : Problem Γ) (D : Solution Γ.K) (removed : Finset Γ.diagram.Dom)
    (name : String) (W : Finset Γ.K)
    (scope : D.ScopeOK G := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
      Γ.diagram.classOf (G.machine \ removed) p ∈ envReads := by decide) : Problem Γ where
  name := name
  machine := G.machine \ removed
  W := W
  R := D.S
  W_scope := W_scope
  R_scope := fun k hk p hp =>
    (Γ.diagram.classOf_narrow Finset.sdiff_subset p).2.1 (Finset.mem_inter.mp (scope k hk p hp)).1

/-- **The machine can satisfy `D`, from below.**

`G` has the specification `D`. `L` has `D` as its requirements, and the
specification `S`. If

- `S` solves `L`,
- the machine of `G` can make the domain knowledge of `L` true (`can`), and
- the machine of `L` sees each phenomenon of the environment that the machine
  of `G` sees (`visible`),

then the machine of `G` can satisfy `D`. The proof uses the scope, the
adequacy and the two parts of the realizability of `L`. -/
theorem Solution.specFeasible_of_below [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (G L : Problem Γ) (D S : Solution Γ.K) (i : Interpretation Γ.signature (B Γ.signature))
    (requires : L.R = D.S)
    (visible : G.envVisible ⊆ L.envVisible)
    (solves : S.SolvesAt L i)
    (can : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts G.W →
      (⟨L.name, L.W⟩ : Solution Γ.K).SpecFeasibleAt G i b) :
    ∀ b : B Γ.signature,
      Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts G.W →
        D.SpecFeasibleAt G i b := by
  intro b hW
  obtain ⟨scope, adequate, realizable⟩ := solves
  -- 1. The machine of `G` makes the knowledge of `L` true.
  obtain ⟨b₀, a₀, hK⟩ := can b hW
  -- 2. The machine of `L` satisfies `S`.
  obtain ⟨⟨b₁, a₁, hS₁⟩, envFeasible⟩ := realizable b₀ hK
  -- 3. The knowledge of `L` is true again.
  obtain ⟨b₂, a₂, hK₂⟩ := envFeasible b₁ a₁ hS₁
  -- 4. `S` is still true: it reads nothing that step 3 changed.
  have seen : L.envVisible ⊆ L.notEnvHidden := fun p hp => by
    have ev := (Finset.mem_filter.mp hp).2
    simp only [Problem.notEnvHidden, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ev]; decide
  have hS₂ : Holds (⟨i, b₂⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts S.S := fun k hk =>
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

/-- Narrow the machine: move a part of the machine of `G` to the environment.

    G.W, D ⊢ G.R        W, S ⊢ D        (the machine of the second is smaller)
    ─────────────────────────────────
           D solves G

`G` is the goal, and `D` is its specification. The rule has one subproblem,
`G.narrow D removed name W`: the machine without the domains `removed`, what
is known about those domains (`W`), and `D` as the requirements. The
specification of the higher problem is the requirement of the lower problem.

The obligations are:

- `adequate`: the domain knowledge of `G` and `D` give the requirements;
- `specFeasible`: the machine of `G` can make `W` true. This is about the
  part that moved: it can do what `W` says;
- `envFeasible`: the machine of `G` cannot make the domain knowledge of `G`
  false.

That the machine of `G` can satisfy `D` is not an obligation. It follows from
the solution of the subproblem (`Solution.specFeasible_of_below`). For this,
the smaller machine must see each phenomenon of the environment that the
machine of `G` sees (`visible`).

The statements of `W` that are not domain knowledge of `G` are `introduced`.
With them, the specification of the subproblem gives `D` (`refines`). -/
def Rule.narrow [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (G : Problem Γ) (D : Solution Γ.K) (removed : Finset Γ.diagram.Dom)
    (name : String) (W : Finset Γ.K)
    (scope : D.ScopeOK G := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
      Γ.diagram.classOf (G.machine \ removed) p ∈ envReads := by decide)
    (visible : G.envVisible ⊆ (G.narrow D removed name W scope W_scope).envVisible := by decide) :
    Rule B Γ where
  name := "narrow"
  goal := G
  arity := 1
  subproblem := fun _ => G.narrow D removed name W scope W_scope
  combine := fun _ => D
  obligations := fun _ => [.adequate G D, .specFeasible G ⟨name, W⟩, .envFeasible G D]
  solvesAt := fun i S side hsub =>
    ⟨scope, side (.adequate G D) (by simp), fun b hW =>
      ⟨Solution.specFeasible_of_below G (G.narrow D removed name W scope W_scope) D (S 0) i rfl
          visible (hsub 0) (side (.specFeasible G ⟨name, W⟩) (by simp)) b hW,
        side (.envFeasible G D) (by simp) b hW⟩⟩
  introduced := W \ G.W
  knows := fun _ _ _ _ h _ => h.mono fun k hk => by
    by_cases hG : k ∈ G.W
    · exact Finset.mem_union_left _ hG
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hG⟩)
  refines := fun i S _ hsub b h hS k hk =>
    (hsub 0).2.1 k hk b ((holds_union _ _ _ _).mpr
      ⟨h.mono fun k hk => by
        by_cases hG : k ∈ G.W
        · exact Finset.mem_union_left _ hG
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk, hG⟩), hS 0⟩)

/-! ## Formalize -/

/-- The statements of the first parts of a list of pairs hold if each one
holds. -/
theorem holds_map_toFinset {M K X ι : Type} [DecidableEq K] [Models M X] (m : M) (t : Table K X)
    (l : List ι) (f : ι → K) :
    Holds m t (l.map f).toFinset ↔ ∀ p ∈ l, Models.satisfies m (t (f p)) := by
  simp [Holds]

/-- A pair of two different statements can be a reading: the first is an
informal statement, and the scope of the second is in the scope of the
first. A pair of one statement with itself needs nothing. -/
def Rule.CanRead (Γ : Context F) (p : Γ.K × Γ.K) : Prop :=
  p.1 ≠ p.2 → (Γ.stmts p.1).is_informal_statement ∧
    (Scope.scope (Γ.stmts p.2) : PhenSet Γ.signature) ⊆ Scope.scope (Γ.stmts p.1)

instance (p : Γ.K × Γ.K) : Decidable (Rule.CanRead Γ p) := by
  unfold Rule.CanRead; infer_instance

/-- The readings of a list of pairs of statements: one claim for each pair of
two different statements. -/
def Rule.readings (H : Problem Γ) (pairs : List (Γ.K × Γ.K))
    (can : ∀ p ∈ pairs, Rule.CanRead Γ p) : List (Claim Γ) :=
  (pairs.filter fun p => p.1 ≠ p.2).pmap
    (fun p (h : p ∈ pairs ∧ p.1 ≠ p.2) =>
      .reading H p.1 p.2 (can p h.1 h.2).1 (can p h.1 h.2).2)
    (fun p hp => ⟨List.mem_of_mem_filter hp, by simpa using (List.mem_filter.mp hp).2⟩)

/-- If the readings of a list of pairs are true, the two statements of each
pair are true in the same behaviors. -/
theorem Rule.readings_same (H : Problem Γ) (pairs : List (Γ.K × Γ.K))
    (can : ∀ p ∈ pairs, Rule.CanRead Γ p) (i : Interpretation Γ.signature (B Γ.signature))
    (side : ∀ o ∈ Rule.readings H pairs can, Models.satisfies i o) :
    ∀ p ∈ pairs, ∀ b : B Γ.signature,
      Models.satisfies (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) (Γ.stmts p.1) ↔
        Models.satisfies (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) (Γ.stmts p.2) := by
  intro p hp b
  by_cases h : p.1 = p.2
  · rw [h]
  · exact side (.reading H p.1 p.2 (can p hp h).1 (can p hp h).2)
      (List.mem_pmap.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using h⟩, rfl⟩) b

/-- Formalize: replace statements of a problem by their readings.

    L.W, S ⊢ L.R      each statement of H.W and H.R has its reading in L
    ─────────────────────────────────────────────────────────────────
                          H.W, S ⊢ H.R

`H` has the statements as they were told. `L` has a reading of each one,
usually a formula. `W` and `R` are the pairs: a statement of `H` with its
reading in `L`. A statement that is its own reading stays. Each other
statement of `H` must be informal, and the scope of its reading must be in
its scope (`can`): the rule needs this to make its `reading` claims.

The rule has one subproblem, `L`, with the same machine. The solution of the
goal is the solution of `L`, and the rule introduces no statement. The obligations are one `reading` for each pair
of two different statements: the two statements are true in the same
behaviors.
 -/
def Rule.formalize (H L : Problem Γ) (W R : List (Γ.K × Γ.K))
    (machine : H.machine = L.machine := by decide)
    (toldW : H.W = (W.map Prod.fst).toFinset := by decide)
    (readW : L.W = (W.map Prod.snd).toFinset := by decide)
    (toldR : H.R = (R.map Prod.fst).toFinset := by decide)
    (readR : L.R = (R.map Prod.snd).toFinset := by decide)
    (can : ∀ p ∈ W ++ R, Rule.CanRead Γ p := by decide) :
    Rule B Γ where
  name := "formalize"
  goal := H
  arity := 1
  subproblem := fun _ => L
  combine := fun S => S 0
  obligations := fun _ => Rule.readings H (W ++ R) can
  solvesAt := by
    intro i S side hsub
    have hL : (S 0).SolvesAt L i := hsub 0
    -- The two statements of each pair are true in the same behaviors.
    have same := Rule.readings_same H (W ++ R) can i side
    have hW : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.W ↔
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.W := by
      intro b
      rw [toldW, readW, holds_map_toFinset, holds_map_toFinset]
      exact forall₂_congr fun p hp => same p (List.mem_append_left _ hp) b
    have hR : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.R ↔
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.R := by
      intro b
      rw [toldR, readR, holds_map_toFinset, holds_map_toFinset]
      exact forall₂_congr fun p hp => same p (List.mem_append_right _ hp) b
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
    refine ⟨?_, ?_, ?_⟩
    · intro k hk p hp
      rw [hc]
      exact hL.1 k hk p hp
    · intro r hr b hWS
      rw [holds_union] at hWS
      have given : Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.R := fun r' hr' =>
        hL.2.1 r' hr' b ((holds_union _ _ _ _).mpr ⟨(hW b).mp hWS.1, hWS.2⟩)
      exact (hR b).mpr given r hr
    · intro b hWb
      have below := hL.2.2 b ((hW b).mp hWb)
      refine ⟨?_, ?_⟩
      · obtain ⟨b', agree, hS⟩ := below.1
        exact ⟨b', hv ▸ agree, hS⟩
      · intro b' agree hS
        obtain ⟨b'', agree', hW'⟩ := below.2 b' (hv ▸ agree) hS
        exact ⟨b'', hn ▸ agree', (hW b'').mpr hW'⟩
  introduced := ∅
  knows := by
    intro i S side b h j
    have hH : Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.W :=
      h.mono Finset.subset_union_left
    rw [toldW, holds_map_toFinset] at hH
    show Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.W
    rw [readW, holds_map_toFinset]
    exact fun p hp =>
      (Rule.readings_same H (W ++ R) can i side p (List.mem_append_left _ hp) b).mp (hH p hp)
  refines := fun _ _ _ _ _ _ h => h 0
