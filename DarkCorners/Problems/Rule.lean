module

public import DarkCorners.Core
public import DarkCorners.Problems.Narrowing

@[expose] public section

open DarkCorners

variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B] [Vocabulary F B]
variable {N : ConsistencyNotion F B} {Γ : Context F}

/-! ## Rules -/

/-- Where a subproblem of a rule is: in the context of the goal, or in another
context. -/
inductive Link (B : Signature → Type) [∀ S, Behavior S (B S)] (Γ : Context F) : Type 1 where
  /-- The subproblem is in the context of the goal. -/
  | same
  /-- The subproblem is in the context `Γ'`. The link says when two
  interpretations agree, when two behaviors agree, and which domains of `Γ'`
  a machine of `Γ` is. `phenomenon p q` says that the phenomenon `p` of `Γ`
  is the phenomenon `q` of `Γ'`: a report shows it, and no proof uses it. A
  phenomenon of `Γ` can have no phenomenon in `Γ'` (the link forgets it), and
  a phenomenon of `Γ'` can have none in `Γ` (it is new). -/
  | to (Γ' : Context F)
      (interp : Γ.Interp B → Γ'.Interp B → Prop)
      (behavior : B Γ.signature → B Γ'.signature → Prop)
      (machine : Finset Γ.diagram.Dom → Finset Γ'.diagram.Dom)
      (phenomenon : Γ.signature.Phenomenon → Γ'.signature.Phenomenon → Bool)

namespace Link

/-- The context of the subproblem. -/
@[reducible] def context : Link B Γ → Context F
  | .same => Γ
  | .to Γ' _ _ _ _ => Γ'

/-- The interpretations of the two contexts agree. In one context they are
equal. -/
def interp : (l : Link B Γ) → Γ.Interp B → l.context.Interp B → Prop
  | .same, i, i' => i' = i
  | .to _ r _ _ _, i, i' => r i i'

/-- The behaviors of the two contexts agree. In one context they are equal. -/
def behavior : (l : Link B Γ) → B Γ.signature → B l.context.signature → Prop
  | .same, b, b' => b' = b
  | .to _ _ r _ _, b, b' => r b b'

end Link

variable (N Γ) in
/-- A rule changes a problem (the goal) into subproblems. It gives a function
that makes a solution of the goal from solutions of the subproblems.

A subproblem can be in another context than the goal (`link`).

A rule has obligations: claims about the solutions of the subproblems. A claim
is true or false at an interpretation of the informal statements.
`obligations` are in the context of the goal, and `below j` are in the context
of the subproblem `j`. Each use of the rule must give evidence for each
obligation.

A rule can refuse solutions (`accepts`). Lean decides it.

`solvesAt` is at one interpretation for each context: if the interpretations
agree, the obligations are true, and each solution solves its subproblem, then
the combined solution solves the goal.

The specification of the goal can be different from the specifications of the
subproblems. The other fields connect them, for the end-to-end claim:

- `introduced`: statements that the rule adds for its subproblems, and that
  are not domain knowledge of the goal. They are about the machine of the
  goal. `introducedBelow j` are those in the context of the subproblem `j`;
- `assumedBelow j`: the statements of `introducedBelow j` that are about the
  environment and not about the machine. The rule must have an obligation
  that shows that they exclude no behavior of the environment
  (the claim `part` of the `Narrowing` of the rule `refineAssume`). The scope check of a completed development does
  not apply to them, and a report shows them apart;
- `knows`: the domain knowledge of the goal and the introduced statements
  give the domain knowledge of each subproblem;
- `refines`: with these, the specifications of the subproblems give the
  specification of the goal.

If all problems of a rule are in one context, use `LocalRule` and
`Rule.within`. -/
structure Rule where
  /-- The name of the reasoning step, for example "formalize". -/
  name : String
  goal : Problem Γ
  arity : Nat
  link : Fin arity → Link B Γ
  subproblem : ∀ j, Problem (link j).context
  combine : (∀ j, Solution (link j).context.K) → Solution Γ.K
  accepts : (∀ j, Solution (link j).context.K) → Prop := fun _ => True
  decideAccepts : ∀ S, Decidable (accepts S) := by exact fun _ => .isTrue trivial
  obligations : (∀ j, Solution (link j).context.K) → List (Claim B Γ)
  below : (∀ j, Solution (link j).context.K) → ∀ j, List (Claim B (link j).context) :=
    fun _ _ => []
  introduced : List Γ.K
  introducedBelow : ∀ j, List (link j).context.K := fun _ => ∅
  assumedBelow : ∀ j, List (link j).context.K := fun _ => ∅
  solvesAt :
    ∀ (i : Γ.Interp B) (i' : ∀ j, (link j).context.Interp B)
      (S : ∀ j, Solution (link j).context.K),
      (∀ j, (link j).interp i (i' j)) ->
      accepts S ->
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, ∀ o ∈ below S j, Models.satisfies (i' j) o) ->
      (∀ j, (S j).SolvesAt N (subproblem j) (i' j)) ->
      (combine S).SolvesAt N goal i
  knows :
    ∀ (m : Γ.Model B) (m' : ∀ j, (link j).context.Model B)
      (S : ∀ j, Solution (link j).context.K),
      (∀ j, (link j).interp m.interpretation (m' j).interpretation) ->
      (∀ j, (link j).behavior m.behavior (m' j).behavior) ->
      (∀ o ∈ obligations S, Models.satisfies m.interpretation o) ->
      (∀ j, ∀ o ∈ below S j, Models.satisfies (m' j).interpretation o) ->
      Holds m Γ.stmts (goal.W ∪ introduced) ->
      (∀ j, Holds (m' j) (link j).context.stmts (introducedBelow j)) ->
        ∀ j, Holds (m' j) (link j).context.stmts (subproblem j).W
  refines :
    ∀ (m : Γ.Model B) (m' : ∀ j, (link j).context.Model B)
      (S : ∀ j, Solution (link j).context.K),
      (∀ j, (link j).interp m.interpretation (m' j).interpretation) ->
      (∀ j, (link j).behavior m.behavior (m' j).behavior) ->
      accepts S ->
      (∀ o ∈ obligations S, Models.satisfies m.interpretation o) ->
      (∀ j, ∀ o ∈ below S j, Models.satisfies (m' j).interpretation o) ->
      (∀ j, (S j).SolvesAt N (subproblem j) (m' j).interpretation) ->
      Holds m Γ.stmts (goal.W ∪ introduced) ->
      (∀ j, Holds (m' j) (link j).context.stmts (introducedBelow j)) ->
      (∀ j, Holds (m' j) (link j).context.stmts (S j).S) ->
        Holds m Γ.stmts (combine S).S

variable (N Γ) in
/-- The data of a rule with all its problems in one context. See `Rule` for
the fields. `Rule.within` makes the rule. -/
structure LocalRule where
  /-- The name of the reasoning step, for example "formalize". -/
  name : String
  goal : Problem Γ
  arity : Nat
  subproblem : Fin arity -> Problem Γ
  combine : (Fin arity -> Solution Γ.K) -> Solution Γ.K
  obligations : (Fin arity -> Solution Γ.K) -> List (Claim B Γ)
  solvesAt :
    ∀ (i : Interpretation Γ.signature (B Γ.signature)) (S : Fin arity -> Solution Γ.K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, Solution.SolvesAt N (S j) (subproblem j) i) ->
      Solution.SolvesAt N (combine S) goal i
  introduced : List Γ.K
  knows :
    ∀ (i : Interpretation Γ.signature (B Γ.signature)) (S : Fin arity -> Solution Γ.K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      ∀ b : B Γ.signature,
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (goal.W ∪ introduced) ->
        ∀ j, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (subproblem j).W
  refines :
    ∀ (i : Interpretation Γ.signature (B Γ.signature)) (S : Fin arity -> Solution Γ.K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, Solution.SolvesAt N (S j) (subproblem j) i) ->
      ∀ b : B Γ.signature,
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (goal.W ∪ introduced) ->
        (∀ j, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (S j).S) ->
          Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts (combine S).S

/-- A rule with all its problems in one context. -/
def Rule.within (r : LocalRule N Γ) : Rule N Γ where
  name := r.name
  goal := r.goal
  arity := r.arity
  link := fun _ => .same
  subproblem := r.subproblem
  combine := r.combine
  obligations := r.obligations
  introduced := r.introduced
  solvesAt := fun i i' S hi _ ho _ h => by
    obtain rfl : i' = fun _ => i := funext hi
    exact r.solvesAt i S ho h
  knows := fun m m' S hi hb ho _ hW _ => by
    obtain rfl : m' = fun _ => m := funext fun j => by
      have h₁ := hi j; have h₂ := hb j
      cases h : m' j; rw [h] at h₁ h₂; cases h₁; cases h₂; rfl
    exact r.knows m.interpretation S ho m.behavior hW
  refines := fun m m' S hi hb _ ho _ hs hW _ hS => by
    obtain rfl : m' = fun _ => m := funext fun j => by
      have h₁ := hi j; have h₂ := hb j
      cases h : m' j; rw [h] at h₁ h₂; cases h₁; cases h₂; rfl
    exact r.refines m.interpretation S ho hs m.behavior hW hS

/-! ## Narrow -/

/-- `G` with a smaller machine: the domains `removed` are now in the
environment. `W` is what is known about them. The requirements are the
specification `D` of `G`.

`D` is in the scope of `G`, so its statements are in the scope of the
requirements of the smaller problem: what the environment of `G` reads, the
environment of a smaller machine reads. -/
def Problem.narrow (G : Problem Γ) (D : Solution Γ.K) (removed : Finset Γ.diagram.Dom)
    (name : String) (W : List Γ.K)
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
- the claim of the `Narrowing` about the part that moved (`how.part`). For
  relative consistency: the machine of `G` can make `W` true;
- the claim of the `Narrowing` about the goal (`how.goal`). For relative
  consistency: the machine of `G` cannot make the domain knowledge of `G`
  false.

That `D` is consistent for `G` is not an obligation. It follows from the
solution of the subproblem (`Narrowing.sound`). The `Narrowing` can have a
condition on the two problems (`ok`), which Lean decides.

The statements of `W` that are not domain knowledge of `G` are `introduced`.
With them, the specification of the subproblem gives `D` (`refines`). -/
def Rule.narrow [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (how : Narrowing N) (G : Problem Γ) (D : Solution Γ.K) (removed : Finset Γ.diagram.Dom)
    (name : String) (W : List Γ.K)
    (scope : D.ScopeOK G := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
      Γ.diagram.classOf (G.machine \ removed) p ∈ envReads := by decide)
    (ok : how.ok G (G.narrow D removed name W scope W_scope) := by decide) :
    Rule N Γ := .within {
  name := "narrow"
  goal := G
  arity := 1
  subproblem := fun _ => G.narrow D removed name W scope W_scope
  combine := fun _ => D
  obligations := fun _ =>
    [.adequate G D, how.part G (G.narrow D removed name W scope W_scope), how.goal G D]
  solvesAt := fun i S side hsub =>
    ⟨scope, (Claim.satisfies_adequate i G D).mp (side (.adequate G D) (by simp)),
      how.sound G (G.narrow D removed name W scope W_scope) D (S 0) i rfl Finset.sdiff_subset ok
        (hsub 0).1 (hsub 0).2.1 (hsub 0).2.2
        (side (how.part G (G.narrow D removed name W scope W_scope)) (by simp))
        (side (how.goal G D) (by simp))⟩
  introduced := Keys.sdiff W G.W
  knows := fun _ _ _ _ h _ => h.mono fun k hk => by
    by_cases hG : k ∈ G.W
    · exact Keys.mem_union_left _ hG
    · exact Keys.mem_union_right _ (Keys.mem_sdiff.mpr ⟨hk, hG⟩)
  refines := fun i S _ hsub b h hS k hk =>
    (hsub 0).2.1 k hk b ((holds_union _ _ _ _).mpr
      ⟨h.mono fun k hk => by
        by_cases hG : k ∈ G.W
        · exact Keys.mem_union_left _ hG
        · exact Keys.mem_union_right _ (Keys.mem_sdiff.mpr ⟨hk, hG⟩), hS 0⟩) }

/-! ## Formalize -/

/-- The statements of the first parts of a list of pairs hold if each one
holds. -/
theorem holds_map {M K X ι : Type} [Models M X] (m : M) (t : Table K X)
    (l : List ι) (f : ι → K) :
    Holds m t (l.map f) ↔ ∀ p ∈ l, Models.satisfies m (t (f p)) := by
  simp [Holds]

/-- Two lists of statements hold together, if they are the first parts and
the second parts of a list of pairs, and the two statements of each pair
hold together. -/
theorem holds_readings {M K X : Type} [DecidableEq K] [Models M X] (m : M) (t : Table K X)
    (rs : List (K × K))
    (h : ∀ p ∈ rs, Models.satisfies m (t p.1) ↔ Models.satisfies m (t p.2))
    {first second : List K} (hf : Keys.Same first (rs.map Prod.fst))
    (hs : Keys.Same second (rs.map Prod.snd)) :
    Holds m t first ↔ Holds m t second := by
  rw [holds_same _ _ hf, holds_map, holds_same _ _ hs, holds_map]
  exact forall_congr' fun p => forall_congr' fun hp => h p hp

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
def Rule.readings (H : Problem Γ) (pairs : List (Γ.K × Γ.K)) : List (Claim B Γ) :=
  (pairs.filter fun p => p.1 ≠ p.2).map fun p => .reading H p.1 p.2

/-- If the readings of a list of pairs are true, the two statements of each
pair are true in the same behaviors. -/
theorem Rule.readings_same (H : Problem Γ) (pairs : List (Γ.K × Γ.K))
    (i : Interpretation Γ.signature (B Γ.signature))
    (side : ∀ o ∈ Rule.readings (B := B) H pairs, Models.satisfies i o) :
    ∀ p ∈ pairs, ∀ b : B Γ.signature,
      Models.satisfies (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) (Γ.stmts p.1) ↔
        Models.satisfies (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) (Γ.stmts p.2) := by
  intro p hp b
  by_cases h : p.1 = p.2
  · rw [h]
  · exact (Claim.satisfies_reading i H p.1 p.2).mp
      (side (.reading H p.1 p.2)
        (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using h⟩, rfl⟩)) b

/-- Formalize: replace statements of a problem by their readings.

    L.W, S ⊢ L.R      each statement of H.W and H.R has its reading in L
    ─────────────────────────────────────────────────────────────────
                          H.W, S ⊢ H.R

`H` has the statements as they were told. `L` has a reading of each one,
usually a formula. `W` and `R` are the pairs: a statement of `H` with its
reading in `L`. A statement that is its own reading stays. Each other
statement of `H` must be informal, and the scope of its reading must be in
its scope (`_can`). Lean decides this condition. No proof uses it: it limits
what a person is asked to accept as a reading.

The rule has one subproblem, `L`, with the same machine. The solution of the
goal is the solution of `L`, and the rule introduces no statement. The obligations are one `reading` for each pair
of two different statements: the two statements are true in the same
behaviors.
 -/
def Rule.formalize [N.Semantic] (H L : Problem Γ) (W R : List (Γ.K × Γ.K))
    (machine : H.machine = L.machine := by decide)
    (toldW : Keys.Same H.W (W.map Prod.fst) := by decide)
    (readW : Keys.Same L.W (W.map Prod.snd) := by decide)
    (toldR : Keys.Same H.R (R.map Prod.fst) := by decide)
    (readR : Keys.Same L.R (R.map Prod.snd) := by decide)
    (_can : ∀ p ∈ W ++ R, Rule.CanRead Γ p := by decide) :
    Rule N Γ := .within {
  name := "formalize"
  goal := H
  arity := 1
  subproblem := fun _ => L
  combine := fun S => S 0
  obligations := fun _ => Rule.readings H (W ++ R)
  solvesAt := by
    intro i S side hsub
    have hL : (S 0).SolvesAt N L i := hsub 0
    -- The two statements of each pair are true in the same behaviors.
    have same := Rule.readings_same H (W ++ R) i side
    have hW : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.W ↔
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.W := fun b =>
      holds_readings _ _ W (fun p hp => same p (List.mem_append_left _ hp) b) toldW readW
    have hR : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.R ↔
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.R := fun b =>
      holds_readings _ _ R (fun p hp => same p (List.mem_append_right _ hp) b) toldR readR
    -- The same machine gives the same class to each phenomenon.
    have hc : H.phenomenonClass = L.phenomenonClass := by
      unfold Problem.phenomenonClass
      rw [machine]
    refine ⟨?_, ?_, ConsistencyNotion.Semantic.same H L (S 0) i machine hW hL.2.2⟩
    · intro k hk p hp
      rw [hc]
      exact hL.1 k hk p hp
    · intro r hr b hWS
      rw [holds_union] at hWS
      have given : Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.R := fun r' hr' =>
        hL.2.1 r' hr' b ((holds_union _ _ _ _).mpr ⟨(hW b).mp hWS.1, hWS.2⟩)
      exact (hR b).mpr given r hr
  introduced := ∅
  knows := by
    intro i S side b h j
    have hH : Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.W :=
      h.mono Keys.subset_union_left
    exact (holds_readings _ _ W (fun p hp =>
      Rule.readings_same H (W ++ R) i side p (List.mem_append_left _ hp) b)
      toldW readW).mp hH
  refines := fun _ _ _ _ _ _ h => h 0 }
