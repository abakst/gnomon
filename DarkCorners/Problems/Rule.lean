import DarkCorners.Core
import DarkCorners.Problems.Notion

open DarkCorners

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable (N : ConsistencyNotion F B) {Γ : Context F}

/-- The statement is one informal statement: a sentence with no formula. -/
def Stmt.is_informal_statement {A : Type} {Sig : Signature} (s : Stmt Sig A) : Bool :=
  match s.statement with
  | .atom (.informal _) => true
  | _ => false

variable (Γ) in
/-- The claims that a development uses as obligations, for the consistency
notion `N`. A claim is about a problem and a solution, or it is a reading of
a statement of a problem. -/
inductive Claim where
  /-- In each behavior, `W` and `S` give `R`. -/
  | adequate (P : Problem Γ) (S : Solution Γ.K)
  /-- The check of the notion `N` for `P` and `S`. -/
  | consistent (P : Problem Γ) (S : Solution Γ.K)
  /-- A side claim of the notion `N`. -/
  | side (s : N.Side Γ)
  /-- `read` is a reading of the informal statement `informal`: the two are
  true in the same behaviors. A reading is only of an informal statement, and
  it reads no phenomenon outside the scope of that statement. -/
  | reading (P : Problem Γ) (informal read : Γ.K)
      (isInformal : (Γ.stmts informal).is_informal_statement)
      (scope : (Scope.scope (Γ.stmts read) : PhenSet Γ.signature) ⊆
        Scope.scope (Γ.stmts informal))

variable {N}

/-- The problem of a claim. -/
def Claim.problem : Claim N Γ -> Problem Γ
  | adequate P _ | consistent P _ | reading P _ _ _ _ => P
  | side s => N.sideProblem s

/-- The solution of a claim. A reading has no solution: the value is a
solution with no statement. -/
def Claim.solution : Claim N Γ -> Solution Γ.K
  | adequate _ S | consistent _ S => S
  | side s => N.sideSolution s
  | reading P _ _ _ _ => ⟨P.name, ∅⟩

/-- The two statements of a reading. -/
def Claim.statements : Claim N Γ -> Option (Γ.K × Γ.K)
  | reading _ informal read _ _ => some (informal, read)
  | _ => none

/-- The side claim of a claim, if it is one. -/
def Claim.sideOf : Claim N Γ -> Option (N.Side Γ)
  | side s => some s
  | _ => none

/-- The kind of a claim, as a number. -/
def Claim.tag : Claim N Γ -> Nat
  | adequate _ _ => 0 | consistent _ _ => 1 | side _ => 2 | reading _ _ _ _ _ => 3

/-- The claim is a claim of adequacy. -/
def Claim.isAdequate (c : Claim N Γ) : Bool :=
  c.tag = 0

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (Claim N Γ) := fun c d =>
  decidable_of_iff (c.tag = d.tag ∧ c.problem = d.problem ∧ c.solution = d.solution ∧
      c.statements = d.statements ∧ c.sideOf = d.sideOf)
    ⟨fun h => by
      cases c <;> cases d <;>
        simp_all [Claim.tag, Claim.problem, Claim.solution, Claim.statements, Claim.sideOf],
     fun h => h ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The meaning of a claim at the interpretation `i`. -/
def Claim.holdsAt (i : Γ.Interp B) : Claim N Γ -> Prop
  | adequate P S => S.AdequateAt P i
  | consistent P S => N.check P S i
  | side s => N.sideHolds i s
  | reading _ informal read _ _ =>
      ∀ b : B Γ.signature, Models.satisfies (⟨i, b⟩ : Γ.Model B) (Γ.stmts informal) ↔
        Models.satisfies (⟨i, b⟩ : Γ.Model B) (Γ.stmts read)

instance : Models (Γ.Interp B) (Claim N Γ) where
  satisfies := Claim.holdsAt

end

variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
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
  (the side claim `ConsistencyNotion.assumeSide` of the notion). The scope check of a completed development does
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
  obligations : (∀ j, Solution (link j).context.K) → List (Claim N Γ)
  below : (∀ j, Solution (link j).context.K) → ∀ j, List (Claim N (link j).context) :=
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
  obligations : (Fin arity -> Solution Γ.K) -> List (Claim N Γ)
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
- the side claim of the notion about the part that moved (`N.partSide`).
  For relative consistency: the machine of `G` can make `W` true;
- the side claim of the notion about the goal (`N.goalSide`). For relative
  consistency: the machine of `G` cannot make the domain knowledge of `G`
  false.

That `D` is consistent for `G` is not an obligation. It follows from the
solution of the subproblem, by law 3 of the notion
(`ConsistencyNotion.below`). The notion can have a condition on the two
problems (`ok`), which Lean decides.

The statements of `W` that are not domain knowledge of `G` are `introduced`.
With them, the specification of the subproblem gives `D` (`refines`). -/
def Rule.narrow [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (G : Problem Γ) (D : Solution Γ.K) (removed : Finset Γ.diagram.Dom)
    (name : String) (W : List Γ.K)
    (scope : D.ScopeOK G := by decide)
    (W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
      Γ.diagram.classOf (G.machine \ removed) p ∈ envReads := by decide)
    (ok : N.narrowOK G (G.narrow D removed name W scope W_scope) := by decide) :
    Rule N Γ := .within {
  name := "narrow"
  goal := G
  arity := 1
  subproblem := fun _ => G.narrow D removed name W scope W_scope
  combine := fun _ => D
  obligations := fun _ =>
    [.adequate G D, .side (N.partSide G (G.narrow D removed name W scope W_scope)),
      .side (N.goalSide G D)]
  solvesAt := fun i S side hsub =>
    ⟨scope, side (.adequate G D) (by simp),
      N.below G (G.narrow D removed name W scope W_scope) D (S 0) i rfl Finset.sdiff_subset ok
        (hsub 0).1 (hsub 0).2.1 (hsub 0).2.2
        (side (.side (N.partSide G (G.narrow D removed name W scope W_scope))) (by simp))
        (side (.side (N.goalSide G D)) (by simp))⟩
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
def Rule.readings (H : Problem Γ) (pairs : List (Γ.K × Γ.K))
    (can : ∀ p ∈ pairs, Rule.CanRead Γ p) : List (Claim N Γ) :=
  (pairs.filter fun p => p.1 ≠ p.2).pmap
    (fun p (h : p ∈ pairs ∧ p.1 ≠ p.2) =>
      .reading H p.1 p.2 (can p h.1 h.2).1 (can p h.1 h.2).2)
    (fun p hp => ⟨List.mem_of_mem_filter hp, by simpa using (List.mem_filter.mp hp).2⟩)

/-- If the readings of a list of pairs are true, the two statements of each
pair are true in the same behaviors. -/
theorem Rule.readings_same (H : Problem Γ) (pairs : List (Γ.K × Γ.K))
    (can : ∀ p ∈ pairs, Rule.CanRead Γ p) (i : Interpretation Γ.signature (B Γ.signature))
    (side : ∀ o ∈ Rule.readings (N := N) H pairs can, Models.satisfies i o) :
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
    (toldW : Keys.Same H.W (W.map Prod.fst) := by decide)
    (readW : Keys.Same L.W (W.map Prod.snd) := by decide)
    (toldR : Keys.Same H.R (R.map Prod.fst) := by decide)
    (readR : Keys.Same L.R (R.map Prod.snd) := by decide)
    (can : ∀ p ∈ W ++ R, Rule.CanRead Γ p := by decide) :
    Rule N Γ := .within {
  name := "formalize"
  goal := H
  arity := 1
  subproblem := fun _ => L
  combine := fun S => S 0
  obligations := fun _ => Rule.readings H (W ++ R) can
  solvesAt := by
    intro i S side hsub
    have hL : (S 0).SolvesAt N L i := hsub 0
    -- The two statements of each pair are true in the same behaviors.
    have same := Rule.readings_same (N := N) H (W ++ R) can i side
    have hW : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.W ↔
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.W := by
      intro b
      rw [holds_same _ _ toldW, holds_same _ _ readW, holds_map, holds_map]
      exact forall₂_congr fun p hp => same p (List.mem_append_left _ hp) b
    have hR : ∀ b : B Γ.signature, Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts H.R ↔
        Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.R := by
      intro b
      rw [holds_same _ _ toldR, holds_same _ _ readR, holds_map, holds_map]
      exact forall₂_congr fun p hp => same p (List.mem_append_right _ hp) b
    -- The same machine gives the same class to each phenomenon.
    have hc : H.phenomenonClass = L.phenomenonClass := by
      unfold Problem.phenomenonClass
      rw [machine]
    refine ⟨?_, ?_, N.same H L (S 0) i machine hW hL.2.2⟩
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
    rw [holds_same _ _ toldW, holds_map] at hH
    show Holds (⟨i, b⟩ : Structure Γ.signature (B Γ.signature)) Γ.stmts L.W
    rw [holds_same _ _ readW, holds_map]
    exact fun p hp =>
      (Rule.readings_same (N := N) H (W ++ R) can i side p (List.mem_append_left _ hp) b).mp (hH p hp)
  refines := fun _ _ _ _ _ _ h => h 0 }

/-! ## Claims along a refinement -/

section Claims
variable {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁)

/-- An informal statement stays informal after substitution. -/
theorem Stmt.is_informal_subst {S S' : Signature} (f : S.Hom S') (s : Stmt S (F S)) :
    (s.subst f).is_informal_statement = s.is_informal_statement := by
  obtain ⟨_, φ⟩ := s
  cases φ with
  | atom a => cases a <;> rfl
  | _ => rfl

/-- A claim over `Γ₀`, as a claim over `Γ₁`: the same claim about the lifted
problem, the lifted solution and the lifted keys. -/
def Claim.lift : Claim N Γ₀ -> Claim N Γ₁
  | .adequate P S => .adequate (P.lift ρ) (S.lift ρ)
  | .consistent P S => .consistent (P.lift ρ) (S.lift ρ)
  | .side s => .side (N.sideLift ρ s)
  | .reading P informal read isInformal scope =>
    .reading (P.lift ρ) (ρ.key informal) (ρ.key read)
      (by rw [ρ.stmts, Stmt.is_informal_subst]; exact isInformal)
      (by rw [ρ.stmts, ρ.stmts, Stmt.subst_scope, Stmt.subst_scope]
          exact Finset.image_subset_image scope)

/-- The problem of the lifted claim is the lifted problem. -/
theorem Claim.lift_problem (c : Claim N Γ₀) :
    (c.lift ρ).problem = c.problem.lift ρ := by
  cases c with
  | side s => exact N.sideLift_problem ρ s
  | _ => rfl

/-- A claim that is true at the upper level gives a lifted claim that is true
at the lower level. This is law 2 of the notion, for each claim. -/
theorem Claim.satisfies_lift
    {i₀ : Interpretation Γ₀.signature (B Γ₀.signature)}
    {i₁ : Interpretation Γ₁.signature (B Γ₁.signature)}
    (along : Interpretation.Along ρ.hom i₀ i₁) {c : Claim N Γ₀}
    (h : Models.satisfies i₀ c) : Models.satisfies i₁ (c.lift ρ) := by
  cases c with
  | adequate P S => exact Solution.AdequateAt.lift ρ along h
  | consistent P S => exact N.lift ρ along h
  | side s => exact N.sideLift_holds ρ along h
  | reading P informal read _ _ =>
    exact fun b => (ρ.satisfies_lift along informal b).trans
      ((h _).trans (ρ.satisfies_lift along read b).symm)

end Claims
