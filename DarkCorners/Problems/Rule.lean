import DarkCorners.Core
import DarkCorners.Problems.Basic

open DarkCorners

variable {ctx : Context} {A : Type} {K : Type} [DecidableEq K]
variable {B : Type} [Behavior ctx.signature B] [Models B A]
variable [Scope ctx.signature A]

/-- A rule changes a problem (the goal) into subproblems. It gives a function
that makes a solution of the goal from solutions of the subproblems.

A rule has obligations: claims about the solutions of the subproblems. `O` is
the type of the claims. A claim is true or false at an interpretation of the
informal statements. Each use of the rule must give evidence for each
obligation.

`solvesAt` is at one interpretation `i`: if the obligations are true at `i`
and each solution solves its subproblem at `i`, then the combined solution
solves the goal at `i`. -/
structure Rule (O : Type) [Models (Interpretation ctx.signature B) O] (stmts : Table K (Stmt ctx.signature A)) where
  /-- The name of the reasoning step, for example "cut". -/
  name : String
  goal : Problem ctx stmts
  arity : Nat
  subproblem : Fin arity -> Problem ctx stmts
  combine : (Fin arity -> Solution K) -> Solution K
  obligations : (Fin arity -> Solution K) -> List O
  solvesAt :
    ∀ (i : Interpretation ctx.signature B) (S : Fin arity -> Solution K),
      (∀ o ∈ obligations S, Models.satisfies i o) ->
      (∀ j, Solution.SolvesAt (S j) (subproblem j) i) ->
      Solution.SolvesAt (combine S) goal i

/-- The statement is one informal statement: a sentence with no formula. -/
def Stmt.is_informal_statement {Sig : Signature} (s : Stmt Sig A) : Bool :=
  match s.statement with
  | .atom (.informal _) => true
  | _ => false

/-- The claims that a development uses as obligations. A claim is about a
problem and a solution, or it is a reading of a statement of a problem. -/
inductive Claim (stmts : Table K (Stmt ctx.signature A)) where
  /-- In each behavior, `W` and `S` give `R`. -/
  | adequate (P : Problem ctx stmts) (S : Solution K)
  /-- The machine can satisfy `S`, and it cannot make `W` false. -/
  | realizable (P : Problem ctx stmts) (S : Solution K)
  /-- The machine cannot make `W` false. This is the second part of
  `realizable`. -/
  | envFeasible (P : Problem ctx stmts) (S : Solution K)
  /-- `read` is a reading of the informal statement `informal`: the two are
  true in the same behaviors. A reading is only of an informal statement, and
  it reads no phenomenon outside the scope of that statement. -/
  | reading (P : Problem ctx stmts) (informal read : K)
      (isInformal : (stmts informal).is_informal_statement)
      (scope : (Scope.scope (stmts read) : PhenSet ctx.signature) ⊆
        Scope.scope (stmts informal))

variable {stmts : Table K (Stmt ctx.signature A)}

/-- The problem of a claim. -/
def Claim.problem : Claim stmts -> Problem ctx stmts
  | adequate P _ | realizable P _ | envFeasible P _ | reading P _ _ _ _ => P

/-- The solution of a claim. A reading has no solution: the value is a
solution with no statement. -/
def Claim.solution : Claim stmts -> Solution K
  | adequate _ S | realizable _ S | envFeasible _ S => S
  | reading P _ _ _ _ => ⟨P.name, ∅⟩

/-- The two statements of a reading. -/
def Claim.statements : Claim stmts -> Option (K × K)
  | reading _ informal read _ _ => some (informal, read)
  | _ => none

/-- The kind of a claim, as a number. -/
def Claim.tag : Claim stmts -> Nat
  | adequate _ _ => 0 | realizable _ _ => 1 | envFeasible _ _ => 2 | reading _ _ _ _ _ => 3

/-- Lean can decide if two claims are the same. -/
instance : DecidableEq (Claim stmts) := fun c d =>
  decidable_of_iff (c.tag = d.tag ∧ c.problem = d.problem ∧ c.solution = d.solution ∧
      c.statements = d.statements)
    ⟨fun h => by
      cases c <;> cases d <;>
        simp_all [Claim.tag, Claim.problem, Claim.solution, Claim.statements],
     fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The meaning of a claim at the interpretation `i`. -/
def Claim.holdsAt (i : Interpretation ctx.signature B) : Claim stmts -> Prop
  | adequate P S => S.AdequateAt P i
  | realizable P S => S.RealizableAt P i
  | envFeasible P S =>
      ∀ b, Holds (⟨i, b⟩ : Structure ctx.signature B) stmts P.W -> S.EnvFeasibleAt P i b
  | reading _ informal read _ _ =>
      ∀ b : B, Models.satisfies (⟨i, b⟩ : Structure ctx.signature B) (stmts informal) ↔
        Models.satisfies (⟨i, b⟩ : Structure ctx.signature B) (stmts read)

instance : Models (Interpretation ctx.signature B) (Claim stmts) where
  satisfies := Claim.holdsAt

/-- The solution of the higher step of a cut: the requirements of the lower
problem. -/
def Problem.cutOn (G L : Problem ctx stmts) : Solution K := ⟨G.name, L.R⟩

/-- The cut as a rule: a progression of the requirements of `G`.

    above, Δ ⊢ G.R        L.W, S ⊢ Δ        (Δ = L.R)
    ───────────────────────────────────────
                  G.W, S ⊢ G.R

`G` is the goal: a person states it before the cut. The rule has one
subproblem, `L`. It has the same machine as `G`, a part of the domain
knowledge of `G`, and the statements `Δ` as its requirements. The solution of
the goal is the solution of `L`.

`Δ` is not a specification of `G`. Its statements can be about phenomena that
the machine does not see.

`above` is the part of the domain knowledge of `G` that the higher step uses.
The obligations are:

- `adequate`: `above` and `Δ` give the requirements of `G`;
- `envFeasible`: the machine cannot make the domain knowledge of `G` false.

`L` alone does not give the second: `G` can have more domain knowledge, about
the same hidden phenomena.

The rule has no obligation that the domain knowledge and `S` can be true
together. The witness of a `CompletedDevelopment` shows that. -/
def Rule.cut (G L : Problem ctx stmts) (above : Finset K := G.W)
    (machine : L.machine = G.machine := by decide)
    (known : above ⊆ G.W := by decide)
    (below : L.W ⊆ G.W := by decide) :
    Rule (B := B) (Claim stmts) stmts where
  name := "cut"
  goal := G
  arity := 1
  subproblem := fun _ => L
  combine := fun S => S 0
  obligations := fun S =>
    [.adequate (G.above above known) (G.cutOn L),
     .envFeasible G (S 0)]
  solvesAt := by
    intro i S side hsub
    have hL : (S 0).SolvesAt L i := hsub 0
    have hH : (G.cutOn L).AdequateAt (G.above above known) i :=
      side (.adequate (G.above above known) (G.cutOn L)) (by simp)
    have envFeasible : ∀ b, Holds (⟨i, b⟩ : Structure ctx.signature B) stmts G.W ->
        (S 0).EnvFeasibleAt G i b :=
      side (.envFeasible G (S 0)) (by simp)
    -- The same machine gives the same class to each phenomenon.
    have hc : L.phenomenonClass = G.phenomenonClass := by
      unfold Problem.phenomenonClass
      rw [machine]
    have hv : L.envVisible = G.envVisible := by
      unfold Problem.envVisible
      rw [hc]
    refine ⟨?_, ?_, fun b hW => ⟨?_, envFeasible b hW⟩⟩
    · intro k hk p hp
      rw [← hc]
      exact hL.1 k hk p hp
    · -- `L.W, S` give `Δ` by the lower level, and `above, Δ` give `G.R`.
      intro r hr b hWS
      rw [holds_union] at hWS
      apply hH r hr b
      change Holds ⟨i, b⟩ stmts (above ∪ L.R)
      rw [holds_union]
      exact ⟨hWS.1.mono known, fun k hk =>
        hL.2.1 k hk b ((holds_union _ _ _ _).mpr ⟨hWS.1.mono below, hWS.2⟩)⟩
    · -- The goal has the machine of `L`, so the lower level shows that the
      -- machine can satisfy `S`.
      obtain ⟨b', agree, hS⟩ := (hL.2.2 b (hW.mono below)).1
      exact ⟨b', hv ▸ agree, hS⟩

/-! ## Formalize -/

omit [DecidableEq K] [Behavior ctx.signature B] [Models B A] [Scope ctx.signature A] in
/-- The statements of the first parts of a list of pairs hold if each one
holds. -/
theorem holds_map_toFinset [DecidableEq K] {M X ι : Type} [Models M X] (m : M) (t : Table K X)
    (l : List ι) (f : ι → K) :
    Holds m t (l.map f).toFinset ↔ ∀ p ∈ l, Models.satisfies m (t (f p)) := by
  simp [Holds]

/-- A pair of two different statements can be a reading: the first is an
informal statement, and the scope of the second is in the scope of the
first. A pair of one statement with itself needs nothing. -/
def Rule.CanRead (stmts : Table K (Stmt ctx.signature A)) (p : K × K) : Prop :=
  p.1 ≠ p.2 → (stmts p.1).is_informal_statement ∧
    (Scope.scope (stmts p.2) : PhenSet ctx.signature) ⊆ Scope.scope (stmts p.1)

instance (p : K × K) : Decidable (Rule.CanRead stmts p) := by
  unfold Rule.CanRead; infer_instance

/-- The readings of a list of pairs of statements: one claim for each pair of
two different statements. -/
def Rule.readings (H : Problem ctx stmts) (pairs : List (K × K))
    (can : ∀ p ∈ pairs, Rule.CanRead stmts p) : List (Claim stmts) :=
  (pairs.filter fun p => p.1 ≠ p.2).pmap
    (fun p (h : p ∈ pairs ∧ p.1 ≠ p.2) =>
      .reading H p.1 p.2 (can p h.1 h.2).1 (can p h.1 h.2).2)
    (fun p hp => ⟨List.mem_of_mem_filter hp, by simpa using (List.mem_filter.mp hp).2⟩)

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
goal is the solution of `L`. The obligations are one `reading` for each pair
of two different statements: the two statements are true in the same
behaviors.
 -/
def Rule.formalize (H L : Problem ctx stmts) (W R : List (K × K))
    (machine : H.machine = L.machine := by decide)
    (toldW : H.W = (W.map Prod.fst).toFinset := by decide)
    (readW : L.W = (W.map Prod.snd).toFinset := by decide)
    (toldR : H.R = (R.map Prod.fst).toFinset := by decide)
    (readR : L.R = (R.map Prod.snd).toFinset := by decide)
    (can : ∀ p ∈ W ++ R, Rule.CanRead stmts p := by decide) :
    Rule (B := B) (Claim stmts) stmts where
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
    have same : ∀ p ∈ W ++ R, ∀ b : B,
        Models.satisfies (⟨i, b⟩ : Structure ctx.signature B) (stmts p.1) ↔
          Models.satisfies (⟨i, b⟩ : Structure ctx.signature B) (stmts p.2) := by
      intro p hp b
      by_cases h : p.1 = p.2
      · rw [h]
      · exact side (.reading H p.1 p.2 (can p hp h).1 (can p hp h).2)
          (List.mem_pmap.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using h⟩, rfl⟩) b
    have hW : ∀ b : B, Holds (⟨i, b⟩ : Structure ctx.signature B) stmts H.W ↔
        Holds (⟨i, b⟩ : Structure ctx.signature B) stmts L.W := by
      intro b
      rw [toldW, readW, holds_map_toFinset, holds_map_toFinset]
      exact forall₂_congr fun p hp => same p (List.mem_append_left _ hp) b
    have hR : ∀ b : B, Holds (⟨i, b⟩ : Structure ctx.signature B) stmts H.R ↔
        Holds (⟨i, b⟩ : Structure ctx.signature B) stmts L.R := by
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
      have given : Holds (⟨i, b⟩ : Structure ctx.signature B) stmts L.R := fun r' hr' =>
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
