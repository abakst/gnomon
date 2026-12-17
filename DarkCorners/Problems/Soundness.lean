import DarkCorners.Core
import DarkCorners.Problems.Development

/-!
# Soundness

A claim is true or false at an interpretation of the informal statements.

- `Development.solves`: if each obligation is true at `i`, the solution of the
  development solves its problem at `i`.
- `Development.holds_of_evidence`: at each interpretation at which the trusted
  items are true, each obligation is true.
-/

open DarkCorners

section
variable {ctx : Context} {A B : Type} {K : Type} [DecidableEq K]
variable [Scope ctx.signature A] [Behavior ctx.signature B] [Models B A]
variable {stmts : Table K (Stmt ctx.signature A)}

omit [Behavior ctx.signature B] [Models B A] in
/-- Lean can decide if a solution is in the scope of a problem. -/
def Solution.decideScope (P : Problem ctx stmts) (S : Solution K) : Decidable (S.ScopeOK P) :=
  inferInstance

/-- Lean can decide if each solution is in the scope of its open problem. -/
def Development.decideScope {P : Problem ctx stmts} :
    (D : Development B P) -> (s : D.Solutions) -> Decidable (D.ScopeOK s)
  | .leaf P _, s => Solution.decideScope P s
  | .apply _ subs, s =>
    @Nat.decidableForallFin _ _ fun j => (subs j).decideScope (s j)

instance {P : Problem ctx stmts} (D : Development B P) (s : D.Solutions) : Decidable (D.ScopeOK s) :=
  D.decideScope s

/-- If the solutions are in scope and each obligation is true at `i`, the
solution of a development solves its problem at `i`. -/
theorem Development.solves

  {P : Problem ctx stmts}
  (D : Development B P)
  (s : D.Solutions)
  (scope : D.ScopeOK s)
  (i : Interpretation ctx.signature B)
  (holds : D.Holds s i):
  -- ---------------------------
  (D.solution s).SolvesAt P i

:= by induction D with
      | leaf P _ =>
        exact ⟨scope, holds (.adequate P s) (by simp [Claim.ofLeaf]),
          holds (.consistent P s) (by simp [Claim.ofLeaf]),
          holds (.realizable P s) (by simp [Claim.ofLeaf])⟩
      | apply r subs ih =>
        exact r.solvesAt i _ holds.1 fun j => ih j (s j) (scope j) (holds.2 j)

variable (T : Type) [DecidableEq T] [Models (Interpretation ctx.signature B) T]
variable {J : Justification (Claim stmts)} [Justifies (B := Interpretation ctx.signature B) T J]

/-- At each interpretation at which the trusted items are true, each
obligation of a development is true. -/
theorem Development.holds_of_evidence

  {P : Problem ctx stmts}
  (D : Development B P)
  (s : D.Solutions)
  (e : D.Evidence J s)
  (i : Interpretation ctx.signature B)
  (trust : ∀ t ∈ D.trusted T s e, Models.satisfies i t):
  -- ---------------------------
  D.Holds s i

:= by induction D with
      | leaf P _ => exact _root_.Evidence.sound T e i trust
      | apply r subs ih =>
        exact ⟨_root_.Evidence.sound T e.1 i fun t ht => trust t (Finset.mem_union_left _ ht),
          fun j => ih j (s j) (e.2 j) fun t ht => trust t (Finset.mem_union_right _
            (mem_unionOver (List.mem_finRange j) ht))⟩

omit [DecidableEq K] [Behavior ctx.signature B] [Models B A] in
/-- The problem of a cut refines its higher problem: the same requirements,
the domain knowledge of the higher problem and more, and a boundary that is
the same or inside. -/
theorem Problem.cut_refines [DecidableEq K] (name : String) (H L : Problem ctx stmts)
    (inward : H.Subproblem L) : (Problem.cut name H L inward).Refines H :=
  ⟨rfl, Finset.subset_union_left, inward⟩

/-! ## What the evidence of a leaf and of a cut trusts -/

theorem Development.trusted_leaf (P : Problem ctx stmts) (nonvacuous : P.NonVacuous (B := B))
    (S : Solution K) (adequate : J (.adequate P S)) (consistent : J (.consistent P S))
    (realizable : J (.realizable P S)) :
    (Development.leaf P nonvacuous).trusted T S
        (Development.Evidence.leaf adequate consistent realizable) =
      Justifies.trusted (B := Interpretation ctx.signature B) (T := T) adequate ∪
        (Justifies.trusted (B := Interpretation ctx.signature B) (T := T) consistent ∪
          Justifies.trusted (B := Interpretation ctx.signature B) (T := T) realizable) := by
  simp [Development.trusted, Development.Evidence.leaf, Evidence.trusted]

theorem Development.trusted_cut (name : String) (H L : Problem ctx stmts) (inward : H.Subproblem L)
    (D : Development B L) (s : D.Solutions)
    (adequate : J (.adequate H (H.cutOn L)))
    (consistent : J (.consistent (Problem.cut name H L inward) (D.solution s)))
    (envFeasible : J (.envFeasible (Problem.cut name H L inward) (D.solution s)))
    (below : D.Evidence J s) :
    (Development.cut name H L inward D).trusted T (fun _ => s)
        (Development.Evidence.cut adequate consistent envFeasible below) =
      (Justifies.trusted (B := Interpretation ctx.signature B) (T := T) adequate ∪
        (Justifies.trusted (B := Interpretation ctx.signature B) (T := T) consistent ∪
          Justifies.trusted (B := Interpretation ctx.signature B) (T := T) envFeasible)) ∪
        D.trusted T s below := by
  simp [Development.cut, Development.trusted, Development.Evidence.cut, Evidence.trusted,
    unionOver, Rule.cut, List.finRange_succ]

end
