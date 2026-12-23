import DarkCorners.Core
import DarkCorners.Problems.Development

/-!
# Soundness

A claim is true or false at an interpretation of the informal statements.

- `Development.solves`: if each obligation is true at `i`, the solution of the
  development solves its problem at `i`.
- `Development.refines`: if each obligation is true at `i`, the
  specifications of the open problems give the specification of the problem.
- `Development.holds_of_evidence`: at each interpretation at which the trusted
  items are true, each obligation is true.
-/

open DarkCorners

section
variable {ctx : ContextDiagram} {A B : Type} {K : Type} [DecidableEq K]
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
          holds (.realizable P s) (by simp [Claim.ofLeaf])⟩
      | apply r subs ih =>
        exact r.solvesAt i _ holds.1 fun j => ih j (s j) (scope j) (holds.2 j)

/-- If each obligation is true at `i`: in each behavior, the domain knowledge
of the problem and the introduced statements, with the specifications of the
open problems, give the specification of the problem. -/
theorem Development.refines

  {P : Problem ctx stmts}
  (D : Development B P)
  (s : D.Solutions)
  (scope : D.ScopeOK s)
  (i : Interpretation ctx.signature B)
  (holds : D.Holds s i)
  (b : B)
  (hW : _root_.Holds (⟨i, b⟩ : Structure ctx.signature B) stmts (P.W ∪ D.introduced))
  (hS : _root_.Holds (⟨i, b⟩ : Structure ctx.signature B) stmts (D.specification s)) :
  -- ---------------------------
  _root_.Holds (⟨i, b⟩ : Structure ctx.signature B) stmts (D.solution s).S

:= by induction D with
      | leaf P _ => exact hS
      | apply r subs ih =>
        simp only [Development.introduced] at hW
        simp only [Development.specification] at hS
        have hG : _root_.Holds (⟨i, b⟩ : Structure ctx.signature B) stmts
            (r.goal.W ∪ r.introduced) := hW.mono fun k hk => by
          rcases Finset.mem_union.mp hk with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
        have below := r.knows i _ holds.1 b hG
        exact r.refines i _ holds.1
          (fun j => (subs j).solves (s j) (scope j) i (holds.2 j)) b hG fun j =>
            ih j (s j) (scope j) (holds.2 j)
              ((holds_union _ _ _ _).mpr ⟨below j, hW.mono fun k hk =>
                Finset.mem_union_right _ (Finset.mem_union_right _
                  (mem_unionOver (List.mem_finRange j) hk))⟩)
              (hS.mono fun k hk => mem_unionOver (List.mem_finRange j) hk)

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

/-! ## What the evidence of a leaf trusts -/

theorem Development.trusted_leaf (P : Problem ctx stmts) (nonvacuous : P.NonVacuous (B := B))
    (S : Solution K) (adequate : J (.adequate P S))
    (realizable : J (.realizable P S)) :
    (Development.leaf P nonvacuous).trusted T S
        (Development.Evidence.leaf adequate realizable) =
      Justifies.trusted (B := Interpretation ctx.signature B) (T := T) adequate ∪
        Justifies.trusted (B := Interpretation ctx.signature B) (T := T) realizable := by
  simp [Development.trusted, Development.Evidence.leaf, Evidence.trusted]

end
