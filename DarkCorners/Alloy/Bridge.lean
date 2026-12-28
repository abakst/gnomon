module

public import DarkCorners.Alloy

/-!
# What an instance of a query shows

`Alloy.Query.FoundAt q stmts m` says that the model `m` is an instance of the
query `q`. The theorems of this file say it again with the words of the
library, for each query of each module of `DarkCorners.Alloy`:

| Module, query | Theorem | What an instance shows |
| --- | --- | --- |
| `problem`, `possible` | `Module.problem_possible` | `W` and `S` are true together |
| `problem`, `nonvacuous` | `Module.problem_nonvacuous` | the problem is not vacuous |
| `problem`, `adequate` | `Module.problem_not_adequate` | the specification is not adequate |
| `statements`, `all_true` | `Module.statements_all_true` | the statements are true together |
| `difference` | `Module.difference_first`, `_second` | one list is true and the other is not |
| `blame`, `without_k` | `Module.blame_without` | the observation and the statements but `k` are true together |
| `derived`, `derived_k` | `Module.derived_not` | the other statements do not give `k` |
| `dependence`, `needs_w` | `Module.dependence_needs` | without `w`, `W` and `S` do not give `R` |
| `specDependence`, `needs_s` | `Module.specDependence_needs` | without `s`, `W` and `S` do not give `R` |

The place of a query in its module is a number: `Module.query`. For a query
about one statement of a list, the place is the place of the statement in
the list, after the queries that the module has first.

A theorem `FoundAt` is from a lasso that Lean checks
(`DarkCorners.Alloy.Witness`). So each theorem of this file gives a result
that does not depend on Alloy.
-/

@[expose] public section

open DarkCorners

namespace Alloy

section
variable {K M X : Type} [Models M X] (m : M) (stmts : Table K X)

theorem holds_append (ks₁ ks₂ : List K) :
    Holds m stmts (ks₁ ++ ks₂) ↔ Holds m stmts ks₁ ∧ Holds m stmts ks₂ := by
  simp [Holds, or_imp, forall_and]

/-- An instance of a query with one part on each side. -/
theorem Query.foundAt_one (name : String) (r : Bool) (a b : Part K) :
    (Query.mk name [a] [b] r).FoundAt stmts m ↔
      Holds m stmts a.keys ∧ ¬ Holds m stmts b.keys := by
  simp [Query.FoundAt, NoneHold]

/-- An instance of a query with two parts that are true and one part that is
not. -/
theorem Query.foundAt_two_one (name : String) (r : Bool) (a b c : Part K) :
    (Query.mk name [a, b] [c] r).FoundAt stmts m ↔
      Holds m stmts a.keys ∧ Holds m stmts b.keys ∧ ¬ Holds m stmts c.keys := by
  simp [Query.FoundAt, NoneHold, holds_append, and_assoc]

/-- An instance of a query with two parts that are true. -/
theorem Query.foundAt_two (name : String) (r : Bool) (a b : Part K) :
    (Query.mk name [a, b] [] r).FoundAt stmts m ↔
      Holds m stmts a.keys ∧ Holds m stmts b.keys := by
  simp [Query.FoundAt, NoneHold, holds_append]

variable [DecidableEq K] [KeyName K]

/-! ## Lists of statements -/

omit [DecidableEq K] [KeyName K] in
theorem Module.statements_all_true (title : String) (ks : List K) :
    ((Module.statements title ks).query 0).FoundAt stmts m ↔ Holds m stmts ks := by
  simp [Module.statements, Module.query, Query.FoundAt, NoneHold]

omit [DecidableEq K] [KeyName K] in
theorem Module.difference_first (title first second : String) (ks₁ ks₂ : List K) :
    ((Module.difference title first second ks₁ ks₂).query 0).FoundAt stmts m ↔
      Holds m stmts ks₁ ∧ ¬ Holds m stmts ks₂ := by
  simp [Module.difference, Module.query, Query.FoundAt, NoneHold]

omit [DecidableEq K] [KeyName K] in
theorem Module.difference_second (title first second : String) (ks₁ ks₂ : List K) :
    ((Module.difference title first second ks₁ ks₂).query 1).FoundAt stmts m ↔
      Holds m stmts ks₂ ∧ ¬ Holds m stmts ks₁ := by
  simp [Module.difference, Module.query, Query.FoundAt, NoneHold]

/-- The observation and the statements but `k` are true together. If the
observation and all the statements are not true together in each model, then
the observation refutes `k` and no other statement alone. -/
theorem Module.blame_without (title : String) (observation ks : List K) {j : Nat} {k : K}
    (h : ks[j]? = some k) :
    ((Module.blame title observation ks).query (j + 1)).FoundAt stmts m ↔
      Holds m stmts observation ∧ Holds m stmts (ks.filter (· ≠ k)) := by
  simp [Module.blame, Module.query, h, Query.FoundAt, NoneHold, holds_append]

/-- The other statements are true and `k` is not: they do not give `k`. -/
theorem Module.derived_not (title : String) (ks : List K) {j : Nat} {k : K}
    (h : ks[j]? = some k) :
    ((Module.derived title ks).query (j + 1)).FoundAt stmts m ↔
      Holds m stmts (ks.filter (· ≠ k)) ∧ ¬ Models.satisfies m (stmts k) := by
  simp [Module.derived, Module.query, h, Query.FoundAt, NoneHold, Holds]

end

/-! ## Problems -/

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] {Γ : Context F}
variable {B : Type} [Behavior Γ.signature B] [Models B (F Γ.signature)]
variable (P : Problem Γ) (Sol : Solution Γ.K) (m : Structure Γ.signature B)

/-- `W` and `S` are true together. -/
theorem Module.problem_possible :
    ((Module.problem P Sol).query 0).FoundAt Γ.stmts m ↔
      Holds m Γ.stmts P.W ∧ Holds m Γ.stmts Sol.S := by
  simp [Module.problem, Module.query, Query.FoundAt, NoneHold, holds_append]

/-- **The problem is not vacuous.** -/
theorem Module.problem_nonvacuous {P : Problem Γ} {Sol : Solution Γ.K}
    {m : Structure Γ.signature B}
    (found : ((Module.problem P Sol).query 1).FoundAt Γ.stmts m) : P.NonVacuous (B := B) := by
  refine ⟨m, ?_⟩
  simpa [Module.problem, Module.query, Query.FoundAt, NoneHold] using found

/-- `W` and `S` do not give `R`, in words of statements. -/
theorem not_adequateAt_of_holds {P : Problem Γ} {Sol : Solution Γ.K}
    {i : Interpretation Γ.signature B} {b : B}
    (w : Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts P.W)
    (s : Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts Sol.S)
    (r : ¬ Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts P.R) : ¬ Sol.AdequateAt P i :=
  fun adequate => r fun k hk => adequate k hk b ((holds_union _ _ _ _).mpr ⟨w, s⟩)

/-- **The specification is not adequate**, at the interpretation of the
instance. -/
theorem Module.problem_not_adequateAt {P : Problem Γ} {Sol : Solution Γ.K}
    {i : Interpretation Γ.signature B} {b : B}
    (found : ((Module.problem P Sol).query 2).FoundAt Γ.stmts (⟨i, b⟩ : Structure Γ.signature B)) :
    ¬ Sol.AdequateAt P i := by
  have h : Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts P.W ∧
      Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts Sol.S ∧
      ¬ Holds (⟨i, b⟩ : Structure Γ.signature B) Γ.stmts P.R := by
    simpa [Module.problem, Module.query, Query.FoundAt, NoneHold, holds_append, and_assoc] using found
  exact not_adequateAt_of_holds h.1 h.2.1 h.2.2

/-- **The specification is not adequate.** -/
theorem Module.problem_not_adequate {P : Problem Γ} {Sol : Solution Γ.K}
    {m : Structure Γ.signature B}
    (found : ((Module.problem P Sol).query 2).FoundAt Γ.stmts m) : ¬ Sol.Adequate (B := B) P :=
  fun adequate => Module.problem_not_adequateAt (i := m.interpretation) (b := m.behavior) found
    (adequate _)

variable [DecidableEq Γ.K] [KeyName Γ.K]

/-- **The design needs `w`.** Without the statement `w` of `W`, the other
statements of `W` and `S` do not give `R`. -/
theorem Module.dependence_needs {j : Nat} {w : Γ.K} (h : P.W[j]? = some w) :
    ((Module.dependence P Sol).query (j + 2)).FoundAt Γ.stmts m ↔
      Holds m Γ.stmts (P.W.filter (· ≠ w)) ∧ Holds m Γ.stmts Sol.S ∧ ¬ Holds m Γ.stmts P.R := by
  simp [Module.dependence, Module.query, h, Query.FoundAt, NoneHold, holds_append, and_assoc]

/-- **The requirements need `s`.** Without the statement `s` of `S`, `W` and
the other statements of `S` do not give `R`. -/
theorem Module.specDependence_needs {j : Nat} {s : Γ.K} (h : Sol.S[j]? = some s) :
    ((Module.specDependence P Sol).query (j + 2)).FoundAt Γ.stmts m ↔
      Holds m Γ.stmts P.W ∧ Holds m Γ.stmts (Sol.S.filter (· ≠ s)) ∧ ¬ Holds m Γ.stmts P.R := by
  simp [Module.specDependence, Module.query, h, Query.FoundAt, NoneHold, holds_append, and_assoc]

end

end Alloy
