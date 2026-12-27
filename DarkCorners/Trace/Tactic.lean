module

public import DarkCorners.Trace.Temporal

/-!
# `unfold_ltl`

`unfold_ltl [d₁, d₂, …] at h` changes statements about formulas into ordinary
statements about the states of a trace. It unfolds:

- a list of formulas that a structure satisfies, to a conjunction;
- the constructors of a statement (`Stmt.formal`, `Stmt.informal`,
  `Stmt.ofLtl`);
- `Models.satisfies` for the wrappers of a formula (a statement, a
  description, a `Formula`);
- the operators of `Ltl`;
- a statement with a ghost, to its body beside the history of the ghost
  (`Temporal.ghosted`), the history of a product to the two histories
  (`GStep.prod`), and the history at instant `0` and at `n + 1` (`ghist`).
  Give the `GStep` in the list too, to see its first value and its update;
- `Trace.drop`: `t.drop n i` becomes `t (n + i)`.

Give the definitions of the example in the list: the problem, its formulas
and its actions. The tactic is `simp only` with a fixed set of lemmas and the
lemmas in the list. The location (`at h`, `at *`) is optional.

After the tactic, an instant under `○ ○ □` has the form `t (2 + n)`.
-/

@[expose] public section

open Lean.Parser.Tactic in
/-- `unfold_ltl [d₁, d₂, …] at h`: see the module documentation. -/
syntax "unfold_ltl" (" [" simpLemma,* "]")? (location)? : tactic

macro_rules
  | `(tactic| unfold_ltl [$ds,*] $[$loc]?) =>
    `(tactic| simp only [
        List.Forall, List.cons_append, List.nil_append,
        Stmt.formal, Stmt.informal, Stmt.ofLtl,
        Ltl.formalism_satisfies, Models.satisfies, satisfies_formula,
        Trace.satisfies_or, Trace.satisfies_implies,
        Trace.satisfies_action, Trace.satisfies_not, Trace.satisfies_and,
        Trace.satisfies_next, Trace.satisfies_always, Trace.satisfies_eventually,
        Trace.satisfies_weakUntil,
        Temporal.ghosted_holds, Temporal.ofLtl_holds, ghist_zero, ghist_succ,
        ghist_prod, GStep.prod_init, GStep.prod_next,
        Ltl.sat_or, Ltl.sat_implies, Ltl.sat_action, Ltl.sat_not, Ltl.sat_and,
        Ltl.sat_next, Ltl.sat_always, Ltl.sat_eventually, Ltl.sat_weakUntil,
        hdrop_hdrop, hdrop_apply,
        Trace.drop_drop, Trace.drop_apply,
        Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
        $ds,*] $[$loc]?)
  | `(tactic| unfold_ltl $[$loc]?) =>
    `(tactic| unfold_ltl [] $[$loc]?)
