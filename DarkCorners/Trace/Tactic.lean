import DarkCorners.Trace.Basic

/-!
# `unfold_ltl`

`unfold_ltl [d₁, d₂, …] at h` changes statements about formulas into ordinary
statements about the states of a trace. It unfolds:

- a list of formulas that a structure satisfies, to a conjunction;
- `Models.satisfies` for the wrappers of a formula (a statement, a
  description, a `Formula`);
- the operators of `Ltl`;
- `Trace.drop`: `t.drop n i` becomes `t (n + i)`.

Give the definitions of the example in the list: the problem, its formulas
and its actions. The tactic is `simp only` with a fixed set of lemmas and the
lemmas in the list. The location (`at h`, `at *`) is optional.

After the tactic, an instant under `○ ○ □` has the form `t (2 + n)`.
-/

open Lean.Parser.Tactic in
/-- `unfold_ltl [d₁, d₂, …] at h`: see the module documentation. -/
syntax "unfold_ltl" (" [" simpLemma,* "]")? (location)? : tactic

macro_rules
  | `(tactic| unfold_ltl [$ds,*] $[$loc]?) =>
    `(tactic| simp only [
        List.Forall, List.cons_append, List.nil_append,
        Ltl.formalism_satisfies, Models.satisfies, satisfies_formula,
        Trace.satisfies_or, Trace.satisfies_implies,
        Trace.satisfies_action, Trace.satisfies_not, Trace.satisfies_and,
        Trace.satisfies_next, Trace.satisfies_always, Trace.satisfies_eventually,
        Trace.satisfies_weakUntil,
        Trace.drop_drop, Trace.drop_apply,
        Nat.add_zero, Nat.zero_add, Nat.reduceAdd,
        $ds,*] $[$loc]?)
  | `(tactic| unfold_ltl $[$loc]?) =>
    `(tactic| unfold_ltl [] $[$loc]?)
