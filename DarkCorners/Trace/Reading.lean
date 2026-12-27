module

public import DarkCorners.Trace.Basic

/-!
# Readings of informal statements as formulas

`Ltl.interpretation readings` is an interpretation of the informal statements:
an informal statement with a name in `readings` means its formula. It shows
that a set of readings can be true together: see `Ltl.interpretation_read`.
-/

@[expose] public section

open DarkCorners

variable {Sig : Signature}

/-- The interpretation that gives each informal statement the meaning of its
reading. `readings` has the name of an informal statement with its formula.

An informal statement is true in each behavior if it has no reading, or if
its reading reads a phenomenon that is not in its scope. -/
def Ltl.interpretation (readings : List (String × Ltl Sig)) : Interpretation Sig (Trace Sig) :=
  fun inf =>
    match readings.lookup inf.name with
    | some φ =>
      if h : φ.scope ⊆ inf.scope then
        ⟨fun t => t.satisfies φ, fun t t' agree => φ.depends t t' (Trace.agree_mono h agree)⟩
      else ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩
    | none => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-- An informal statement with a reading in its scope is true in the
behaviors that satisfy the reading. -/
theorem Ltl.interpretation_read {readings : List (String × Ltl Sig)} {inf : Informal Sig}
    {φ : Ltl Sig} (found : readings.lookup inf.name = some φ) (scope : φ.scope ⊆ inf.scope)
    (t : Trace Sig) : (Ltl.interpretation readings inf).val t ↔ t.satisfies φ := by
  simp [Ltl.interpretation, found, scope]

/-- An informal statement with no reading is true in each behavior. -/
theorem Ltl.interpretation_none {readings : List (String × Ltl Sig)} {inf : Informal Sig}
    (none : readings.lookup inf.name = none) (t : Trace Sig) :
    (Ltl.interpretation readings inf).val t := by
  simp [Ltl.interpretation, none]
