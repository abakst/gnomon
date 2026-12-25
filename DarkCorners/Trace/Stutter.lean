import DarkCorners.Trace.Temporal
import DarkCorners.Problems.Context

/-!
# A check for statements that do not count moments

In a model where one moment is one move of one party, a moment can be idle:
no party moves. A statement must not depend on the number of idle moments.

`Stmt.stutterFree` is a check for a fragment in which this is the case:

- a formula has no `○` (next);
- each action reads one state: it does not read the next state;
- the update of a ghost reads one state.

The check is syntactic. It reads the stored term of a statement
(`DarkCorners.IR`): the operator `next`, and a read of the next state
(`IR.primed`). It does not calculate with names, so `decide` can run it.

`DarkCorners.Trace.StutterClosed` has the condition itself, "closed under
stuttering", with theorems. Use this check to find a statement that counts
moments fast. Use that file to prove that a statement does not.

**Limits.** No theorem says that a statement that passes the check has the
same truth value when idle moments are added or removed. Nothing proves that
a stored term and the statement have the same meaning. A part of a term that
the translation does not know is a literal, and the check does not look
inside a literal. The check does not say that an idle moment leaves a ghost
unchanged: prove this for each ghost. An informal statement passes.
-/

namespace DarkCorners

mutual

/-- The term has no operator `next` and no read of the next state. -/
def IR.stutterFree : IR → Bool
  | .var _ => true
  | .primed _ => false
  | .lit _ => true
  | .app op args => op != "next" && IR.stutterFreeAll args

/-- Each term of the list passes `IR.stutterFree`. -/
def IR.stutterFreeAll : List IR → Bool
  | [] => true
  | a :: as => a.stutterFree && IR.stutterFreeAll as

end

end DarkCorners

open DarkCorners

section
variable {Sig : Signature} {A : Type}

/-- The check for a formula of statements: each formal atom passes
`IR.stutterFree`. -/
def Formula.stutterFree (term : A → IR) : Formula (Statement Sig A) → Bool
  | .atom (.formal f) => (term f).stutterFree
  | .atom (.informal _) => true
  | .tt => true
  | .not p => p.stutterFree term
  | .implies p q => p.stutterFree term && q.stutterFree term
  | .and p q => p.stutterFree term && q.stutterFree term
  | .or p q => p.stutterFree term && q.stutterFree term

/-- The check for a statement with a ghost: see the module documentation. -/
def Stmt.stutterFree (s : Stmt Sig (Temporal Sig)) : Bool :=
  s.statement.stutterFree fun φ => φ.term Sig.phenomenonName

end
