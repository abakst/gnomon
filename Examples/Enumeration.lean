import DarkCorners.Trace
import DarkCorners.Alloy
import DarkCorners.Alloy.Witness

/-!
# A test of the Alloy export: an enumeration whose constructors have arguments

The type `Action` has a finite number of values, and one constructor has an
argument: `stop`, `call read`, `call cut`. The export has one atom for each
value. A statement can have a value as a constant, and a `match` on a value.

No development uses these statements.
-/

open DarkCorners

namespace Enumeration

/-- A function that the software calls. -/
inductive Fn where
  | read
  | cut
  deriving DecidableEq, Repr, Fintype

/-- An action of the software: it stops, or it calls a function. -/
inductive Action where
  | stop
  | call (f : Fn)
  deriving DecidableEq, Repr

inductive Phen where
  | act
  | ok
  deriving DecidableEq, Repr, Fintype

open Phen

abbrev Sig : Signature where
  Phenomenon := Phen
  phenomenonName
    | .act => "act"
    | .ok => "ok"
  denotation
    | .act => Action
    | .ok => Bool
  designation
    | .act => ⟨"the action of the software at this moment"⟩
    | .ok => ⟨"the last read was good"⟩
  denotation_nonempty
    | .act => ⟨.stop⟩
    | .ok => ⟨false⟩

instance : Alloy.HasTy Action := ⟨alloy_enum% Action⟩

/-- The values of the type, as the export has them. -/
example : Alloy.HasTy.ty Action = .enum "Action" ["stop", "call read", "call cut"] := rfl

instance : Alloy.Typed Sig := ⟨fun p => by cases p <;> infer_instance⟩

/-- The software has read: a `match` on a value, with a pattern that has a
variable. -/
def hasRead : GStep Sig Bool :=
  gstep% (init := false) fun b s _ =>
    match s act with
    | .stop => false
    | .call f => b || decide (f = .read)

/-- The software cuts only after a read: a constant with an argument. -/
def cutAfterRead : Temporal Sig :=
  .ghosted hasRead (□ atom% fun b s => s act = .call .cut → b = true)

inductive Key where
  | cut_after_read
  deriving DecidableEq, Repr, Fintype

instance : KeyName Key := ⟨fun _ => "cut_after_read"⟩

def table : Table Key (Stmt Sig (Temporal Sig))
  | .cut_after_read => ⟨"a cut is after a read", .atom (.formal cutAfterRead)⟩

/-- The lines of the module about the type, the ghost and the statement. -/
def alloyLines : List String :=
  match Alloy.statements table "enumeration" {.cut_after_read} with
  | .ok text => (text.splitOn "\n").filter fun l =>
      (l.splitOn "Action").length > 1 && !l.startsWith "//"
  | .error e => [e]

/--
info: abstract sig Action {}
one sig Action_stop, Action_call_read, Action_call_cut extends Action {}
  var act : one Action,
  always (Ghost_cut_after_read.value' = ((World.act = Action_stop) implies False else ((World.act = Action_call_read) implies (((Ghost_cut_after_read.value = True) or (no none)) implies True else False) else (((Ghost_cut_after_read.value = True) or (some none)) implies True else False))))
  (always ((World.act = Action_call_cut) implies (Ghost_cut_after_read.value = True)))
-/
#guard_msgs in #eval IO.println ("\n".intercalate alloyLines)

/-! ## A value of an instance, as a term of Lean -/

-- An atom of a value with an argument is the constructor with its argument.
#guard (Alloy.valueTerm (Alloy.HasTy.ty Action) [["Action_call_cut"]]).toOption == some "(.call .cut)"

#guard (Alloy.valueTerm (Alloy.HasTy.ty Action) [["Action_stop"]]).toOption == some ".stop"

/-- The terms are values of the type. -/
example : ((.call .cut) : Action) = Action.call Fn.cut := rfl

end Enumeration
