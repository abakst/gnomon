import DarkCorners.ContractVerifier.Presentation

/-!
# A program with two entry functions

A small machine of `DarkCorners.ContractVerifier.Machine`, to show the form
with more than one entry function after `init`, and a ghost with a number.
It is an assumption of the example, with no source. It has no development.

The platform calls `request` when a person asks for an action, and `service`
at other times, in an order that the program does not know. The program has
one driver function, `actuate`. It keeps at most three open requests.

- `actuate` needs an open request.
- A call of `service` with an open request does one action.

    lake env lean --run Examples/Entries.lean header
    lake env lean --run Examples/Entries.lean checker
    lake env lean --run Examples/Entries.lean traces 7 200

`Examples/Entries/vf/verify.sh` runs VeriFast on `requests.c` (accepted) and
on three wrong programs (rejected), and the test of the printer.
-/

namespace Examples.Entries

open DarkCorners.ContractVerifier

inductive Driver where
  | actuate
  deriving DecidableEq, Repr

inductive Entry where
  | request
  | service
  deriving DecidableEq, Repr

/-- The ghost. `count` is the number of the open requests. `due` is true in
a call of `service` that must do an action and has not done it. -/
structure Ghost where
  count : Int := 0
  due : Bool := false
  deriving DecidableEq, Repr

def machine : Machine Driver Entry Unit Ghost where
  first := {}
  enter
    | .request, g => { g with count := if g.count < 3 then g.count + 1 else g.count }
    | .service, g => { g with due := decide (0 < g.count) }
  ret | .actuate, _, g => { count := g.count - 1, due := false }
  pre | .actuate, g => decide (0 < g.count)
  done
    | some .service, g => !g.due
    | _, _ => true

def presentation : Presentation machine where
  module := "requests"
  fields := [("count", .int), ("due", .bool)]
  values g := [g.count, g.due]
  result _ := .bool false
  entries := [.request, .service]
  drivers := [.actuate]
  entry
    | .request => "request"
    | .service => "service"
  driver
    | .actuate => {
        name := "actuate"
        pre := .lt (.lit (.int 0)) (.var 0)
        after := [.sub (.var 0) (.lit (.int 1)), .ff]
        source := "a request is open" }
  done
    | some .service => .not (.var 1)
    | _ => .tt
  doneSource
    | some .service => "the call did an action, if a request was open"
    | _ => ""
  enter
    | .request => [.ite (.lt (.var 0) (.lit (.int 3))) (.add (.var 0) (.lit (.int 1))) (.var 0),
                   .var 1]
    | .service => [.var 0, .lt (.lit (.int 0)) (.var 0)]
  results := [()]
  pre_agrees := by rintro ⟨⟩ g; rfl
  after_agrees := by rintro ⟨⟩ r g; rfl
  done_agrees := by rintro (_ | _ | _) g <;> rfl
  enter_agrees := by
    rintro (_ | _) g
    · simp only [Exp.eval, machine, List.map, List.getD_cons_zero, Value.toBool, Value.toInt,
        id, List.getD_cons_succ]
      split <;> simp_all
    · rfl

example : presentation.wellFormed = true := by decide

/-- `init`, a request, and a service with the action. -/
example : machine.accepts machine.first
    [.leave none, .enter .request, .leave (some .request),
     .enter .service, .call .actuate, .ret .actuate (), .leave (some .service)] = true := by
  decide

/-- Two requests and one action in each of two services: the order of the
entry functions is free. -/
example : machine.accepts machine.first
    [.leave none, .enter .request, .leave (some .request), .enter .request,
     .leave (some .request), .enter .service, .call .actuate, .ret .actuate (),
     .leave (some .service), .enter .service, .call .actuate, .ret .actuate (),
     .leave (some .service)] = true := by
  decide

/-- A service that does not act on the request: the program is wrong. -/
example : machine.accepts machine.first
    [.leave none, .enter .request, .leave (some .request),
     .enter .service, .leave (some .service)] = false := by
  decide

/-- An action with no request: the program is wrong. -/
example : machine.accepts machine.first
    [.leave none, .enter .service, .call .actuate] = false := by
  decide

end Examples.Entries

open Examples.Entries in
def main (args : List String) : IO UInt32 := do
  let print (r : Except String String) : IO UInt32 :=
    match r with
    | .ok text => do IO.print text; return 0
    | .error e => do IO.eprintln e; return 1
  match args with
  | ["header"] => print (presentation.header "for the example with two entry functions
// (Examples/Entries.lean)")
  | ["checker"] => print presentation.checker
  | ["traces", seed, count] => print (.ok (presentation.traces seed.toNat! count.toNat!))
  | _ => do IO.eprintln "usage: header | checker | traces SEED COUNT"; return 1
