import DarkCorners.ContractVerifier.Entries

/-!
# A program with two entry functions

A small machine of `DarkCorners.ContractVerifier.Entries`, to show the form
with more than one entry function after `init`. It is an assumption of the
example, with no source.

The platform calls `request` when a person asks for an action, and `service`
at other times, in an order that the program does not know. The program has
one driver function, `actuate`.

- `actuate` needs a request that the program has not served.
- At the return of `service`, no request is open.

The ghost has one field, `requested`.

    lake env lean --run Examples/Entries.lean header
    lake env lean --run Examples/Entries.lean checker
    lake env lean --run Examples/Entries.lean traces 7 200

`Examples/Entries/vf/verify.sh` runs VeriFast on `requests.c` (accepted) and on
three wrong programs (rejected), and the test of the printer.
-/

namespace Examples.Entries

open DarkCorners.Entries

def machine : Machine where
  module := "requests"
  fields := ["requested"]
  first := [false]
  init := { name := "init", enter := [], guard := .lit true }
  entries := [
    { name := "request", enter := [.lit true], guard := .lit true },
    { name := "service", enter := [.var 0], guard := .not (.var 0),
      source := "no request is open" }]
  drivers := [
    { name := "actuate", returns := false, guard := .var 0, update := [.lit false],
      source := "a request is open" }]

example : machine.wellFormed = true := by decide

/-- `init`, a request, and a service with the action. -/
example : machine.accepts [.leave, .enter 0, .leave, .enter 1, .call 0 false, .leave] = true := by
  decide

/-- Two requests and one action: the order of the entry functions is free. -/
example : machine.accepts
    [.leave, .enter 0, .leave, .enter 0, .leave, .enter 1, .call 0 false, .leave] = true := by
  decide

/-- A service that does not act on the request: the program is wrong. -/
example : machine.accepts [.leave, .enter 0, .leave, .enter 1, .leave] = false := by decide

/-- An action with no request: the program is wrong. -/
example : machine.accepts [.leave, .enter 1, .call 0 false, .leave] = false := by decide

/-- A call while an entry function is open: the platform is wrong, so the
program has no obligation. -/
example : machine.run machine.start [.leave, .enter 0, .enter 1] = .platform := by decide

end Examples.Entries

open Examples.Entries in
def main (args : List String) : IO UInt32 := do
  let print (r : Except String String) : IO UInt32 :=
    match r with
    | .ok text => do IO.print text; return 0
    | .error e => do IO.eprintln e; return 1
  match args with
  | ["header"] => print (machine.header "for the example with two entry functions
// (Examples/Entries.lean)")
  | ["checker"] => print machine.checker
  | ["traces", seed, count] => print (.ok (machine.traces seed.toNat! count.toNat!))
  | _ => do IO.eprintln "usage: header | checker | traces SEED COUNT"; return 1
