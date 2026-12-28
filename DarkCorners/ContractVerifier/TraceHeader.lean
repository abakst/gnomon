module

public import DarkCorners.ContractVerifier.Presentation

/-!
# A header for VeriFast in the trace style (prototype)

`Presentation.header` gives each driver function a contract on the ghost of
the machine. Then the contract of a driver function has the fields of the
ghost, and the ghost is about the program that calls the driver.

`Presentation.traceHeader` prints the same machine in a second style:

- A driver function knows a list of events only. Its contract says that the
  call adds one event to the list: the function and its result.
- The header has the machine as functions of VeriFast on that list:
  `allowed` (the guard of a call), `after` (the ghost after a call and its
  return), `run` and `calls_ok` (the two on a list).
- The contract of an entry function has all of the specification. At its
  return, the list of the events of the pass must have a guard for each call
  (`calls_ok`), and the ghost after the list must let the pass end
  (`complete_…`).
- Each function has `terminates`. A postcondition says nothing about a pass
  that does not return. With `terminates`, each pass returns.

The printed functions are the expressions of the presentation. So the proofs
of the presentation are also the link from these functions to the machine:
`Presentation.listPassOk_eq`.

## Limits

- The list has the last event first, as VeriFast makes it with `cons`.
- The printer does not look for a field with the name of a function of the
  header (`run`, `after`, …).
- No certificate uses this header. The platform statement about the header
  (`Presentation.contractsText`) is for `Presentation.header`.
-/

@[expose] public section

namespace DarkCorners.ContractVerifier

namespace Presentation

variable {D E R G : Type} {m : Machine D E R G}

/-! ## The printed functions, in Lean -/

/-- The events of the calls of one pass, in the order of time. `calls` has
the last call first, as the list of VeriFast. -/
def passEvents (calls : List (D × R)) : List (Event D E R) :=
  calls.reverse.flatMap fun c => [.call c.1, .ret c.1 c.2]

/-- The printed function `run`: the values of the fields after the calls. -/
def listRun (p : Presentation m) (vals : List Value) : List (D × R) → List Value
  | [] => vals
  | c :: t => (p.driver c.1).after.map (·.eval (p.listRun vals t) (p.result c.2))

/-- The printed function `calls_ok`: each call has its guard. -/
def listCallsOk (p : Presentation m) (vals : List Value) : List (D × R) → Bool
  | [] => true
  | c :: t => p.listCallsOk vals t &&
      ((p.driver c.1).pre.eval (p.listRun vals t) (.bool false)).toBool

/-- The postcondition of an entry function: each call has its guard, and
the pass can end. -/
def listPassOk (p : Presentation m) (e : Option E) (vals : List Value)
    (calls : List (D × R)) : Bool :=
  p.listCallsOk vals calls && ((p.done e).eval (p.listRun vals calls) (.bool false)).toBool

theorem passEvents_cons (c : D × R) (t : List (D × R)) :
    (passEvents (c :: t) : List (Event D E R)) = passEvents t ++ [.call c.1, .ret c.1 c.2] := by
  simp [passEvents]

/-- The printed `run` gives the fields of the ghost of the machine. -/
theorem listRun_eq (p : Presentation m) (g : G) (calls : List (D × R)) :
    p.listRun (p.values g) calls = p.values (m.steps g (passEvents calls)) := by
  induction calls with
  | nil => rfl
  | cons c t ih =>
    rw [listRun, ih, p.after_agrees, passEvents_cons, Machine.steps_append]
    rfl

/-- The printed `calls_ok` is the guards of the machine. -/
theorem listCallsOk_eq (p : Presentation m) (g : G) (calls : List (D × R)) :
    p.listCallsOk (p.values g) calls = m.accepts g (passEvents calls) := by
  induction calls with
  | nil => rfl
  | cons c t ih =>
    rw [listCallsOk, ih, listRun_eq, p.pre_agrees, passEvents_cons, Machine.accepts_append]
    simp [Machine.accepts, Machine.allows, Value.toBool]

/-- **The postcondition of an entry function is the machine**: the machine
accepts the calls of the pass and then the return of the entry function. -/
theorem listPassOk_eq (p : Presentation m) (e : Option E) (g : G) (calls : List (D × R)) :
    p.listPassOk e (p.values g) calls = m.accepts g (passEvents calls ++ [.leave e]) := by
  rw [listPassOk, listCallsOk_eq, listRun_eq, p.done_agrees, Machine.accepts_append]
  simp [Machine.accepts, Machine.allows, Value.toBool]

/-! ## The header -/

/-- The fields as applications of their functions to the ghost `g`. -/
def fieldsOf (p : Presentation m) (g : String) : List String := p.names.map (s!"{·}({g})")

/-- The header for VeriFast in the trace style. `about` is a text for its
first comment. -/
def traceHeader (p : Presentation m) (about : String) : Except String String := do
  unless p.wellFormed do throw "the presentation has not the form that the printer needs"
  let guard := s!"GEN_{p.module.toUpper}_H"
  let params := commas (p.fields.map fun (n, t) => s!"{Ty.c t} {n}")
  let binders := commas p.lastNames
  let here := p.fieldsOf "g"
  let event (d : D) : String :=
    let t := p.driver d
    match t.returns with
    | some ty => s!"{t.name}({Ty.c ty})"
    | none => t.name
  let pattern (d : D) : String :=
    let t := p.driver d
    if t.returns.isSome then s!"{t.name}(result)" else t.name
  let state (es : List Exp) (names : List String) : String :=
    s!"state({commas (es.map (·.print names))})"
  let mut out := s!"// gen_{p.module}.h: the contracts of the entry functions and of the driver
// functions in the trace style, {about}.
// Generated. Do not edit.
#ifndef {guard}
#define {guard}

#include <stdbool.h>

/*@
// An event of a pass: the call of a driver function, with its result.
inductive event = {" | ".intercalate (p.drivers.map event)};

// The events of the pass that is open. The last event is the first of the list.
predicate trace(list<event> es);

// The ghost of the machine, and a function for each field.
inductive state = state({params});
"
  for (n, t) in p.fields do
    out := out ++ s!"fixpoint {Ty.c t} {n}(state g) \{ switch (g) \{ case state({binders}): return {n}0; } }\n"
  out := out ++ "
// The guard of a call, in the ghost before the call.
fixpoint bool allowed(state g, event e) {
  switch (e) {
"
  for d in p.drivers do
    out := out ++ s!"    case {pattern d}: return {(p.driver d).pre.print here};\n"
  out := out ++ "  }
}

// The ghost after a call and its return.
fixpoint state after(state g, event e) {
  switch (e) {
"
  for d in p.drivers do
    out := out ++ s!"    case {pattern d}: return {state (p.driver d).after here};\n"
  out := out ++ s!"  }
}

// The ghost after the events of a list, from the ghost g.
fixpoint state run(state g, list<event> es) \{
  switch (es) \{ case nil: return g; case cons(e, t): return after(run(g, t), e); }
}

// Each call of the list has its guard.
fixpoint bool calls_ok(state g, list<event> es) \{
  switch (es) \{ case nil: return true; case cons(e, t): return calls_ok(g, t) && allowed(run(g, t), e); }
}

// The ghost at the call of {p.init}.
fixpoint state first() \{ return state({commas ((p.values m.first).map Value.print)}); }

// What the return of {p.init} needs.
fixpoint bool complete_{p.init}(state g) \{ return {(p.done none).print here}; }
"
  for e in p.entries do
    out := out ++ s!"
// The ghost at the call of {p.entry e}, from the ghost at the return before.
fixpoint state enter_{p.entry e}(state g) \{ return {state (p.enter e) here}; }

// What the return of {p.entry e} needs.
fixpoint bool complete_{p.entry e}(state g) \{ return {(p.done (some e)).print here}; }
"
  out := out ++ "
// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
predicate inv(state g;);
@*/
"
  for d in p.drivers do
    let t := p.driver d
    let ret := match t.returns with
      | some ty => Ty.c ty
      | none => "void"
    out := out ++ s!"
// A driver function. The call adds one event to the list.
{ret} {t.name}(void);
    //@ requires trace(?es);
    //@ ensures trace(cons({pattern d}, es));
    //@ terminates;
"
  let post (name start : String) : String :=
    s!"trace(?es) &*& calls_ok({start}, es) == true &*& complete_{name}(run({start}, es)) == true &*& inv(run({start}, es))"
  out := out ++ s!"
// The platform calls {p.init} one time, with no event and the global
// variables of the program. At the return: each call of the pass has its
// guard, and the pass is complete.
void {p.init}(void);
    //@ requires trace(nil) &*& module({p.module}, true);
    //@ ensures {post p.init "first()"};
    //@ terminates;
"
  for e in p.entries do
    out := out ++ s!"
// An entry function. The platform calls it after the return of the entry
// function before, with no event. At the return: each call of the pass has
// its guard, and the pass is complete.
void {p.entry e}(void);
    //@ requires inv(?g0) &*& trace(nil);
    //@ ensures {post (p.entry e) s!"enter_{p.entry e}(g0)"};
    //@ terminates;
"
  return out ++ "\n#endif\n"

end Presentation

end DarkCorners.ContractVerifier
