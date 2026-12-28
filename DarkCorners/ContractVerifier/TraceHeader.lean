module

public import DarkCorners.ContractVerifier.Presentation

/-!
# A header for VeriFast in the trace style

`Presentation.header` gives each driver function a contract on the ghost of
the machine. Then the contract of a driver function has the fields of the
ghost, and the ghost is about the program that calls the driver.

`Presentation.traceHeader` prints the same machine in a second style:

- **A driver function knows a list of events only.** Its contract says that
  the call adds one event to the list: the function and its result. The list
  has the events of the pass that is open.
- **Each field of the ghost is a property of the pass**: a function of
  VeriFast on the list, with the name of the field. It says what the field is
  after the events of the list, from its value at the start of the pass.
- `allowed` is the guard of a call, and `calls_ok` says that each call of the
  list has its guard, for the fields after the events before it.
- **The contract of an entry function has all of the specification.** At its
  return, each call of the pass has its guard (`calls_ok`), and the fields
  after the pass let the pass end (`Machine.done`).
- Each function has `terminates`. A postcondition says nothing about a pass
  that does not return. With `terminates`, each pass returns. For a driver
  function, `terminates` is an assumption: each call returns.
- The invariant `inv` of the variables of the program has only the fields
  that the start of a pass reads from the pass before.

The printed functions have the expressions of the presentation. So the
proofs of the presentation are also the link from these functions to the
machine: `Presentation.listPassOk_eq`.

## Limits

- The list has the last event first, as VeriFast makes it with `cons`.
- The update of a field can read the field and the result only. The printer
  refuses a presentation in which the update of a field reads another field.
- The printer does not look for a field with the name of a function of the
  header (`allowed`, `calls_ok`, `trace`, `inv`).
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

/-- The header for VeriFast in the trace style. `about` is a text for its
first comment. -/
def traceHeader (p : Presentation m) (about : String) : Except String String := do
  unless p.wellFormed do throw "the presentation has not the form that the printer needs"
  let n := p.fields.length
  for d in p.drivers do
    for (a, i) in (p.driver d).after.zipIdx do
      unless a.vars.all (· == i) do
        throw s!"the update of the field {p.names.getD i "?"} at {(p.driver d).name} reads another field"
  let guard := s!"GEN_{p.module.toUpper}_H"
  let name (i : Nat) : String := p.names.getD i "?"
  let ty (i : Nat) : String := Ty.c (p.types.getD i .bool)
  let sorted (xs : List Nat) : List Nat := (List.range n).filter xs.contains
  -- the fields that a guard of a call reads, and the fields that the start
  -- of a pass reads from the pass before
  let inGuard := sorted (p.drivers.flatMap fun d => (p.driver d).pre.vars)
  let kept := sorted (p.entries.flatMap fun e => (p.enter e).flatMap Exp.vars)
  let event (d : D) : String :=
    let t := p.driver d
    match t.returns with
    | some ty => s!"{t.name}({Ty.c ty})"
    | none => t.name
  let pattern (d : D) : String :=
    let t := p.driver d
    if t.returns.isSome then s!"{t.name}(result)" else t.name
  let mut out := s!"// gen_{p.module}.h: the contracts of the entry functions and of the driver
// functions, {about}.
// Generated. Do not edit.
#ifndef {guard}
#define {guard}

#include <stdbool.h>

/*@
// An event of a pass: the call of a driver function, with its result.
inductive event = {" | ".intercalate (p.drivers.map event)};

// The events of the pass that is open. The last event is the first of the list.
predicate trace(list<event> es);

// The properties of a pass. Each one is a function of the events of the pass
// and of its value at the start of the pass.
"
  for i in List.range n do
    let doc := p.fieldSource (name i)
    out := out ++ s!"
fixpoint {ty i} {name i}_after(event e, {ty i} {name i}) \{
  switch (e) \{
"
    for d in p.drivers do
      out := out ++ s!"    case {pattern d}: return {((p.driver d).after.getD i .ff).print p.names};\n"
    out := out ++ s!"  }
}
{if doc.isEmpty then "" else s!"// {doc}\n"}fixpoint {ty i} {name i}({ty i} start, list<event> es) \{
  switch (es) \{ case nil: return start; case cons(e, t): return {name i}_after(e, {name i}(start, t)); }
}
"
  let guardParams := inGuard.map fun i => s!"{ty i} {name i}"
  let startParams := inGuard.map fun i => s!"{ty i} {name i}0"
  let starts := inGuard.map fun i => s!"{name i}0"
  let before := inGuard.map fun i => s!"{name i}({name i}0, t)"
  out := out ++ s!"
// The guard of a call, for the properties of the events before it.
fixpoint bool allowed({commas ("event e" :: guardParams)}) \{
  switch (e) \{
"
  for d in p.drivers do
    out := out ++ s!"    case {pattern d}: return {(p.driver d).pre.print p.names};\n"
  out := out ++ s!"  }
}

// Each call of the pass has its guard.
fixpoint bool calls_ok({commas (startParams ++ ["list<event> es"])}) \{
  switch (es) \{ case nil: return true; case cons(e, t): return calls_ok({commas (starts ++ ["t"])}) && allowed({commas ("e" :: before)}); }
}

// The invariant of the variables of the program, for the properties that the
// next pass reads. The C file has its definition.
predicate inv({commas (kept.map fun i => s!"{ty i} {name i}")}{if kept.isEmpty then "" else ";"});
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
  -- the postcondition of an entry function, for the values at the start
  let post (e : Option E) (start : List String) : String :=
    let field := (List.range n).map fun i => s!"{name i}({start.getD i "?"}, es)"
    let done := if p.done e == .tt then "" else s!" &*& {(p.done e).print field}"
    s!"trace(?es) &*& calls_ok({commas (inGuard.map (start.getD · "?") ++ ["es"])}) == true{done} &*& inv({commas (kept.map (field.getD · "?"))})"
  let from_ (e : Option E) :=
    if (p.doneSource e).isEmpty then "" else s!", and {p.doneSource e}"
  out := out ++ s!"
// The platform calls {p.init} one time, with no event and the global
// variables of the program. At the return: each call of the pass has its
// guard{from_ none}.
void {p.init}(void);
    //@ requires trace(nil) &*& module({p.module}, true);
    //@ ensures {post none ((p.values m.first).map Value.print)};
    //@ terminates;
"
  for e in p.entries do
    out := out ++ s!"
// An entry function. The platform calls it after the return of the entry
// function before, with no event. At the return: each call of the pass has
// its guard{from_ (some e)}.
void {p.entry e}(void);
    //@ requires inv({commas (kept.map fun i => s!"?{name i}0")}) &*& trace(nil);
    //@ ensures {post (some e) ((p.enter e).map (·.print p.lastNames))};
    //@ terminates;
"
  return out ++ "\n#endif\n"

/-- **The header as the reading of an implementation.** The text is the
text that `traceHeader` prints for the presentation: Lean calculates it, so
it cannot be different from the presentation. `source` is the name of the
presentation, for a reader. `fileCheck` says what checks that the file has
this text.

Limit: no proof here says that the file has this text. In a file with
`module`, the kernel of Lean cannot calculate the text: the functions of
`String` are not open to it. A file with no `module` can have the proof
(`decide +kernel`), and a program that makes a report can compare the two. -/
def reading (p : Presentation m) (about file source fileCheck : String) : ToolReading where
  file := file
  text := match p.traceHeader about with
    | .ok text => text
    | .error e => s!"The printer gives no header: {e}"
  origin := s!"Printed from {source} by DarkCorners.ContractVerifier.Presentation.traceHeader. Lean calculated this text for the report."
  proved := [
    "Each printed expression has the value of the function of the machine, for each ghost and each result (the proofs of the presentation).",
    "The postcondition of an entry function, calculated on the calls of a pass, is true exactly when the machine accepts these calls and then the return of the entry function (Presentation.listPassOk_eq)."]
  fileCheck := fileCheck

end Presentation

end DarkCorners.ContractVerifier
