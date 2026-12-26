/-!
# A program with entry functions and driver functions

A program of this form has entry functions, which its platform calls, and it
calls driver functions, which have no body in the program.

- The platform calls `init` one time. After the return of `init`, it calls
  an entry function again and again. It selects the entry function. It makes
  a call only after the return of the call before: no call is inside
  another. A call that comes while an entry function is open (an interrupt)
  is not in this model.
- An entry function calls driver functions, one at a time, and returns.

This is the usual form of control software. With one entry function it is
`init(); while(1) loop()` of Erbsen, Gruetter, Choi, Wood and Chlipala,
"Integration verification across software and hardware for a simple embedded
system" (PLDI 2021), section 5.2, and `reset` and `step` of Bourke, Brun,
Dagand, Leroy, Pouzet and Rieg, "A formally verified compiler for Lustre"
(PLDI 2017), section 2.2. **Difference:** those sources have one entry
function after the first one. Here the platform selects one of a list.

## The specification is an automaton

The specification of such a program is a `Machine`: an automaton on the
calls and returns. Its state is a ghost, a list of Booleans. Each event has
an update of the ghost, and each event of the program has a guard.

| Event | Made by | Update | Guard |
|---|---|---|---|
| call of an entry function | the platform | `Entry.enter` | none: the platform must make no call while an entry function is open |
| return of an entry function | the program | none | `Entry.guard`: the program must show it |
| call of a driver function, with its return | the program, then the drivers | `Driver.update`, which can read the result | `Driver.guard`: the program must show it at the call |

This is the form of the Aoraï plug-in of Frama-C (Stouls and Prevosto,
"Aoraï plugin tutorial", Frama-C 33.0, sections 3.1 and 5.1): an automaton on
the `CALL` and `RETURN` events of C functions, with variables, checked by
generated contracts. That tool checks the safety part only (section 2.3), and
so does this one. **Differences:**

1. Aoraï has events only for functions with a body, and one `main`. Here the
   events are also the calls of functions with no body, and the platform
   calls the entry functions.
2. Aoraï takes any automaton. Here the control part is fixed (`Mode`), and a
   person gives only the ghost, the updates and the guards.
3. A driver call and its return are one event here. Reason: in a sequential
   program nothing is between them. A model with steps has two steps.

## Who is to blame

`Machine.run` reads a list of events. It stops with `Verdict.program` at the
first guard that is false, and with `Verdict.platform` at the first event
that the platform must not make. `Machine.accepts` is false only for
`Verdict.program`: after an error of the platform, the program has no
obligation. This is the reading of Penninckx, Jacobs and Piessens, "Sound,
modular and compositional verification of the input/output behavior of
programs" (ESOP 2015), section 3.2: if the environment breaks a prediction,
each later action is allowed.

## The header for VeriFast

`Machine.header` prints one contract for each function.

- A driver function: `requires` has the guard, and `ensures` has the update.
- An entry function: `ensures` has the guard, and the invariant `inv` of the
  variables of the program for the ghost of the return. `requires` has `inv`
  for the ghost of the return before, and the ghost after `Entry.enter`.
- `init`: `requires` has the first ghost and `module(…)`: the program owns
  its global variables, with their first values.

The caller establishes the precondition of an entry function. No C code calls
an entry function, so VeriFast checks no caller: that the platform keeps its
rule is a platform statement of the implementation. The C file defines `inv`
and repeats the contract of each entry function; VeriFast compares the two.

The printer is trusted. `Machine.checker` and `Machine.traces` make a test:
the printed expressions, compiled as C, against `Machine.run`.
-/

namespace DarkCorners.Entries

/-! ## Boolean expressions -/

/-- An expression over the fields of the ghost and the result of a driver
function. `var i` is the field `i`; the result is the variable after the
last field. -/
inductive BExp where
  | lit (b : Bool)
  | var (i : Nat)
  | not (a : BExp)
  | and (a b : BExp)
  | or (a b : BExp)
  | imp (a b : BExp)
  deriving DecidableEq, Repr

def BExp.eval (env : Nat → Bool) : BExp → Bool
  | .lit b => b
  | .var i => env i
  | .not a => !a.eval env
  | .and a b => a.eval env && b.eval env
  | .or a b => a.eval env || b.eval env
  | .imp a b => !a.eval env || b.eval env

/-- The expression in C, which is also the form of VeriFast. -/
def BExp.print (names : List String) : BExp → String
  | .lit b => if b then "true" else "false"
  | .var i => names.getD i "?"
  | .not a => s!"!{a.print names}"
  | .and a b => s!"({a.print names} && {b.print names})"
  | .or a b => s!"({a.print names} || {b.print names})"
  | .imp a b => s!"(!{a.print names} || {b.print names})"

/-- The expression reads the variable `i`. -/
def BExp.reads (i : Nat) : BExp → Bool
  | .lit _ => false
  | .var j => i == j
  | .not a => a.reads i
  | .and a b | .or a b | .imp a b => a.reads i || b.reads i

/-! ## The automaton -/

/-- A driver function: a function of C with no body. -/
structure Driver where
  name : String
  /-- The function returns a Boolean. If not, it returns no value. -/
  returns : Bool
  /-- What a call needs from the ghost. The program must show it. -/
  guard : BExp
  /-- The ghost after the call and its return, one expression for each
  field. It can read the result. -/
  update : List BExp
  /-- A comment for the header: where the guard is from. -/
  source : String := ""
  deriving Repr

/-- An entry function: a function of C that the platform calls. -/
structure Entry where
  name : String
  /-- The ghost at the call, one expression for each field, from the ghost at
  the return before. `init` has no return before, and this field is not
  used for it. -/
  enter : List BExp
  /-- What the return needs from the ghost. The program must show it. -/
  guard : BExp
  /-- A comment for the header: where the guard is from. -/
  source : String := ""
  deriving Repr

/-- The specification of a program: an automaton on its calls and returns. -/
structure Machine where
  /-- The name of the C file, with no suffix. VeriFast has it as the module.
  It must not be the name of a function: VeriFast then reads the name as the
  function. -/
  module : String
  /-- The names of the fields of the ghost. -/
  fields : List String
  /-- The ghost at the call of `init`. -/
  first : List Bool
  init : Entry
  /-- The entry functions that the platform calls after `init`. -/
  entries : List Entry
  drivers : List Driver
  deriving Repr

/-- The values of the variables: the fields, then the result. -/
def env (ghost : List Bool) (result : Bool) (i : Nat) : Bool :=
  (ghost ++ [result]).getD i false

/-- An event of a run. A driver call and its return are one event. -/
inductive Event where
  /-- The platform calls the entry function `e` of the list. -/
  | enter (e : Nat)
  /-- The open entry function returns. -/
  | leave
  /-- The program calls the driver function `d` of the list, and the call
  returns `result`. -/
  | call (d : Nat) (result : Bool)
  deriving DecidableEq, Repr

/-- The control part of the state. -/
inductive Mode where
  /-- `init` is open. -/
  | init
  /-- The entry function `e` is open. -/
  | inside (e : Nat)
  /-- No entry function is open. -/
  | idle
  deriving DecidableEq, Repr

/-- The state of the automaton. A run starts inside `init`, with the first
ghost. -/
structure Config where
  mode : Mode
  ghost : List Bool
  deriving DecidableEq, Repr

def Machine.start (m : Machine) : Config := ⟨.init, m.first⟩

/-- The result of one event. -/
inductive Verdict where
  | ok (c : Config)
  /-- The program broke a guard, or it made an event with no open entry
  function. -/
  | program
  /-- The platform made a call while an entry function was open, or a call
  of no entry function of the list. -/
  | platform
  deriving DecidableEq, Repr

/-- The entry function that is open. -/
def Machine.opened (m : Machine) : Mode → Option Entry
  | .init => some m.init
  | .inside e => m.entries[e]?
  | .idle => none

def Machine.step (m : Machine) (c : Config) : Event → Verdict
  | .enter e =>
    match c.mode, m.entries[e]? with
    | .idle, some en => .ok ⟨.inside e, en.enter.map (·.eval (env c.ghost false))⟩
    | _, _ => .platform
  | .leave =>
    match m.opened c.mode with
    | some en => if en.guard.eval (env c.ghost false) then .ok ⟨.idle, c.ghost⟩ else .program
    | none => .program
  | .call d result =>
    match m.opened c.mode, m.drivers[d]? with
    | some _, some dr =>
      if dr.guard.eval (env c.ghost false) then
        .ok ⟨c.mode, dr.update.map (·.eval (env c.ghost (dr.returns && result)))⟩
      else .program
    | _, _ => .program

/-- The verdict of a list of events, from a state. -/
def Machine.run (m : Machine) (c : Config) : List Event → Verdict
  | [] => .ok c
  | e :: es =>
    match m.step c e with
    | .ok c' => m.run c' es
    | v => v

/-- The program keeps the specification on this list of events: it breaks no
guard before an error of the platform. -/
def Machine.accepts (m : Machine) (es : List Event) : Bool :=
  m.run m.start es != .program

/-- The form of a machine that the printer needs. -/
def Machine.wellFormed (m : Machine) : Bool :=
  let n := m.fields.length
  m.first.length == n &&
    !((m.init :: m.entries).map (·.name) ++ m.drivers.map (·.name)).contains m.module &&
    (m.entries.all fun e => e.enter.length == n && e.enter.all (!·.reads n)) &&
    (m.init :: m.entries).all (fun e => !e.guard.reads n) &&
    m.drivers.all fun d =>
      d.update.length == n && !d.guard.reads n && (d.returns || d.update.all (!·.reads n))

/-! ## The header -/

def bool (b : Bool) : String := if b then "true" else "false"

def commas (xs : List String) : String := ", ".intercalate xs

/-- The names of the variables in a contract of a driver function. -/
def Machine.names (m : Machine) : List String := m.fields ++ ["result"]

/-- The names of the fields at the return before, in the precondition of an
entry function. -/
def Machine.lastNames (m : Machine) : List String := m.fields.map (· ++ "0")

def Machine.header (m : Machine) (about : String) : Except String String := do
  unless m.wellFormed do throw "the machine has not the form that the printer needs"
  let guard := s!"GEN_{m.module.toUpper}_H"
  let params := commas (m.fields.map ("bool " ++ ·))
  let binds := commas (m.fields.map ("?" ++ ·))
  let mut out := s!"// gen_{m.module}.h: the contracts of the entry functions and of the driver
// functions, {about}.
// Generated. Do not edit.
#ifndef {guard}
#define {guard}

#include <stdbool.h>

// The ghost: the state of the automaton.
//@ predicate st({params});

// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
//@ predicate inv({params};);
"
  for d in m.drivers do
    let pre := if d.guard == .lit true then "" else s!" &*& {d.guard.print m.names}"
    let from_ := if d.source.isEmpty then "" else s!" At the call: {d.source}."
    out := out ++ s!"
// A driver function.{from_}
{if d.returns then "bool" else "void"} {d.name}(void);
    //@ requires st({binds}){pre};
    //@ ensures st({commas (d.update.map (·.print m.names))});
"
  let post (e : Entry) :=
    let g := if e.guard == .lit true then "" else s!" &*& {e.guard.print m.names}"
    s!"st({binds}) &*& inv({commas m.fields}){g}"
  let from_ (e : Entry) := if e.source.isEmpty then "" else s!" At the return: {e.source}."
  out := out ++ s!"
// The platform calls init one time, with the first ghost and the global
// variables of the program.{from_ m.init}
void {m.init.name}(void);
    //@ requires st({commas (m.first.map bool)}) &*& module({m.module}, true);
    //@ ensures {post m.init};
"
  for e in m.entries do
    out := out ++ s!"
// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition.{from_ e}
void {e.name}(void);
    //@ requires inv({commas (m.lastNames.map ("?" ++ ·))}) &*& st({commas (e.enter.map (·.print m.lastNames))});
    //@ ensures {post e};
"
  return out ++ "\n#endif\n"

/-! ## The test of the printer -/

/-- The name of an event in a trace for the test. -/
def Machine.eventName (m : Machine) (c : Config) : Event → String
  | .enter e => s!"enter_{(m.entries[e]?.map (·.name)).getD "?"}"
  | .leave => s!"leave_{((m.opened c.mode).map (·.name)).getD "?"}"
  | .call d _ => (m.drivers[d]?.map (·.name)).getD "?"

def bit (b : Bool) : String := if b then "1" else "0"

/-- Random lists of events, with the ghost of `Machine.step` before each
event and the value of its guard. A line is `name result fields… guard`. The
platform keeps its rule in these lists, and the program does not. -/
def Machine.traces (m : Machine) (seed count : Nat) : String := Id.run do
  let mut gen := mkStdGen seed
  let mut out := ""
  let zeros := " ".intercalate (m.fields.map fun _ => "0")
  for _ in [0:count] do
    out := out ++ s!"reset 0 {zeros} 0\n"
    let mut c := m.start
    for _ in [0:40] do
      let (i, gen') := randNat gen 0 (m.drivers.length + 1)
      let (r, gen'') := randNat gen' 0 1
      let (k, gen''') := randNat gen'' 0 (m.entries.length - 1)
      gen := gen'''
      let ev : Event :=
        if c.mode == .idle then .enter k
        else if i < m.drivers.length then .call i (r == 1) else .leave
      let result := match ev with | .call _ r => r | _ => false
      let ok := match m.step c ev with | .program => false | _ => true
      out := out ++
        s!"{m.eventName c ev} {bit result} {" ".intercalate (c.ghost.map bit)} {bit ok}\n"
      -- The test goes on after a guard that is false: the update is the same.
      c := match ev with
        | .enter e => ⟨.inside e, ((m.entries[e]?.map (·.enter)).getD []).map (·.eval (env c.ghost false))⟩
        | .leave => ⟨.idle, c.ghost⟩
        | .call d r =>
          match m.drivers[d]? with
          | some dr => ⟨c.mode, dr.update.map (·.eval (env c.ghost (dr.returns && r)))⟩
          | none => c
  return out

/-- A C program with the printed expressions as ordinary code. It reads the
lines of `Machine.traces`, calculates the ghost and the guard from the
printed expressions, and compares. -/
def Machine.checker (m : Machine) : Except String String := do
  unless m.wellFormed do throw "the machine has not the form that the printer needs"
  let fs := m.fields
  let n := fs.length
  let assign (vals : List String) (pre : String) :=
    " ".intercalate ((fs.zip vals).map fun (f, v) => s!"{pre}{f} = {v};")
  let case (name guard : String) (update : List String) :=
    s!"        else if (strcmp(name, \"{name}\") == 0) \{
            guard = {guard};
            {assign update "n_"}
        }
"
  let mut cases := ""
  for d in m.drivers do
    cases := cases ++ case d.name (d.guard.print m.names) (d.update.map (·.print m.names))
  for e in m.init :: m.entries do
    cases := cases ++ case s!"leave_{e.name}" (e.guard.print m.names) fs
  for e in m.entries do
    cases := cases ++ case s!"enter_{e.name}" "true" (e.enter.map (·.print m.names))
  let scan := " ".intercalate (List.replicate (n + 2) "%d")
  let args := commas ((List.range n).map fun i => s!"&e[{i}]")
  return s!"// check_{m.module}.c: generated. Do not edit.
// The printed contracts of gen_{m.module}.h as ordinary C, to compare with Lean.
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

int main(void) \{
    bool {commas fs};
    {assign (m.first.map bool) ""}
    char name[64];
    int r, e[{n}], e_guard;
    long line = 0;
    while (scanf(\"%63s {scan}\", name, &r, {args}, &e_guard) == {n + 3}) \{
        line++;
        bool result = r != 0, guard = true;
        bool {commas (fs.map ("n_" ++ ·))};
        if (strcmp(name, \"reset\") == 0) \{ {assign (m.first.map bool) ""} continue; }
        if ({" || ".intercalate ((fs.zipIdx).map fun (f, i) => s!"{f} != (e[{i}] != 0)")}) \{
            printf(\"line %ld: the ghost is different\\n\", line);
            return 1;
        }
        if (0) \{}
{cases}        else \{ printf(\"line %ld: no event %s\\n\", line, name); return 1; }
        if (guard != (e_guard != 0)) \{
            printf(\"line %ld: the guard is different\\n\", line);
            return 1;
        }
        {assign (fs.map ("n_" ++ ·)) ""}
    }
    printf(\"ok: %ld lines\\n\", line);
    return 0;
}
"

end DarkCorners.Entries
