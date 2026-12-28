module

public import DarkCorners.ContractVerifier

/-!
# The contracts of a machine, for VeriFast

A `Machine` has functions of Lean, and VeriFast reads text. A `Presentation`
of a machine has what a printer needs:

- the fields of the ghost for VeriFast, each with a name and a type (`Ty`),
  and the values of the fields for a ghost of the machine;
- an expression (`Exp`) for each update and each guard;
- **a proof for each expression**: it has the value of the function of the
  machine, for each ghost and each result;
- the names of the functions in C.

A person writes the presentation. Lean checks the proofs, so the expressions
are not trusted. `Presentation.header` prints the expressions.

## The header

`Presentation.header` prints one contract for each function. The ghost is the
predicate `st`, with one argument for each field.

- A driver function: `requires` has the guard `Machine.pre`. `ensures` has
  the ghost after the call and the return (`Machine.call`, `Machine.ret`).
- An entry function: `ensures` has the guard `Machine.done`, and the
  invariant `inv` of the variables of the program for the ghost of the
  return. `requires` has `inv` for the ghost of the return before, and the
  ghost after that return and this call (`Machine.leave`, `Machine.enter`).
- `init`: `requires` has the first ghost and `module(…)`: the program owns
  its global variables, with their first values.

The caller establishes the precondition of an entry function. No C code calls
an entry function, so VeriFast checks no caller: that the platform calls the
entry functions in this way is a platform statement of the implementation
(`Presentation.platformText`). The C file defines `inv` and repeats the
contract of each entry function; VeriFast compares the two.

The reading of a contract with a ghost as a statement about the calls of a
program is that of Penninckx, Jacobs and Piessens, "Sound, modular and
compositional verification of the input/output behavior of programs" (ESOP
2015), Theorem 1: each trace of a program with an accepted contract is
allowed by the contract, also for a run that does not end. **Differences:**
there the contract is a set of permissions in the precondition of `main`;
here it is a ghost with an update in each postcondition. There the language
has one `main`; here the platform calls the entry functions. So their theorem
supports the reading of the driver contracts, and it does not cover the entry
functions.

## What is trusted

No proof connects the text of the header and the machine. That the contracts
of the header say the machine statement is a platform statement of the
implementation (`Presentation.contractsText`). `Presentation.certificate` has
it in its `context`, so a completed development has it in its assumptions.

Two things make this trust smaller: the proofs of the presentation, and the
test (`Presentation.checker`, `Presentation.traces`): the printed
expressions, compiled as C, against the machine on random lists of events.

## The certificate

`Presentation.certificate` makes the certificate of VeriFast for the machine
statement. A person writes no reading: the certificate names the machine
statement only. It is an ordinary `VerifierCertificate`.
-/

@[expose] public section

namespace DarkCorners.ContractVerifier

/-! ## Values and expressions -/

/-- A type of a field of the ghost in VeriFast. -/
inductive Ty where
  | bool
  /-- An integer with no bound: `int` in a predicate of VeriFast. -/
  | int
  deriving DecidableEq, Repr

/-- A value of a field. -/
inductive Value where
  | bool (b : Bool)
  | int (i : Int)
  deriving DecidableEq, Repr

instance : Coe Bool Value := ⟨.bool⟩
instance : Coe Int Value := ⟨.int⟩

namespace Value

def ty : Value → Ty
  | .bool _ => .bool
  | .int _ => .int

def toBool : Value → Bool
  | .bool b => b
  | .int _ => false

def toInt : Value → Int
  | .int i => i
  | .bool _ => 0

/-- The value in C, which is also the form of VeriFast. -/
def print : Value → String
  | .bool b => if b then "true" else "false"
  | .int i => if i < 0 then s!"({i})" else s!"{i}"

/-- The value as a number, for a line of a test. -/
def num : Value → String
  | .bool b => if b then "1" else "0"
  | .int i => s!"{i}"

end Value

/-- An expression over the fields of the ghost and the result of a driver
function. `var i` is the field `i`. -/
inductive Exp where
  | lit (v : Value)
  | var (i : Nat)
  | result
  | not (a : Exp)
  | and (a b : Exp)
  | or (a b : Exp)
  | imp (a b : Exp)
  | eq (a b : Exp)
  | lt (a b : Exp)
  | le (a b : Exp)
  | add (a b : Exp)
  | sub (a b : Exp)
  | ite (c a b : Exp)
  deriving DecidableEq, Repr

namespace Exp

/-- The literal `true`. -/
def tt : Exp := .lit (.bool true)

/-- The literal `false`. -/
def ff : Exp := .lit (.bool false)

/-- The value of an expression. `env` has the values of the fields, and `res`
is the result. An expression with a wrong type has a value too; `ty` finds
it, and `Presentation.header` refuses it. -/
def eval (env : List Value) (res : Value) : Exp → Value
  | .lit v => v
  | .var i => env.getD i (.bool false)
  | .result => res
  | .not a => .bool (!(a.eval env res).toBool)
  | .and a b => .bool ((a.eval env res).toBool && (b.eval env res).toBool)
  | .or a b => .bool ((a.eval env res).toBool || (b.eval env res).toBool)
  | .imp a b => .bool (!(a.eval env res).toBool || (b.eval env res).toBool)
  | .eq a b => .bool (a.eval env res == b.eval env res)
  | .lt a b => .bool ((a.eval env res).toInt < (b.eval env res).toInt)
  | .le a b => .bool ((a.eval env res).toInt ≤ (b.eval env res).toInt)
  | .add a b => .int ((a.eval env res).toInt + (b.eval env res).toInt)
  | .sub a b => .int ((a.eval env res).toInt - (b.eval env res).toInt)
  | .ite c a b => if (c.eval env res).toBool then a.eval env res else b.eval env res

/-- The type of an expression, if each part has the type that its operator
needs. `fields` has the types of the fields, and `res` the type of the
result, if the expression can read a result. -/
def ty (fields : List Ty) (res : Option Ty) : Exp → Option Ty
  | .lit v => some v.ty
  | .var i => fields[i]?
  | .result => res
  | .not a => if a.ty fields res = some .bool then some .bool else none
  | .and a b | .or a b | .imp a b =>
    if a.ty fields res = some .bool ∧ b.ty fields res = some .bool then some .bool else none
  | .eq a b =>
    if (a.ty fields res).isSome ∧ a.ty fields res = b.ty fields res then some .bool else none
  | .lt a b | .le a b =>
    if a.ty fields res = some .int ∧ b.ty fields res = some .int then some .bool else none
  | .add a b | .sub a b =>
    if a.ty fields res = some .int ∧ b.ty fields res = some .int then some .int else none
  | .ite c a b =>
    if c.ty fields res = some .bool ∧ a.ty fields res = b.ty fields res then a.ty fields res
    else none

/-- The fields that an expression reads. -/
def vars : Exp → List Nat
  | .lit _ | .result => []
  | .var i => [i]
  | .not a => a.vars
  | .and a b | .or a b | .imp a b | .eq a b | .lt a b | .le a b | .add a b | .sub a b =>
    a.vars ++ b.vars
  | .ite c a b => c.vars ++ a.vars ++ b.vars

/-- The expression in C, which is also the form of VeriFast. -/
def print (names : List String) : Exp → String
  | .lit v => v.print
  | .var i => names.getD i "?"
  | .result => "result"
  | .not a => s!"!{a.print names}"
  | .and a b => s!"({a.print names} && {b.print names})"
  | .or a b => s!"({a.print names} || {b.print names})"
  | .imp a b => s!"(!{a.print names} || {b.print names})"
  | .eq a b => s!"({a.print names} == {b.print names})"
  | .lt a b => s!"({a.print names} < {b.print names})"
  | .le a b => s!"({a.print names} <= {b.print names})"
  | .add a b => s!"({a.print names} + {b.print names})"
  | .sub a b => s!"({a.print names} - {b.print names})"
  | .ite c a b => s!"({c.print names} ? {a.print names} : {b.print names})"

end Exp

/-! ## The presentation -/

/-- A driver function for the printer. -/
structure DriverText where
  /-- The name of the function in C. -/
  name : String
  /-- The type of the value that the function returns. `none`: no value. -/
  returns : Option Ty := none
  /-- `Machine.pre`, as an expression. -/
  pre : Exp := .tt
  /-- The ghost after the call and its return, one expression for each
  field. It can read the result. -/
  after : List Exp
  /-- A comment for the header: what the guard is. -/
  source : String := ""
  deriving Repr

/-- What the printer needs for a machine. See the text of the module. -/
structure Presentation {D E R G : Type} (m : Machine D E R G) where
  /-- The name of the C file, with no suffix. VeriFast has it as the module.
  It must not be the name of a function: VeriFast then reads the name as the
  function. -/
  module : String
  /-- The fields of the ghost in VeriFast. -/
  fields : List (String × Ty)
  /-- A comment for the header: what a field says, by its name. -/
  fieldSource : String → String := fun _ => ""
  /-- The values of the fields for a ghost of the machine. -/
  values : G → List Value
  /-- The value of a result. -/
  result : R → Value
  /-- The name in C of the first entry function. -/
  init : String := "init"
  /-- The entry functions that the platform calls after `init`. -/
  entries : List E
  /-- The driver functions. -/
  drivers : List D
  /-- The name in C of an entry function. -/
  entry : E → String
  driver : D → DriverText
  /-- `Machine.done`, as an expression. -/
  done : Option E → Exp
  /-- A comment for the header: what the guard of a return is. -/
  doneSource : Option E → String := fun _ => ""
  /-- The ghost at the call of an entry function, one expression for each
  field, from the ghost at the return before. -/
  enter : E → List Exp
  /-- Results for the test of the printer. -/
  results : List R
  pre_agrees : ∀ d g, (driver d).pre.eval (values g) (.bool false) = .bool (m.pre d g)
  after_agrees : ∀ d r g,
    (driver d).after.map (·.eval (values g) (result r)) = values (m.ret d r (m.call d g))
  done_agrees : ∀ e g, (done e).eval (values g) (.bool false) = .bool (m.done e g)
  enter_agrees : ∀ e g,
    (enter e).map (·.eval (values g) (.bool false)) = values (m.enter e (m.leave g))

namespace Presentation

variable {D E R G : Type} {m : Machine D E R G}

/-- The name in C of an entry function; `none` is `init`. -/
def entryName (p : Presentation m) : Option E → String
  | none => p.init
  | some e => p.entry e

/-- The names in C of the entry functions, with `init` first. -/
def entryNames (p : Presentation m) : List String :=
  p.init :: p.entries.map p.entry

/-- The names in C of the driver functions. -/
def driverNames (p : Presentation m) : List String :=
  p.drivers.map fun d => (p.driver d).name

def names (p : Presentation m) : List String := p.fields.map (·.1)

def types (p : Presentation m) : List Ty := p.fields.map (·.2)

/-- The form that the printer needs: each expression has its type, each name
is used one time, and the first ghost has the types of the fields. -/
def wellFormed (p : Presentation m) : Bool :=
  let ts := p.types
  let all := p.entryNames ++ p.driverNames
  (p.values m.first).map Value.ty == ts &&
    all.Nodup && p.names.Nodup && !all.contains p.module && !p.names.contains "result" &&
    !p.results.isEmpty &&
    (p.drivers.all fun d =>
      let t := p.driver d
      t.pre.ty ts none == some .bool && t.after.map (·.ty ts t.returns) == ts.map some) &&
    ((none :: p.entries.map some).all fun e => (p.done e).ty ts none == some .bool) &&
    p.entries.all fun e => (p.enter e).map (·.ty ts none) == ts.map some

/-! ## The header -/

def Ty.c : Ty → String
  | .bool => "bool"
  | .int => "int"

def commas (xs : List String) : String := ", ".intercalate xs

/-- The names of the fields at the return before, in the precondition of an
entry function. -/
def lastNames (p : Presentation m) : List String := p.names.map (· ++ "0")

/-- The header for VeriFast. `about` is a text for its first comment. -/
def header (p : Presentation m) (about : String) : Except String String := do
  unless p.wellFormed do throw "the presentation has not the form that the printer needs"
  let guard := s!"GEN_{p.module.toUpper}_H"
  let params := commas (p.fields.map fun (n, t) => s!"{Ty.c t} {n}")
  let binds := commas (p.names.map ("?" ++ ·))
  let mut out := s!"// gen_{p.module}.h: the contracts of the entry functions and of the driver
// functions, {about}.
// Generated. Do not edit.
#ifndef {guard}
#define {guard}

#include <stdbool.h>

// The ghost: the state of the machine.
//@ predicate st({params});

// The invariant of the variables of the program, for a value of the ghost.
// The C file has its definition.
//@ predicate inv({params};);
"
  for d in p.drivers do
    let t := p.driver d
    let pre := if t.pre == .tt then "" else s!" &*& {t.pre.print p.names}"
    let from_ := if t.source.isEmpty then "" else s!" At the call: {t.source}."
    let ret := match t.returns with
      | some ty => Ty.c ty
      | none => "void"
    out := out ++ s!"
// A driver function.{from_}
{ret} {t.name}(void);
    //@ requires st({binds}){pre};
    //@ ensures st({commas (t.after.map (·.print p.names))});
"
  let post (e : Option E) :=
    let g := if p.done e == .tt then "" else s!" &*& {(p.done e).print p.names}"
    s!"st({binds}) &*& inv({commas p.names}){g}"
  let from_ (e : Option E) :=
    if (p.doneSource e).isEmpty then "" else s!" At the return: {p.doneSource e}."
  out := out ++ s!"
// The platform calls {p.init} one time, with the first ghost and the global
// variables of the program.{from_ none}
void {p.init}(void);
    //@ requires st({commas ((p.values m.first).map Value.print)}) &*& module({p.module}, true);
    //@ ensures {post none};
"
  for e in p.entries do
    out := out ++ s!"
// An entry function. The platform calls it after the return of the entry
// function before: the caller establishes the precondition.{from_ (some e)}
void {p.entry e}(void);
    //@ requires inv({commas (p.lastNames.map ("?" ++ ·))}) &*& st({commas ((p.enter e).map (·.print p.lastNames))});
    //@ ensures {post (some e)};
"
  return out ++ "\n#endif\n"

/-! ## The platform statements, as text -/

/-- The text of the platform statement about the calls of the entry
functions, for the C side. A development adds how the calls and returns are
seen in the phenomena of its context. -/
def platformText (p : Presentation m) : String :=
  s!"The platform calls the function {p.init} of the header gen_{p.module}.h one time, with the global variables of the program at their first values. After the return of {p.init}, the platform calls one of the functions {commas (p.entries.map p.entry)} again and again, each call after the return of the call before. Nothing changes the variables of the program from the return of an entry function to the next call. The program calls a driver function only while an entry function is open."

/-- The text of the platform statement about the header. -/
def contractsText (p : Presentation m) : String :=
  s!"The contracts of the header gen_{p.module}.h say the machine statement: if a program has these contracts and the platform calls its entry functions as the platform statement says, then at each call of a driver function and at each return of an entry function the guard of the machine is true, for the ghost of the machine after the events before."

/-! ## The certificate -/

/-- The certificate of VeriFast for a program with the header of this
presentation. `key` is the machine statement. `context` has the platform
statements: how the platform calls the entry functions, that VeriFast is
sound for the C of the platform, and that the contracts of the header say
the machine statement. `description` is the output of the tool. -/
def certificate {K : Type} (p : Presentation m) (key : K) (context : List K)
    (description : String) : VerifierCertificate K where
  entry_proved := p.entryNames.map fun f => ⟨f, [], [key]⟩
  extern_assumed := p.driverNames.map fun f => ⟨f, [key], []⟩
  other := []
  context := context
  description := description

/-- The certificate proves the machine statement, and nothing else. -/
theorem certificate_proved {K : Type} [DecidableEq K] (p : Presentation m) (key : K)
    (context : List K) (description : String) :
    ∀ k ∈ (p.certificate key context description).proved, k = key := by
  intro k hk
  simp only [VerifierCertificate.proved, certificate, List.append_nil, List.mem_append,
    List.mem_flatMap, List.mem_map] at hk
  rcases hk with ⟨_, ⟨_, _, rfl⟩, h⟩ | ⟨_, ⟨_, _, rfl⟩, h⟩ <;> simpa using h

/-- The certificate assumes the platform statements of `context`, and
nothing else. -/
theorem certificate_assumed {K : Type} (p : Presentation m) (key : K) (context : List K)
    (description : String) :
    (p.certificate key context description).assumed = context := by
  simp [VerifierCertificate.assumed, certificate]

/-! ## The test of the printer -/

/-- Random lists of events, with the ghost of the machine before each event
and the value of its guard. A line is `name result fields… guard`. The
platform calls the entry functions in the legal order in these lists. The
program does not keep its guards. -/
def traces (p : Presentation m) (seed count : Nat) : String := Id.run do
  let mut gen := mkStdGen seed
  let mut out := ""
  let line (name : String) (r : String) (g : G) (ok : Bool) : String :=
    s!"{name} {r} {" ".intercalate ((p.values g).map Value.num)} {if ok then "1" else "0"}\n"
  for _ in [0:count] do
    out := out ++ line "reset" "0" m.first true
    let mut g := m.first
    let mut opened : Option (Option E) := some none
    for _ in [0:40] do
      let (i, gen₁) := randNat gen 0 p.drivers.length
      let (j, gen₂) := randNat gen₁ 0 (p.results.length - 1)
      let (k, gen₃) := randNat gen₂ 0 (p.entries.length - 1)
      gen := gen₃
      match opened with
      | none =>
        match p.entries[k]? with
        | some e =>
          out := out ++ line s!"enter_{p.entry e}" "0" g true
          g := m.enter e (m.leave g)
          opened := some (some e)
        | none => pure ()
      | some e =>
        match p.drivers[i]?, p.results[j]? with
        | some d, some r =>
          out := out ++ line (p.driver d).name (p.result r).num g (m.pre d g)
          g := m.ret d r (m.call d g)
        | _, _ =>
          out := out ++ line s!"leave_{p.entryName e}" "0" g (m.done e g)
          opened := none
  return out

/-- A C program with the printed expressions as ordinary code. It reads the
lines of `traces`, calculates the ghost and the guard from the printed
expressions, and compares. -/
def checker (p : Presentation m) : Except String String := do
  unless p.wellFormed do throw "the presentation has not the form that the printer needs"
  let cty : Ty → String
    | .bool => "bool"
    | .int => "long"
  let fs := p.names
  let n := fs.length
  let decls (pre : String) := " ".intercalate (p.fields.map fun (f, t) => s!"{cty t} {pre}{f};")
  let assign (vals : List String) (pre : String) :=
    " ".intercalate ((fs.zip vals).map fun (f, v) => s!"{pre}{f} = {v};")
  let case (name result guard : String) (update : List String) :=
    s!"        else if (strcmp(name, \"{name}\") == 0) \{
            {result}guard = {guard};
            {assign update "n_"}
        }
"
  let mut cases := ""
  for d in p.drivers do
    let t := p.driver d
    let result := match t.returns with
      | some .bool => "bool result = r != 0; "
      | some .int => "long result = r; "
      | none => ""
    cases := cases ++ case t.name result (t.pre.print fs) (t.after.map (·.print fs))
  for e in none :: p.entries.map some do
    cases := cases ++ case s!"leave_{p.entryName e}" "" ((p.done e).print fs) fs
  for e in p.entries do
    cases := cases ++ case s!"enter_{p.entry e}" "" "true" ((p.enter e).map (·.print fs))
  let first := assign ((p.values m.first).map Value.print) ""
  let scan := " ".intercalate (List.replicate (n + 2) "%ld")
  let args := ", ".intercalate ((List.range n).map fun i => s!"&e[{i}]")
  let differs := " || ".intercalate (fs.zipIdx.map fun (f, i) => s!"(long){f} != e[{i}]")
  return s!"// check_{p.module}.c: generated. Do not edit.
// The printed contracts of gen_{p.module}.h as ordinary C, to compare with Lean.
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

int main(void) \{
    {decls ""}
    {first}
    char name[64];
    long r, e[{n + 1}], e_guard;
    long line = 0;
    while (scanf(\"%63s {scan}\", name, &r, {args}, &e_guard) == {n + 3}) \{
        line++;
        bool guard = true;
        {decls "n_"}
        if (strcmp(name, \"reset\") == 0) \{ {first} continue; }
        if ({differs}) \{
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

end Presentation

end DarkCorners.ContractVerifier
