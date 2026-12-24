import Examples.LanderSteps.Adequacy

/-!
# The Lander with steps: the generator for VeriFast

This program writes, for each design:

- the header `vf/gen_latch.h`, `vf/gen_filter.h`: the contracts of the driver
  functions, from the statements of the function part;
- the certificate `Generated.lean`, from the output of VeriFast;
- a test of the printed ghost: `vf/check_*.c` and traces for it.

    lake env lean --run Examples/LanderSteps/Gen.lean header latch
    lake env lean --run Examples/LanderSteps/Gen.lean checker latch
    lake env lean --run Examples/LanderSteps/Gen.lean traces latch 7 200
    lake env lean --run Examples/LanderSteps/Gen.lean certificate L.vfmanifest L.json F.vfmanifest F.json
    lake env lean --run Examples/LanderSteps/Gen.lean refuse

`vf/verify.sh` runs all of it.

## From a statement to a contract

A call of a driver function in C is two steps of a behavior: the call, and
the return with `result`. A statement of the function part is
`□ (called ∧ call = f → φ)` with the ghost `Calls`. `φ` reads the field `st`
of the ghost only.

- The ghost `St` is the predicate `st`, with one argument for each field.
- `requires` is the step of the call: `φ` is the precondition of `f`.
- `ensures` is the step of the return: the ghost after the call of `f`
  (`St.call`) and then after its return with `result` (`St.ret`).
- The first ghost is the precondition of the function type `entry`. The
  platform starts a function of this type (`Tool.harness`).

The header has no moment and no period. The generator refuses a statement
that reads a phenomenon other than the four wires of the channel.

No platform statement says what a driver function returns. That is a
statement about the drivers, in the domain knowledge of the software
(`Drivers.returns_sensor`, `Drivers.returns_low`).

## What is trusted

The printer is trusted: no proof connects the text of the header and the
Lean statements. Four things make the trust smaller:

- `update_correct`: each printed postcondition is an expression (`BExp`)
  that Lean proves equal to `St.after`, for each ghost and each result;
- `pre_correct`: each printed precondition is an expression that Lean proves
  equal to `allowed`, an ordinary Boolean function;
- `allowed_iff`: the function part is true exactly when each call is
  allowed;
- the test: on random traces of calls, the printed expressions, compiled as
  C, give the ghost of `St.after` and the value of `allowed`.

The generator also reads the precondition from the `IR` of the statement, and
it stops if that is not the expression of `pre_correct`.
-/

open DarkCorners

namespace LanderSteps.Gen

open Architecture

/-! ## Boolean expressions -/

/-- The names of the ghost fields, in the order of `St`. Index 5 is
`result`. -/
def names : List String := ["seen", "low", "readSensor", "readRadar", "cut", "result"]

/-- An expression over the ghost fields and `result`. -/
inductive BExp where
  | lit (b : Bool)
  | var (i : Fin 6)
  | and (a b : BExp)
  | or (a b : BExp)
  | imp (a b : BExp)
  deriving DecidableEq, Repr

def BExp.eval (env : Fin 6 → Bool) : BExp → Bool
  | .lit b => b
  | .var i => env i
  | .and a b => a.eval env && b.eval env
  | .or a b => a.eval env || b.eval env
  | .imp a b => !a.eval env || b.eval env

/-- The expression in C, which is also the form of VeriFast. -/
def BExp.print : BExp → String
  | .lit b => if b then "true" else "false"
  | .var i => names.getD i "?"
  | .and a b => s!"({a.print} && {b.print})"
  | .or a b => s!"({a.print} || {b.print})"
  | .imp a b => s!"(!{a.print} || {b.print})"

def BExp.usesResult : BExp → Bool
  | .lit _ => false
  | .var i => i == 5
  | .and a b | .or a b | .imp a b => a.usesResult || b.usesResult

/-! ## The ghost as six Booleans -/

def env (g : St) (result : Bool) : Fin 6 → Bool
  | 0 => g.seen | 1 => g.low | 2 => g.readSensor | 3 => g.readRadar | 4 => g.cut | 5 => result

def fields (g : St) : List Bool := [g.seen, g.low, g.readSensor, g.readRadar, g.cut]

/-- The ghost after a call of `f` and its return with `result`: the two
steps of one call in C. -/
def St.after (keep : Bool) (g : St) (f : Fn) (result : Bool) : St :=
  (g.call keep f).ret f result

/-- The driver functions, and if they return a value. -/
def functions : List (Fn × String × Bool) :=
  [(.wait_period, "wait_period", false), (.read_sensor, "read_sensor", true),
   (.below_40m, "below_40m", true), (.engine_cutoff, "engine_cutoff", false)]

/-- All values of the six Booleans. -/
def inputs : List (St × Bool) := do
  let a ← [false, true]; let b ← [false, true]; let c ← [false, true]
  let d ← [false, true]; let e ← [false, true]; let r ← [false, true]
  pure (⟨a, b, c, d, e⟩, r)

/-- The expressions that the generator tries for a field of the new ghost:
a constant, a field or the result, and `or` or `and` of two of them. -/
def candidates : List BExp :=
  let vars := (List.finRange 6).map BExp.var
  [.lit false, .lit true] ++ vars ++
    (vars.flatMap fun a => vars.map fun b => BExp.or a b) ++
    (vars.flatMap fun a => vars.map fun b => BExp.and a b)

/-- The expression for the field `i` of the ghost after a call of `f`: the
first candidate with the same value as `St.after` for each input. -/
def synth (keep : Bool) (f : Fn) (i : Nat) : Option BExp :=
  candidates.find? fun e =>
    inputs.all fun (g, r) => e.eval (env g r) == (fields (St.after keep g f r)).getD i false

/-- The new ghost after a call of `f`, as five expressions. -/
def update (keep : Bool) (f : Fn) : Option (List BExp) :=
  (List.range 5).mapM (synth keep f)

/-- **The printed postconditions are the update of the ghost.** For each
design and each driver function, the generator finds five expressions, and
their values are the fields of `St.after`, for each ghost and each result. -/
theorem update_correct : ∀ keep : Bool, ∀ f ∈ functions,
    ∃ u, update keep f.1 = some u ∧
      ∀ a b c d e r : Bool,
        u.map (·.eval (env ⟨a, b, c, d, e⟩ r)) = fields (St.after keep ⟨a, b, c, d, e⟩ f.1 r) := by
  decide

/-- **`St.after` is two steps of the ghost of the statements**: the step of
the call, with no return, and then the step of the return, with no call. -/
theorem after_is_two_steps (keep : Bool) (g : St) (f f' : Fn) (r r' : Bool) :
    St.after keep g f r =
      St.step keep (St.step keep g true f false f r') false f' true f r :=
  rfl

/-! ## What a call needs: an ordinary function -/

/-- A call is allowed with the ghost `g`. -/
def allowed (g : St) : Fn → Bool
  | .engine_cutoff => g.seen && g.low
  | .wait_period => g.readSensor && g.readRadar && (!(g.seen && g.low) || g.cut)
  | _ => true

/-- **The function part is true exactly when each call is allowed.** -/
theorem allowed_iff (keep : Bool) (t : Trace Architecture.Sig) :
    FunctionB keep t ↔ ∀ n, (callsRun keep t n).called (t n cbit) = true →
      allowed (callsRun keep t n).st (t n call) = true := by
  constructor
  · intro h n hn
    generalize hc : t n call = c
    cases c <;> simp only [allowed]
    · have := h.pass n ⟨hn, hc⟩
      cases hs : (callsRun keep t n).st.seen <;> cases hl : (callsRun keep t n).st.low <;>
        simp_all
    · have := h.cutNeeds n ⟨hn, hc⟩
      simp [this.1, this.2]
  · intro h
    refine ⟨fun n hc => ?_, fun n hc => ?_⟩
    · have := h n hc.1
      rw [hc.2] at this
      simpa [allowed] using this
    · have := h n hc.1
      rw [hc.2] at this
      simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      refine ⟨this.1.1, this.1.2, fun hsl => ?_⟩
      rcases this.2 with h' | h'
      · rw [hsl.1, hsl.2] at h'; exact Bool.noConfusion h'
      · exact h'

/-- The precondition of each driver function, as an expression. -/
def preExp : Fn → BExp
  | .engine_cutoff => .and (.var 0) (.var 1)
  | .wait_period => .and (.var 2) (.and (.var 3) (.imp (.and (.var 0) (.var 1)) (.var 4)))
  | _ => .lit true

/-- **The printed preconditions are `allowed`.** -/
theorem pre_correct (f : Fn) : ∀ a b c d e r : Bool,
    (preExp f).eval (env ⟨a, b, c, d, e⟩ r) = allowed ⟨a, b, c, d, e⟩ f := by
  cases f <;> decide

/-! ## From the statements -/

/-- A design: its name, if it keeps the reading, and its statements. -/
structure Design where
  name : String
  keep : Bool
  keys : List Function

def latch : Design := ⟨"latch", true, [.latch_cut_needs_reading, .latch_pass_complete]⟩
def filter : Design := ⟨"filter", false, [.filter_cut_needs_reading, .filter_pass_complete]⟩

def Design.ofName : String → Except String Design
  | "latch" => pure latch
  | "filter" => pure filter
  | n => throw s!"no design {n}: use latch or filter"

/-- A condition on the ghost, from the `IR` of a statement. -/
partial def condition : IR → Except String BExp
  | .app "and" [a, b] => return .and (← condition a) (← condition b)
  | .app "=>" [a, b] => return .imp (← condition a) (← condition b)
  | .app "=" [a, b] => do
    let field := a.render
    unless b.render == "true" do throw s!"cannot print {b.render}"
    match (names.take 5).findIdx? (s!"$ghosts.st.{·}" == field) with
    | some i => if h : i < 6 then return .var ⟨i, h⟩ else throw "no such field"
    | none => throw s!"{field} is not a field of the ghost"
  | e => throw s!"cannot print {e.render}"

/-- What a statement gives for the header. -/
structure Contract where
  /-- The function that the statement is about. -/
  function : String
  /-- What a call of it needs. -/
  pre : BExp
  /-- The first ghost. -/
  init : List String
  /-- The statement keeps the reading from one pass to the next. -/
  keep : Bool

/-- The phenomena that a statement about calls can read: the four wires of
the channel. -/
def callPhenomena : PhenSet Architecture.Sig := {call, cbit, result, rbit}

/-- The contract of a statement of the architecture level. It refuses a
statement that reads another phenomenon than the wires of the channel, for
example `period`: it is not about calls only. -/
def contract (k : Architecture.K) : Except String Contract := do
  let s := Architecture.stmts k
  let name := KeyName.name k
  let scope : PhenSet Architecture.Sig := Scope.scope s
  unless scope ⊆ callPhenomena do
    let other := (scope \ callPhenomena)
    let reads := if Architecture.period ∈ other then "period"
      else "a phenomenon that is not a wire of the channel"
    throw s!"refused: the statement {name} reads {reads}. The header has contracts of calls only."
  match s.statement with
  | .atom (.formal t) =>
    match t.term Architecture.Sig.phenomenonName with
    | .app "ghosted" [.app "ghost" [.app "mk" [_, _, _, _, .app "mk" init],
          .app step (keep :: _), _],
        .app "always" [.app "as" [.app "=>" [.app "and"
          [.app "=" [.app "called" [_, cb], _], .app "=" [c, f]], φ], _]]] =>
      unless step == "LanderSteps.Architecture.Calls.next" do
        throw s!"{name}: the ghost is not Calls.next"
      unless c.render == "software.call" && cb.render == "software.cbit" do
        throw s!"{name}: not a statement about a call"
      return ⟨f.render, ← condition φ, init.map IR.render, keep.render == "true"⟩
    | _ => throw s!"{name}: not of the form □ (called ∧ call = f → φ) with the ghost Calls"
  | _ => throw s!"{name}: not a formal statement"

/-- The contracts of a design. Each precondition from the `IR` must have the
value of `preExp` for each ghost. -/
def Design.contracts (d : Design) : Except String (List (Function × Contract)) :=
  d.keys.mapM fun k => do
    let c ← contract (KeyIn.lift k)
    unless c.keep == d.keep do throw s!"{KeyName.name k}: the ghost is of the other design"
    let fn ← match functions.find? (·.2.1 == c.function) with
      | some (fn, _, _) => pure fn
      | none => throw s!"{KeyName.name k}: no driver function {c.function}"
    unless inputs.all fun (g, r) => c.pre.eval (env g r) == (preExp fn).eval (env g r) do
      throw s!"{KeyName.name k}: the precondition is not the expression of pre_correct"
    return (k, c)

/-! ## The header -/

def stArgs : String := ", ".intercalate ((names.take 5).map ("?" ++ ·))

def header (d : Design) : Except String String := do
  let cs ← d.contracts
  let init ← match cs with
    | (_, c) :: _ => pure c.init
    | [] => throw "no statement"
  let guard := s!"GEN_{d.name.toUpper}_H"
  let mut out := s!"// gen_{d.name}.h: the contracts of the driver functions, for the {d.name} design.
// Generated by Examples/LanderSteps/Gen.lean from the statements of the
// function part. Do not edit.
#ifndef {guard}
#define {guard}

#include <stdbool.h>

// The ghost of the function part: St.
//@ predicate st(bool {", bool ".intercalate (names.take 5)});

// The platform starts one function of this type, with the first ghost.
// (Tool.harness)
typedef void entry(void);
    //@ requires st({", ".intercalate init});
    //@ ensures false;
"
  for (f, fname, returns) in functions do
    let u ← match update d.keep f with
      | some u => pure u
      | none => throw s!"no expression for the ghost after {fname}"
    if !returns && u.any BExp.usesResult then throw s!"{fname} returns no value"
    let mine := cs.filter (·.2.function == fname)
    if mine.isEmpty && preExp f != .lit true then
      throw s!"{fname} has a precondition and no statement"
    let pre := if mine.isEmpty then s!"st({stArgs})" else s!"st({stArgs}) &*& {(preExp f).print}"
    let from_ := if mine.isEmpty then "" else
      " Step of the call: " ++
        ", ".intercalate (mine.map fun (k, _) => s!"Function.{KeyName.name k}") ++ "."
    let ret := if returns then "bool" else "void"
    out := out ++ s!"
//{from_} Step of the return: St.call and St.ret at {fname}.
{ret} {fname}(void);
    //@ requires {pre};
    //@ ensures st({", ".intercalate (u.map BExp.print)});
"
  return out ++ "\n#endif\n"

/-! ## The test of the printed ghost -/

/-- A C program with the printed expressions as ordinary code. It reads lines
`call result seen low readSensor readRadar cut allowed`: the ghost before the
call and the value of `allowed`, from Lean. It calculates the two from the
printed expressions and compares. A line `reset` starts a new trace. -/
def checker (d : Design) : Except String String := do
  let cs ← d.contracts
  let init ← match cs with
    | (_, c) :: _ => pure c.init
    | [] => throw "no statement"
  let fs := names.take 5
  let assign (vals : List String) (pre : String) :=
    " ".intercalate ((fs.zip vals).map fun (f, v) => s!"{pre}{f} = {v};")
  let mut cases := ""
  for (f, fname, _) in functions do
    let u ← match update d.keep f with
      | some u => pure u
      | none => throw s!"no expression for the ghost after {fname}"
    cases := cases ++ s!"        else if (strcmp(name, \"{fname}\") == 0) \{
            allowed = {(preExp f).print};
            {assign (u.map BExp.print) "n_"}
        }
"
  return s!"// check_{d.name}.c: generated by Examples/LanderSteps/Gen.lean. Do not edit.
// The printed contracts of gen_{d.name}.h as ordinary C, to compare with Lean.
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

int main(void) \{
    bool {", ".intercalate fs};
    {assign init ""}
    char name[32];
    int r, e[5], e_allowed;
    long line = 0;
    while (scanf(\"%31s %d %d %d %d %d %d %d\", name, &r, &e[0], &e[1], &e[2], &e[3], &e[4], &e_allowed) == 8) \{
        line++;
        bool result = r != 0, allowed = true;
        bool {", ".intercalate (fs.map ("n_" ++ ·))};
        if (strcmp(name, \"reset\") == 0) \{ {assign init ""} continue; }
        if ({" || ".intercalate ((fs.zipIdx).map fun (f, i) => s!"{f} != (e[{i}] != 0)")}) \{
            printf(\"line %ld: the ghost is different\\n\", line);
            return 1;
        }
        if (0) \{}
{cases}        else \{ printf(\"line %ld: no function %s\\n\", line, name); return 1; }
        if (allowed != (e_allowed != 0)) \{
            printf(\"line %ld: allowed is different\\n\", line);
            return 1;
        }
        {assign (fs.map ("n_" ++ ·)) ""}
    }
    printf(\"ok: %ld lines\\n\", line);
    return 0;
}
"

def bit (b : Bool) : String := if b then "1" else "0"

/-- Random traces of calls, with the ghost of Lean before each call and the
value of `allowed`. -/
def traces (d : Design) (seed count : Nat) : String := Id.run do
  let mut gen := mkStdGen seed
  let mut out := ""
  for _ in [0:count] do
    out := out ++ "reset 0 0 0 0 0 0 0\n"
    let mut g : St := {}
    for _ in [0:40] do
      let (i, gen') := randNat gen 0 3
      let (r, gen'') := randNat gen' 0 1
      gen := gen''
      let (f, fname, returns) := functions.getD i (.wait_period, "wait_period", false)
      let result := returns && r == 1
      out := out ++ s!"{fname} {bit result} {" ".intercalate ((fields g).map bit)} {bit (allowed g f)}\n"
      g := St.after d.keep g f result
  return out

/-! ## The certificate -/

/-- The functions that VeriFast assumed: the `.requires` lines of the
manifest that are not of the library of VeriFast. The functions that it
proved: the `.provides` lines. -/
def readManifest (text : String) : List String × List String :=
  let name (line : String) : String :=
    (((line.splitOn "#").getD 1 "").splitOn " ").getD 0 ""
  let lines := text.splitOn "\n"
  let requires := lines.filter fun l => l.startsWith ".requires " && !l.startsWith ".requires CRT/"
  let provides := lines.filter (·.startsWith ".provides ")
  (requires.map name, provides.map name)

/-- The result line of VeriFast, if it is a success. -/
def readResult (text : String) : Except String String := do
  let json ← Lean.Json.parse text
  let result ← (← (← json.getArrVal? 3).getObjVal? "result").getArr?
  match result.toList with
  | [.str "success", .str msg] => return msg
  | _ => throw "VeriFast did not report success"

/-- The certificate of a design as Lean text. Each statement is the reading
of the precondition of its function. -/
def certificate (d : Design) (manifest result : String) : Except String String := do
  let cs ← d.contracts
  let msg ← readResult result
  let (assumed, proved) := readManifest manifest
  for (_, c) in cs do
    unless assumed.contains c.function do
      throw s!"{c.function} has a statement, and VeriFast did not use its contract"
  let externs := assumed.map fun f =>
    let atCall := (cs.filter (·.2.function == f)).map fun (k, _) => s!"Function.{KeyName.name k}"
    s!"    ⟨\"{f}\", [{", ".intercalate atCall}], []⟩"
  let entries := proved.map fun f => s!"⟨\"{f}\", [], []⟩"
  return s!"/-- From the manifest and the result of VeriFast for `{d.name}.c`. -/
def {d.name} : Cert FunctionPart.K where
  entry_proved := [{", ".intercalate entries}]
  extern_assumed := [
{",\n".intercalate externs}]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := \"VeriFast 26.10 on {d.name}.c with gen_{d.name}.h: {msg}\"
"

def certificates (parts : List (Design × String × String)) : Except String String := do
  let defs ← parts.mapM fun (d, m, r) => certificate d m r
  return "import Examples.LanderSteps.Architecture

/-! # The certificates of VeriFast

Generated by `Examples/LanderSteps/Gen.lean` from the manifest and the result
of VeriFast (`vf/verify.sh`). Do not edit. -/

open DarkCorners

namespace LanderSteps.Generated

open Architecture

" ++ "\n".intercalate defs ++ "\nend LanderSteps.Generated\n"

/-- The generator refuses a statement of the timing part. -/
def refusal : String :=
  match contract ↑Timing.waits_at_tick with
  | .error e => e
  | .ok _ => "not refused"

end LanderSteps.Gen

open LanderSteps.Gen in
def main (args : List String) : IO UInt32 := do
  let print (r : Except String String) : IO UInt32 :=
    match r with
    | .ok text => do IO.print text; return 0
    | .error e => do IO.eprintln e; return 1
  match args with
  | ["header", d] => print (do header (← Design.ofName d))
  | ["checker", d] => print (do checker (← Design.ofName d))
  | ["traces", d, seed, count] =>
    print (do return traces (← Design.ofName d) seed.toNat! count.toNat!)
  | ["certificate", lm, lj, fm, fj] => do
    let r ← [lm, lj, fm, fj].mapM IO.FS.readFile
    match r with
    | [lm, lj, fm, fj] => print (certificates [(latch, lm, lj), (filter, fm, fj)])
    | _ => return 1
  | ["refuse"] => do
    IO.println refusal
    return (if refusal.startsWith "refused" then 0 else 1)
  | _ => do
    IO.eprintln "usage: Gen.lean (header | checker) DESIGN | traces DESIGN SEED COUNT | certificate L.vfmanifest L.json F.vfmanifest F.json | refuse"
    return 1
