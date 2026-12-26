import Examples.LanderSteps.Adequacy

/-!
# The Lander with steps: the generator for VeriFast

This program writes, for each design:

- the header `vf/gen_latch.h`, `vf/gen_filter.h`: the contracts of the entry
  functions and of the driver functions, from the statements of the function
  part;
- the certificate `Generated.lean`, from the output of VeriFast;
- a test of the printed ghost: `vf/check_*.c` and traces for it.

    lake env lean --run Examples/LanderSteps/Gen.lean header latch
    lake env lean --run Examples/LanderSteps/Gen.lean checker latch
    lake env lean --run Examples/LanderSteps/Gen.lean traces latch 7 200
    lake env lean --run Examples/LanderSteps/Gen.lean certificate L.vfmanifest L.json F.vfmanifest F.json
    lake env lean --run Examples/LanderSteps/Gen.lean refuse

`vf/verify.sh` runs all of it.

## From a statement to a contract

The function part is an automaton on the events of the software (see
`Architecture.lean`): the ghosts are its state, and each statement is a
guard. A statement is `□ (called ∧ call = f → φ)`, or a conjunction of such
parts, with the ghost `Calls` or the ghost `Pass`. `φ` reads the field `st`
of `Calls`, or the fields `sensor`, `radar`, `cut` of `Pass`. `f` is a driver
function, or `finish` for the return of an entry function.

- The ghost `St` is the predicate `st`, with one argument for each field.
  The ghost `Pass` is the predicate `pass`, with one argument for each of
  its three fields.

A call of a driver function in C is two steps of a behavior: the call, and
the return with `result`.

- `requires` is the step of the call: `φ` is the precondition of `f`.
- `ensures` is the step of the return: the ghosts after the call of `f`
  (`St.call`, `Pass.next`) and then after its return with `result`
  (`St.ret`; the return does not change `Pass`).

An entry function is `init` or `step`. The platform calls it, and the
program returns from it with the action `finish`.

- `ensures` is the step of the return: the `φ` of `finish` is the
  postcondition of each entry function.
- `requires` of `init` has the first ghosts, and `module(…)`: the program
  owns its global variables, with their first values.
- `requires` of `step` has the ghosts after the return of the entry function
  before (`St.call`, `Pass.next` at `finish`). The caller establishes it: the
  platform calls `step` only after that return (`Tool.harness`). No C code
  calls `step`, so VeriFast checks no caller.
- `inv` is the invariant of the variables of the program. The header
  declares it, and the C file defines it. Each entry function gives it at its
  return, for the ghost `St` of the return. `step` has it at its call, for
  the same ghost. The definition is not trusted: with a definition that is
  false, VeriFast rejects `init`.

A definition of an entry function in the C file must repeat its contract.
VeriFast compares the two.

The header has no moment and no period. The generator refuses a statement
that reads a phenomenon other than the four wires of the channel.

No platform statement says what a driver function returns. That is a
statement about the drivers, in the domain knowledge of the software
(`Drivers.returns_sensor`, `Drivers.returns_low`).

**Sources.** The reading of a contract as a statement about the trace of the
calls is that of Penninckx, Jacobs and Piessens, "Sound, modular and
compositional verification of the input/output behavior of programs" (ESOP
2015), Theorem 1: each trace of a program with an accepted contract is
allowed by the contract, also for a run that does not end. **Differences:**
there the contract is a set of permissions in the precondition of `main`;
here it is a ghost state with an update in each postcondition. There the
language has one `main`; here the platform calls the entry functions, and
`Tool.harness` says how. So their theorem supports the reading of the driver
contracts, and it does not cover the entry functions.

## What is trusted

The printer is trusted: no proof connects the text of the header and the
Lean statements. Four things make the trust smaller:

- `update_correct`, `passUpdate_correct`: each printed postcondition is an
  expression (`BExp`) that Lean proves equal to `St.after` or `Pass.after`,
  for each ghost and each result;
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

/-- The names of the variables: the fields of `St`, then `result` (index 5),
then the three fields of `Pass`. -/
def names : List String :=
  ["seen", "low", "readSensor", "readRadar", "cut", "result",
   "calledSensor", "calledRadar", "calledCutoff"]

/-- An expression over the ghost fields and `result`. -/
inductive BExp where
  | lit (b : Bool)
  | var (i : Fin 9)
  | not (a : BExp)
  | and (a b : BExp)
  | or (a b : BExp)
  | imp (a b : BExp)
  deriving DecidableEq, Repr

def BExp.eval (env : Fin 9 → Bool) : BExp → Bool
  | .lit b => b
  | .var i => env i
  | .not a => !a.eval env
  | .and a b => a.eval env && b.eval env
  | .or a b => a.eval env || b.eval env
  | .imp a b => !a.eval env || b.eval env

/-- The expression in C, which is also the form of VeriFast. -/
def BExp.print : BExp → String
  | .lit b => if b then "true" else "false"
  | .var i => names.getD i "?"
  | .not a => s!"!{a.print}"
  | .and a b => s!"({a.print} && {b.print})"
  | .or a b => s!"({a.print} || {b.print})"
  | .imp a b => s!"(!{a.print} || {b.print})"

/-- The expression with other names for the variables. -/
def BExp.printWith (ns : List String) : BExp → String
  | .lit b => if b then "true" else "false"
  | .var i => ns.getD i "?"
  | .not a => s!"!{a.printWith ns}"
  | .and a b => s!"({a.printWith ns} && {b.printWith ns})"
  | .or a b => s!"({a.printWith ns} || {b.printWith ns})"
  | .imp a b => s!"(!{a.printWith ns} || {b.printWith ns})"

def BExp.usesResult : BExp → Bool
  | .lit _ => false
  | .var i => i == 5
  | .not a => a.usesResult
  | .and a b | .or a b | .imp a b => a.usesResult || b.usesResult

/-! ## The ghosts as Booleans -/

def env (g : St) (result : Bool) (p : Pass) : Fin 9 → Bool
  | 0 => g.seen | 1 => g.low | 2 => g.readSensor | 3 => g.readRadar | 4 => g.cut | 5 => result
  | 6 => p.sensor | 7 => p.radar | 8 => p.cut

def fields (g : St) : List Bool := [g.seen, g.low, g.readSensor, g.readRadar, g.cut]

def passFields (p : Pass) : List Bool := [p.sensor, p.radar, p.cut]

/-- A history `Pass` after the first state, with these three fields. -/
def passOf (x y z : Bool) : Pass := ⟨true, false, x, y, z⟩

/-- The ghost after a call of `f` and its return with `result`: the two
steps of one call in C. -/
def St.after (keep : Bool) (g : St) (f : Fn) (result : Bool) : St :=
  (g.call keep f).ret f result

/-- The actions of the software, and if they return a value: the return of
an entry function (`finish`), and the driver functions. -/
def functions : List (Fn × String × Bool) :=
  [(.finish, "finish", false), (.read_sensor, "read_sensor", true),
   (.below_40m, "below_40m", true), (.engine_cutoff, "engine_cutoff", false)]

/-- The driver functions: the functions of C with no body. -/
def drivers : List (Fn × String × Bool) := functions.filter (·.1 != .finish)

/-- The entry functions: the functions of C that the platform calls. The
first one is called at the first state. -/
def entries : List String := ["init", "step"]

/-- All values of the six Booleans. -/
def inputs : List (St × Bool) := do
  let a ← [false, true]; let b ← [false, true]; let c ← [false, true]
  let d ← [false, true]; let e ← [false, true]; let r ← [false, true]
  pure (⟨a, b, c, d, e⟩, r)

/-- The expressions that the generator tries for a field of the new ghost
`St`: a constant, a field of `St` or the result, and `or` or `and` of two of
them. -/
def candidates : List BExp :=
  let vars := (List.finRange 6).map fun i => BExp.var (i.castLE (by decide))
  [.lit false, .lit true] ++ vars ++
    (vars.flatMap fun a => vars.map fun b => BExp.or a b) ++
    (vars.flatMap fun a => vars.map fun b => BExp.and a b)

/-- The expression for the field `i` of the ghost after a call of `f`: the
first candidate with the same value as `St.after` for each input. -/
def synth (keep : Bool) (f : Fn) (i : Nat) : Option BExp :=
  candidates.find? fun e =>
    inputs.all fun (g, r) => e.eval (env g r {}) == (fields (St.after keep g f r)).getD i false

/-- The new ghost after a call of `f`, as five expressions. -/
def update (keep : Bool) (f : Fn) : Option (List BExp) :=
  (List.range 5).mapM (synth keep f)

/-- **The printed postconditions are the update of the ghost.** For each
design and each driver function, the generator finds five expressions, and
their values are the fields of `St.after`, for each ghost and each result.
The expressions do not read the fields of `Pass`. -/
theorem update_correct : ∀ keep : Bool, ∀ f ∈ functions,
    ∃ u, update keep f.1 = some u ∧
      ∀ a b c d e r x y z : Bool,
        u.map (·.eval (env ⟨a, b, c, d, e⟩ r (passOf x y z))) =
          fields (St.after keep ⟨a, b, c, d, e⟩ f.1 r) := by
  decide

/-- The history `Pass` after a call of `f`. -/
def Pass.after (p : Pass) (f : Fn) : Pass := Pass.next p f (!p.cbit)

/-- The new history `Pass` after a call of `f`, as three expressions. -/
def passUpdate : Fn → List BExp
  | .finish => [.lit false, .lit false, .lit false]
  | .read_sensor => [.lit true, .var 7, .var 8]
  | .below_40m => [.var 6, .lit true, .var 8]
  | .engine_cutoff => [.var 6, .var 7, .lit true]

/-- **The printed postconditions are the update of `Pass`.** -/
theorem passUpdate_correct : ∀ f ∈ functions, ∀ a b c d e r x y z : Bool,
    (passUpdate f.1).map (·.eval (env ⟨a, b, c, d, e⟩ r (passOf x y z))) =
      passFields (Pass.after (passOf x y z) f.1) := by
  decide

/-- **`Pass.after` is two steps of the ghost**: the step of the call, and
then the step of the return, which is no call. -/
theorem pass_after_is_two_steps (x y z : Bool) (f f' : Fn) :
    passFields (Pass.next (Pass.after (passOf x y z) f) f' (Pass.after (passOf x y z) f).cbit) =
      passFields (Pass.after (passOf x y z) f) := by
  cases x <;> cases y <;> cases z <;> cases f <;> rfl

/-- **`St.after` is two steps of the ghost of the statements**: the step of
the call, with no return, and then the step of the return, with no call. -/
theorem after_is_two_steps (keep : Bool) (g : St) (f f' : Fn) (r r' : Bool) :
    St.after keep g f r =
      St.step keep (St.step keep g true f false f r') false f' true f r :=
  rfl

/-! ## What a call needs: an ordinary function -/

/-- A call is allowed with the ghosts `g` and `p`. -/
def allowed (g : St) (p : Pass) : Fn → Bool
  | .engine_cutoff => g.seen && g.low && !p.cut
  | .finish => g.readSensor && g.readRadar && (!(g.seen && g.low) || g.cut)
  | .read_sensor => !p.sensor
  | .below_40m => !p.radar

/-- **The function part is true exactly when each call is allowed.** -/
theorem allowed_iff (keep : Bool) (t : Trace Architecture.Sig) :
    FunctionB keep t ∧ PassShort t ↔ ∀ n, (callsRun keep t n).called (t n cbit) = true →
      allowed (callsRun keep t n).st (passRun t n) (t n call) = true := by
  have ec : ∀ n b, (passRun t n).called b = (callsRun keep t n).called b := fun n b => by
    obtain ⟨h₁, h₂, -⟩ := passRun_eq t n
    rw [called_eq]
    simp only [Pass.called, Hist.called, h₁, h₂]
  constructor
  · intro ⟨h, ps⟩ n hn
    have r := ps n (by rw [ec]; exact hn)
    generalize hc : t n call = c at r ⊢
    cases c
    · have := h.pass n ⟨hn, hc⟩
      simp only [allowed]
      cases hs : (callsRun keep t n).st.seen <;> cases hl : (callsRun keep t n).st.low <;>
        simp_all
    · simpa [allowed, Pass.repeats] using r
    · simpa [allowed, Pass.repeats] using r
    · have := h.cutNeeds n ⟨hn, hc⟩
      simp only [Pass.repeats] at r
      simp [allowed, this.1, this.2, r]
  · intro h
    refine ⟨⟨fun n hc => ?_, fun n hc => ?_⟩, fun n hn => ?_⟩
    · have := h n hc.1
      rw [hc.2] at this
      simp only [allowed, Bool.and_eq_true] at this
      exact this.1
    · have := h n hc.1
      rw [hc.2] at this
      simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
      refine ⟨this.1.1, this.1.2, fun hsl => ?_⟩
      rcases this.2 with h' | h'
      · rw [hsl.1, hsl.2] at h'; exact Bool.noConfusion h'
      · exact h'
    · have := h n (by rw [← ec]; exact hn)
      generalize t n call = c at this ⊢
      cases c <;> simp_all [allowed, Pass.repeats]

/-- The precondition of each driver function, as an expression. -/
def preExp : Fn → BExp
  | .engine_cutoff => .and (.and (.var 0) (.var 1)) (.not (.var 8))
  | .finish => .and (.var 2) (.and (.var 3) (.imp (.and (.var 0) (.var 1)) (.var 4)))
  | .read_sensor => .not (.var 6)
  | .below_40m => .not (.var 7)

/-- **The printed preconditions are `allowed`.** -/
theorem pre_correct (f : Fn) : ∀ a b c d e r x y z : Bool,
    (preExp f).eval (env ⟨a, b, c, d, e⟩ r (passOf x y z)) =
      allowed ⟨a, b, c, d, e⟩ (passOf x y z) f := by
  cases f <;> decide

/-! ## From the statements -/

/-- A design: its name, if it keeps the reading, and its statements. -/
structure Design where
  name : String
  keep : Bool
  keys : List Function

def latch : Design :=
  ⟨"latch", true, [.latch_cut_needs_reading, .latch_pass_complete, .pass_short]⟩
def filter : Design :=
  ⟨"filter", false, [.filter_cut_needs_reading, .filter_pass_complete, .pass_short]⟩

def Design.ofName : String → Except String Design
  | "latch" => pure latch
  | "filter" => pure filter
  | n => throw s!"no design {n}: use latch or filter"

/-- The names of the ghost fields in the `IR`, in the order of `names`.
`result` is not a field. -/
def irFields : List String :=
  ["$ghosts.st.seen", "$ghosts.st.low", "$ghosts.st.readSensor", "$ghosts.st.readRadar",
   "$ghosts.st.cut", "", "$ghosts.sensor", "$ghosts.radar", "$ghosts.cut"]

/-- A condition on the ghost, from the `IR` of a statement. -/
partial def condition : IR → Except String BExp
  | .app "and" [a, b] => return .and (← condition a) (← condition b)
  | .app "=>" [a, b] => return .imp (← condition a) (← condition b)
  | .app "=" [a, b] => do
    let field := a.render
    match irFields.findIdx? (· == field) with
    | some i =>
      if h : i < 9 then
        match b.render with
        | "true" => return .var ⟨i, h⟩
        | "false" => return .not (.var ⟨i, h⟩)
        | v => throw s!"cannot print {v}"
      else throw "no such field"
    | none => throw s!"{field} is not a field of the ghost"
  | e => throw s!"cannot print {e.render}"

/-- The parts `called ∧ call = f → φ` of the body of a statement: for each
one, the function and the condition. -/
partial def parts (name : String) : IR → Except String (List (String × BExp))
  | .app "=>" [.app "and" [.app "=" [.app "called" [_, cb], _], .app "=" [c, f]], φ] => do
    unless c.render == "software.call" && cb.render == "software.cbit" do
      throw s!"{name}: not a statement about a call"
    return [(f.render, ← condition φ)]
  | .app "and" [a, b] => return (← parts name a) ++ (← parts name b)
  | _ => throw s!"{name}: not of the form □ (called ∧ call = f → φ)"

/-- What a statement gives for the header. -/
structure Contract where
  /-- For each function that the statement is about: what a call of it
  needs. -/
  pres : List (String × BExp)
  /-- The first ghost `St`, if the ghost of the statement is `Calls`. -/
  init : Option (List String)
  /-- The first ghost `Pass`, if the ghost of the statement is `Pass`. -/
  passInit : Option (List String)
  /-- The statement keeps the reading from one pass to the next. -/
  keep : Option Bool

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
          .app "LanderSteps.Architecture.Calls.next" (keep :: _), _],
        .app "always" [.app "as" [body, _]]] =>
      return ⟨← parts name body, some (init.map IR.render), none, some (keep.render == "true")⟩
    | .app "ghosted" [.app "ghost" [.app "mk" [_, _, x, y, z],
          .app "LanderSteps.Architecture.Pass.next" _, _],
        .app "always" [.app "as" [body, _]]] =>
      return ⟨← parts name body, none, some ([x, y, z].map IR.render), none⟩
    | _ => throw s!"{name}: not of the form □ (called ∧ call = f → φ) with the ghost Calls or Pass"
  | _ => throw s!"{name}: not a formal statement"

/-- The contracts of a design. For each function, the preconditions from the
`IR` together must have the value of `preExp`, for each ghost. -/
def Design.contracts (d : Design) : Except String (List (Function × Contract)) := do
  let cs ← d.keys.mapM fun k => do
    let c ← contract (KeyIn.lift k)
    unless c.keep.all (· == d.keep) do
      throw s!"{KeyName.name k}: the ghost is of the other design"
    for (f, _) in c.pres do
      unless functions.any (·.2.1 == f) do throw s!"{KeyName.name k}: no driver function {f}"
    return (k, c)
  let all : List Bool := [false, true]
  for (fn, fname, _) in functions do
    let pres := cs.flatMap fun (_, c) => (c.pres.filter (·.1 == fname)).map (·.2)
    let same := inputs.all fun (g, r) => all.all fun x => all.all fun y => all.all fun z =>
      pres.all (·.eval (env g r (passOf x y z))) == (preExp fn).eval (env g r (passOf x y z))
    unless same do
      throw s!"{fname}: the preconditions of the statements are not the expression of pre_correct"
  return cs

/-- The first ghosts of a design: `St`, then `Pass`. -/
def Design.inits (cs : List (Function × Contract)) : Except String (List String × List String) := do
  let st ← match cs.findSome? (·.2.init) with
    | some i => pure i
    | none => throw "no statement with the ghost Calls"
  let pass ← match cs.findSome? (·.2.passInit) with
    | some i => pure i
    | none => throw "no statement with the ghost Pass"
  return (st, pass)

/-! ## The header -/

def stArgs : String := ", ".intercalate ((names.take 5).map ("?" ++ ·))

def passArgs : String := ", ".intercalate ((names.drop 6).map ("?" ++ ·))

/-- The names of the fields of `St` at the return of the entry function
before: the arguments of the invariant in the precondition of `step`. -/
def lastNames : List String := (names.take 5).map (· ++ "0") ++ names.drop 5

def header (d : Design) : Except String String := do
  let cs ← d.contracts
  let (init, passInit) ← Design.inits cs
  let guard := s!"GEN_{d.name.toUpper}_H"
  let mut out := s!"// gen_{d.name}.h: the contracts of the entry functions and of the driver
// functions, for the {d.name} design.
// Generated by Examples/LanderSteps/Gen.lean from the statements of the
// function part. Do not edit.
#ifndef {guard}
#define {guard}

#include <stdbool.h>

// The ghost of the function part: St.
//@ predicate st(bool {", bool ".intercalate (names.take 5)});

// The calls of the present pass: Pass.
//@ predicate pass(bool {", bool ".intercalate (names.drop 6)});

// The invariant of the variables of the program, for a value of St. The C
// file has its definition.
//@ predicate inv(bool {", bool ".intercalate (names.take 5)};);
"
  for (f, fname, returns) in drivers do
    let u ← match update d.keep f with
      | some u => pure u
      | none => throw s!"no expression for the ghost after {fname}"
    if !returns && u.any BExp.usesResult then throw s!"{fname} returns no value"
    let mine := cs.filter fun (_, c) => c.pres.any (·.1 == fname)
    if mine.isEmpty && preExp f != .lit true then
      throw s!"{fname} has a precondition and no statement"
    let ghosts := s!"st({stArgs}) &*& pass({passArgs})"
    let pre := if mine.isEmpty then ghosts else s!"{ghosts} &*& {(preExp f).print}"
    let from_ := if mine.isEmpty then "" else
      " Step of the call: " ++
        ", ".intercalate (mine.map fun (k, _) => s!"Function.{KeyName.name k}") ++ "."
    let ret := if returns then "bool" else "void"
    out := out ++ s!"
//{from_} Step of the return: St.call, St.ret and Pass.next at {fname}.
{ret} {fname}(void);
    //@ requires {pre};
    //@ ensures st({", ".intercalate (u.map BExp.print)}) &*& pass({", ".intercalate ((passUpdate f).map BExp.print)});
"
  -- The entry functions. The return of an entry function is the action `finish`.
  let u ← match update d.keep .finish with
    | some u => pure u
    | none => throw "no expression for the ghost after the return of an entry function"
  if u.any BExp.usesResult then throw "the return of an entry function has no value"
  let mine := cs.filter fun (_, c) => c.pres.any (·.1 == "finish")
  if mine.isEmpty && preExp .finish != .lit true then
    throw "the return of an entry function has a precondition and no statement"
  let from_ := ", ".intercalate (mine.map fun (k, _) => s!"Function.{KeyName.name k}")
  let post := s!"st({stArgs}) &*& pass(_, _, _) &*& inv({", ".intercalate (names.take 5)}) &*& {(preExp .finish).print}"
  let last := ", ".intercalate ((names.take 5).map ("?" ++ · ++ "0"))
  out := out ++ s!"
// The platform calls init one time, at the first state, with the first
// ghosts and the global variables of the program. (Tool.harness)
// Step of the return: {from_}.
void init(void);
    //@ requires st({", ".intercalate init}) &*& pass({", ".intercalate passInit}) &*& module({d.name}, true);
    //@ ensures {post};

// The platform calls step again and again, each call after the return of the
// call before. (Tool.harness) The ghosts at the call are those after the
// return before: St.call and Pass.next at finish.
// Step of the return: {from_}.
void step(void);
    //@ requires inv({last}) &*& st({", ".intercalate (u.map (BExp.printWith lastNames))}) &*& pass({", ".intercalate ((passUpdate .finish).map BExp.print)});
    //@ ensures {post};
"
  return out ++ "\n#endif\n"

/-! ## The test of the printed ghost -/

/-- A C program with the printed expressions as ordinary code. It reads lines
`call result seen low readSensor readRadar cut calledSensor calledRadar
calledCutoff allowed`: the ghosts before the call and the value of `allowed`,
from Lean. It calculates the two from the printed expressions and compares. A
line `reset` starts a new trace. -/
def checker (d : Design) : Except String String := do
  let cs ← d.contracts
  let (init, passInit) ← Design.inits cs
  let fs := names.take 5 ++ names.drop 6
  let assign (vals : List String) (pre : String) :=
    " ".intercalate ((fs.zip vals).map fun (f, v) => s!"{pre}{f} = {v};")
  let mut cases := ""
  for (f, fname, _) in functions do
    let u ← match update d.keep f with
      | some u => pure u
      | none => throw s!"no expression for the ghost after {fname}"
    cases := cases ++ s!"        else if (strcmp(name, \"{fname}\") == 0) \{
            allowed = {(preExp f).print};
            {assign ((u ++ passUpdate f).map BExp.print) "n_"}
        }
"
  return s!"// check_{d.name}.c: generated by Examples/LanderSteps/Gen.lean. Do not edit.
// The printed contracts of gen_{d.name}.h as ordinary C, to compare with Lean.
#include <stdbool.h>
#include <stdio.h>
#include <string.h>

int main(void) \{
    bool {", ".intercalate fs};
    {assign (init ++ passInit) ""}
    char name[32];
    int r, e[8], e_allowed;
    long line = 0;
    while (scanf(\"%31s %d %d %d %d %d %d %d %d %d %d\", name, &r, &e[0], &e[1], &e[2], &e[3], &e[4], &e[5], &e[6], &e[7], &e_allowed) == 11) \{
        line++;
        bool result = r != 0, allowed = true;
        bool {", ".intercalate (fs.map ("n_" ++ ·))};
        if (strcmp(name, \"reset\") == 0) \{ {assign (init ++ passInit) ""} continue; }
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

/-- Random traces of calls, with the ghosts of Lean before each call and the
value of `allowed`. -/
def traces (d : Design) (seed count : Nat) : String := Id.run do
  let mut gen := mkStdGen seed
  let mut out := ""
  for _ in [0:count] do
    out := out ++ "reset 0 0 0 0 0 0 0 0 0 0\n"
    let mut g : St := {}
    -- The history after the first state: a call is a step, so it is not at the first state.
    let mut p : Pass := passOf false false false
    for _ in [0:40] do
      let (i, gen') := randNat gen 0 3
      let (r, gen'') := randNat gen' 0 1
      gen := gen''
      let (f, fname, returns) := functions.getD i (.finish, "finish", false)
      let result := returns && r == 1
      out := out ++ s!"{fname} {bit result} {" ".intercalate ((fields g ++ passFields p).map bit)} {bit (allowed g p f)}\n"
      g := St.after d.keep g f result
      p := Pass.after p f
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

/-- The certificate of a design as Lean text. A statement about a call of a
driver function is the reading of the precondition of the function. A
statement about the return of an entry function is the reading of the
postcondition of each entry function. -/
def certificate (d : Design) (manifest result : String) : Except String String := do
  let cs ← d.contracts
  let msg ← readResult result
  let (assumed, proved) := readManifest manifest
  for e in entries do
    unless proved.contains e do throw s!"VeriFast did not prove the entry function {e}"
  for e in proved do
    unless entries.contains e do throw s!"{e} is not an entry function of the header"
  for (_, c) in cs do
    for (f, _) in c.pres do
      unless f == "finish" || assumed.contains f do
        throw s!"{f} has a statement, and VeriFast did not use its contract"
  let externs := assumed.map fun f =>
    let atCall := (cs.filter fun (_, c) => c.pres.any (·.1 == f)).map
      fun (k, _) => s!"Function.{KeyName.name k}"
    s!"    ⟨\"{f}\", [{", ".intercalate atCall}], []⟩"
  let atReturn := (cs.filter fun (_, c) => c.pres.any (·.1 == "finish")).map
    fun (k, _) => s!"Function.{KeyName.name k}"
  let entries := proved.map fun f => s!"⟨\"{f}\", [], [{", ".intercalate atReturn}]⟩"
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
  match contract ↑Timing.passes_recur with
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
