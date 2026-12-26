import DarkCorners.Problems
import DarkCorners.Trace

/-!
# hello_world: the system level

A computer writes "hi" on a terminal. The requirement is about the terminal.
The computer cannot read the terminal: it sees only the result of each call
of `putchar`.

The development starts from one problem, `endToEnd`: the terminal and
`putchar` (W), and what the terminal shows (R). The machine is the computer.
Its specification is the calls that the computer makes (`calls`). This level
does not say what is inside the computer.

This file has the definitions that a reviewer must read: the phenomena, the
statements, and the problem. It has no proofs.

The statements are in tables, one table for each subject: the terminal, the
calls, what the terminal shows. The key of a statement is its identity and
its name. The table of the system level is the join of these tables
(`ctx.stmts`). A problem holds keys.
-/

open DarkCorners

namespace HelloWorld

/-! ## Phenomena -/

/-- The domains. A domain controls its phenomena. -/
inductive Dom where
  /-- The terminal, with the library function `putchar`. -/
  | console
  /-- The computer. -/
  | computer
  deriving DecidableEq, Repr, Fintype

inductive ConsolePhen where
  | terminal
  | ok
  deriving DecidableEq, Repr, Fintype

inductive ComputerPhen where
  | req
  deriving DecidableEq, Repr, Fintype

/-- The phenomena that the console controls. -/
abbrev consoleSig : Signature where
  Phenomenon := ConsolePhen
  phenomenonName := KeyName.name
  denotation
    | .terminal => List Char
    | .ok => Bool
  designation
    | .terminal => ⟨"the characters that the terminal shows; the computer cannot read them"⟩
    | .ok => ⟨"the result of the previous call of putchar, as the caller gets it"⟩

/-- The phenomena that the computer controls.

`req` is an event: `some c` means that the computer calls `putchar(c)` at
this instant. `ok` at the next instant is the result of that call. -/
abbrev computerSig : Signature where
  Phenomenon := ComputerPhen
  phenomenonName := KeyName.name
  denotation
    | .req => Option Char
  designation
    | .req => ⟨"the character that the computer gives to putchar at this instant, if there is a call"⟩

/-- The context diagram. Each interface gives the domains that it connects
and the phenomena that they share.

    console ──req, ok── computer

The terminal is in no interface: only the console sees it. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain
    | .console => consoleSig
    | .computer => computerSig
  interfaces := [
    { domains := {.console, .computer}, phenomena := {⟨.computer, .req⟩, ⟨.console, .ok⟩} }]

/-- The signature of the system level: calculated from the domains. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev terminal : Phen := ⟨.console, .terminal⟩
@[match_pattern] abbrev ok : Phen := ⟨.console, .ok⟩
@[match_pattern] abbrev req : Phen := ⟨.computer, .req⟩

/-! # The statements

Each statement has a key, a text and a formula. In a formula, `□` is
"always", `◇` is "at some instant", and `○` is "at the next instant". -/

/-! ## W: the terminal and `putchar` -/

def startsEmpty : Ltl Sig := atom% fun s =>
  s terminal = []

/-- If there is no call, the terminal does not change. -/
def idleKeeps : Ltl Sig := action% fun s s' =>
  s req = none → s' terminal = s terminal

/-- A call of `putchar(c)` succeeds and adds `c` to the terminal, or it fails
and the terminal does not change. -/
def putchar : Ltl Sig := action% fun s s' =>
  ∀ c, s req = some c →
    (s' ok = true ∧ s' terminal = s terminal ++ [c]) ∨
    (s' ok = false ∧ s' terminal = s terminal)

/-- info: (=> (= computer.req none) (= console.terminal' console.terminal)) -/
#guard_msgs in #export idleKeeps

/-- The terminal and `putchar`. -/
inductive Terminal where
  | stdout
  deriving DecidableEq, Repr

def Terminal.stmt : Table Terminal (Stmt Sig (Ltl Sig))
  | .stdout => .formal
      "The terminal starts empty. A call of putchar(c) adds c to the terminal and succeeds, or it fails and the terminal does not change. Without a call, the terminal does not change."
      (.and startsEmpty (□ .and idleKeeps putchar))

/-! ## S: the calls that the computer makes -/

/-- The calls that the computer makes. -/
inductive Calls where
  | writes_h
  | then_i
  | then_stops
  deriving DecidableEq, Repr

def Calls.stmt : Table Calls (Stmt Sig (Ltl Sig))
  | .writes_h => .formal "At the first instant, the computer calls putchar('h')."
      (atom% fun s => s req = some 'h')
  | .then_i => .formal "At the second instant, the computer calls putchar('i')."
      (○ atom% fun s => s req = some 'i')
  | .then_stops => .formal "From the third instant, the computer makes no call."
      (○ ○ □ atom% fun s => s req = none)

/-! ## R: what the terminal shows -/

/-- What the terminal shows. The second requirement has a condition: if the
output works, the terminal shows "hi". Without the condition the requirement
is false, because a call of `putchar` can fail. -/
inductive Shown where
  | subseq_of_hi
  | shows_hi
  deriving DecidableEq, Repr

def Shown.stmt : Table Shown (Stmt Sig (Ltl Sig))
  | .subseq_of_hi => .formal "The terminal always shows a part of \"hi\"."
      (□ atom% fun s =>
        s terminal = [] ∨ s terminal = ['h'] ∨ s terminal = ['i'] ∨ s terminal = ['h', 'i'])
  | .shows_hi => .formal
      "If each call of putchar succeeds, then from some instant the terminal shows \"hi\"."
      (.implies (□ action% fun s s' => s req ≠ none → s' ok = true)
                (◇ □ atom% fun s => s terminal = ['h', 'i']))

/-! # The context of the system level -/

/-- The context diagram, and the table of all statements: the join of the
tables of each subject. The keys are the sum of the keys of each subject. -/
abbrev ctx : Context Ltl where
  diagram := diagram
  K := Terminal ⊕ Calls ⊕ Shown
  stmts := Terminal.stmt ⊕ₜ Calls.stmt ⊕ₜ Shown.stmt
  deceq := KeyEq.dec

/-! # The problem -/

/-- The machine of the problem: the computer. -/
abbrev computerMachine : Finset Dom := {.computer}

/-- The classes that the context gives for the computer. -/
example : diagram.classOf computerMachine = fun
    | terminal => .eh
    | ok => .ev
    | req => .sv := by
  decide

/-- The problem: the terminal (`W`), and what the terminal shows (`R`). The
machine is the computer. -/
def endToEnd : Problem ctx where
  name := "hello_world"
  machine := computerMachine
  W := {↑Terminal.stdout}
  R := {↑Shown.subseq_of_hi, ↑Shown.shows_hi}

/-- The specification of `endToEnd`: the calls that the computer makes. -/
def calls : Solution ctx.K where
  name := "hello_world"
  S := {↑Calls.writes_h, ↑Calls.then_i, ↑Calls.then_stops}

end HelloWorld
