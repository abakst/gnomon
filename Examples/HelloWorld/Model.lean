import DarkCorners.Problems
import DarkCorners.Trace

/-!
# hello_world: the model

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal. The program cannot read the terminal: it
sees only the result of each call.

The development has two levels:

- `system`: the terminal and `putchar` (W), the calls that the program makes
  (S), and what the terminal shows (R).
- `program`: the platform that runs the program (W), the statements of the
  program (S), and the calls that the program makes (R). Its R is the S of
  `system`.

This file has the definitions that a reviewer must read: the phenomena, the
statements of each level, and the two problems. It has no proofs.
-/

namespace HelloWorld

/-! ## Phenomena -/

inductive Phen where
  | terminal
  | ok
  | req
  | pc
  deriving DecidableEq, Repr

instance : Fintype Phen :=
  ⟨{.terminal, .ok, .req, .pc}, by intro p; cases p <;> decide⟩

abbrev Val : Phen → Type
  | .terminal => List Char
  | .ok => Bool
  | .req => Option Char
  | .pc => Nat

/-- `req` is an event: `some c` means that the program calls `putchar(c)` at
this instant. `ok` at the next instant is the result of that call. -/
abbrev Sig : Signature where
  Phenomenon := Phen
  phenomenonName := fun p => reprStr p
  denotation := Val
  designation
    | .terminal => ⟨"the characters that the terminal shows; the program cannot read them"⟩
    | .ok => ⟨"the result of the previous call of putchar, as the program gets it"⟩
    | .req => ⟨"the character that the program gives to putchar at this instant, if there is a call"⟩
    | .pc => ⟨"the program counter"⟩

/-- The justification of each entry of this example is a text. -/
abbrev J : _root_.Justification (Statement Sig (Ltl Sig)) := fun _ => String

/-- An entry of a problem that is a formula. -/
def stmt (name : String) (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨name, text, .atom (.formal φ)⟩

/-! # Level 1: the system -/

/-! ## W: the terminal and `putchar` -/

def startsEmpty : Action Sig := atom% fun s =>
  s .terminal = []

/-- If there is no call, the terminal does not change. -/
def idleKeeps : Action Sig := action% fun s s' =>
  s .req = none → s' .terminal = s .terminal

/-- A call of `putchar(c)` succeeds and adds `c` to the terminal, or it fails
and the terminal does not change. -/
def putchar : Action Sig := action% fun s s' =>
  ∀ c, s .req = some c →
    (s' .ok = true ∧ s' .terminal = s .terminal ++ [c]) ∨
    (s' .ok = false ∧ s' .terminal = s .terminal)

/-- info: (=> (= req none) (= terminal' terminal)) -/
#guard_msgs in #export idleKeeps

def stdout : Ltl Sig :=
  .and (.action startsEmpty)
       (.always (.and (.action idleKeeps)
                      (.action putchar)))

/-! ## S: the calls that the program makes -/

def writesH : Ltl Sig :=
  .action (atom% fun s => s .req = some 'h')

def thenI : Ltl Sig :=
  .next (.action (atom% fun s => s .req = some 'i'))

def thenStops : Ltl Sig :=
  .next (.next (.always (.action (atom% fun s => s .req = none))))

/-! ## R: what the terminal shows -/

/-- The terminal always shows a part of "hi". -/
def subseqOfHi : Ltl Sig :=
  .always (.action (atom% fun s =>
    s .terminal = [] ∨ s .terminal = ['h'] ∨ s .terminal = ['i'] ∨ s .terminal = ['h', 'i']))

/-- Each call of `putchar` succeeds. -/
def outputWorks : Ltl Sig :=
  .always (.action (action% fun s s' => s .req ≠ none → s' .ok = true))

/-- From some instant, the terminal shows "hi". -/
def showsHi : Ltl Sig :=
  .eventually (.always (.action (atom% fun s => s .terminal = ['h', 'i'])))

/-! ## The problem -/

/-- At this level the machine is the program together with its platform. The
program counter is inside the machine. -/
def systemClass : Phen → Class
  | .terminal => .eh
  | .ok => .ev
  | .req => .sv
  | .pc => .sh

def writesHStmt : Stmt Sig (Ltl Sig) :=
  stmt "writes_h" writesH "At the first instant, the program calls putchar('h')."

def thenIStmt : Stmt Sig (Ltl Sig) :=
  stmt "then_i" thenI "At the second instant, the program calls putchar('i')."

def thenStopsStmt : Stmt Sig (Ltl Sig) :=
  stmt "then_stops" thenStops "From the third instant, the program makes no call."

/-- The second requirement has a condition: if the output works, the terminal
shows "hi". Without the condition the requirement is false, because a call of
`putchar` can fail. -/
def system : Problem Sig (Ltl Sig) J where
  W := [
    ⟨stmt "stdout" stdout
       "The terminal starts empty. A call of putchar(c) adds c to the terminal and succeeds, or it fails and the terminal does not change. Without a call, the terminal does not change.",
     "The contract of putchar (C99 7.19.7.9), for a terminal that only this program writes to."⟩]
  S := [
    ⟨writesHStmt, "The message starts with 'h'."⟩,
    ⟨thenIStmt, "The message continues with 'i'."⟩,
    ⟨thenStopsStmt, "The message has no more characters."⟩]
  R := [
    ⟨stmt "subseq_of_hi" subseqOfHi
       "The terminal always shows a part of \"hi\".",
     "The program must not show a character that is not in the message."⟩,
    ⟨stmt "shows_hi" (.implies outputWorks showsHi)
       "If each call of putchar succeeds, then from some instant the terminal shows \"hi\".",
     "The purpose of the program. The condition is necessary because the program cannot make a call succeed."⟩]
  phenomenonClass := systemClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

/-! # Level 2: the program -/

/-! ## W: the platform -/

/-- The platform starts the program at statement 0. -/
def startsAtZero : Action Sig := atom% fun s =>
  s .pc = 0

/-- The platform executes one statement at each instant, in order. -/
def advances : Action Sig := action% fun s s' =>
  s' .pc = s .pc + 1

def platform : Ltl Sig :=
  .and (.action startsAtZero) (.always (.action advances))

/-! ## S: the statements of the program -/

/-- Statement 0 is `putchar('h')`. -/
def statement0 : Ltl Sig :=
  .always (.action (atom% fun s => s .pc = 0 → s .req = some 'h'))

/-- Statement 1 is `putchar('i')`. -/
def statement1 : Ltl Sig :=
  .always (.action (atom% fun s => s .pc = 1 → s .req = some 'i'))

/-- After statement 1, the program makes no call. -/
def noMoreCalls : Ltl Sig :=
  .always (.action (atom% fun s => 2 ≤ s .pc → s .req = none))

/-! ## The problem -/

/-- At this level the machine is the program only. The platform is in the
environment: it controls the program counter, and the program reads it. -/
def programClass : Phen → Class
  | .terminal => .eh
  | .ok => .ev
  | .req => .sv
  | .pc => .ev

/-- The requirements of this problem are the specifications of `system`. -/
def program : Problem Sig (Ltl Sig) J where
  W := [
    ⟨stmt "platform" platform
       "The program counter starts at 0 and increases by 1 at each instant.",
     "The program has no branch and no loop, and each statement takes one instant."⟩]
  S := [
    ⟨stmt "statement_0" statement0 "When the program counter is 0, the program calls putchar('h').",
     "main, line 1: putchar('h');"⟩,
    ⟨stmt "statement_1" statement1 "When the program counter is 1, the program calls putchar('i').",
     "main, line 2: putchar('i');"⟩,
    ⟨stmt "no_more_calls" noMoreCalls "When the program counter is 2 or more, the program makes no call.",
     "main, line 3: return 0;"⟩]
  R := [
    ⟨writesHStmt, "Specification of the system."⟩,
    ⟨thenIStmt, "Specification of the system."⟩,
    ⟨thenStopsStmt, "Specification of the system."⟩]
  phenomenonClass := programClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

end HelloWorld
