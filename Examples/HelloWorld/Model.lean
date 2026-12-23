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
(`stmts`). A problem holds keys.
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
  deriving DecidableEq, Repr

instance : Fintype Dom :=
  ⟨{.console, .computer}, by intro d; cases d <;> decide⟩

instance : KeyName Dom := .ofRepr

inductive ConsolePhen where
  | terminal
  | ok
  deriving DecidableEq, Repr

inductive ComputerPhen where
  | req
  deriving DecidableEq, Repr

instance : Fintype ConsolePhen := ⟨{.terminal, .ok}, by intro p; cases p <;> decide⟩
instance : Fintype ComputerPhen := ⟨{.req}, by intro p; cases p; decide⟩

/-- The phenomena that a domain controls. -/
abbrev PhenOf : Dom → Type
  | .console => ConsolePhen
  | .computer => ComputerPhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .console => inferInstanceAs (Fintype ConsolePhen)
  | .computer => inferInstanceAs (Fintype ComputerPhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .console => inferInstanceAs (DecidableEq ConsolePhen)
  | .computer => inferInstanceAs (DecidableEq ComputerPhen)

abbrev Val : (d : Dom) → PhenOf d → Type
  | .console, .terminal => List Char
  | .console, .ok => Bool
  | .computer, .req => Option Char

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .console, .terminal => inferInstanceAs (Nonempty (List Char))
  | .console, .ok => inferInstanceAs (Nonempty Bool)
  | .computer, .req => inferInstanceAs (Nonempty (Option Char))

def phenName : (d : Dom) → PhenOf d → String
  | .console, .terminal => "terminal"
  | .console, .ok => "ok"
  | .computer, .req => "req"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .console, .terminal => ⟨"the characters that the terminal shows; the computer cannot read them"⟩
  | .console, .ok => ⟨"the result of the previous call of putchar, as the caller gets it"⟩
  | .computer, .req => ⟨"the character that the computer gives to putchar at this instant, if there is a call"⟩

/-- The signature of each domain. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := Val d
    designation := phenDesignation d }

/-- The context diagram. Each interface gives the domains that it connects
and the phenomena that they share.

    console ──req, ok── computer

The terminal is in no interface: only the console sees it. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.console, .computer}, phenomena := {⟨.computer, .req⟩, ⟨.console, .ok⟩} }]

/-- The signature of the system level: calculated from the domains.

`req` is an event: `some c` means that the computer calls `putchar(c)` at
this instant. `ok` at the next instant is the result of that call. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev terminal : Phen := ⟨.console, .terminal⟩
@[match_pattern] abbrev ok : Phen := ⟨.console, .ok⟩
@[match_pattern] abbrev req : Phen := ⟨.computer, .req⟩

/-- A statement that is a formula. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨text, .atom (.formal φ)⟩

/-! # The computer: the terminal and the calls -/

/-! ## W: the terminal and `putchar` -/

def startsEmpty : Action Sig := atom% fun s =>
  s terminal = []

/-- If there is no call, the terminal does not change. -/
def idleKeeps : Action Sig := action% fun s s' =>
  s req = none → s' terminal = s terminal

/-- A call of `putchar(c)` succeeds and adds `c` to the terminal, or it fails
and the terminal does not change. -/
def putchar : Action Sig := action% fun s s' =>
  ∀ c, s req = some c →
    (s' ok = true ∧ s' terminal = s terminal ++ [c]) ∨
    (s' ok = false ∧ s' terminal = s terminal)

/-- info: (=> (= computer.req none) (= console.terminal' console.terminal)) -/
#guard_msgs in #export idleKeeps

def stdout : Ltl Sig :=
  .and (.action startsEmpty)
       (.always (.and (.action idleKeeps)
                      (.action putchar)))

/-! ## S: the calls that the computer makes -/

def writesH : Ltl Sig :=
  .action (atom% fun s => s req = some 'h')

def thenI : Ltl Sig :=
  .next (.action (atom% fun s => s req = some 'i'))

def thenStops : Ltl Sig :=
  .next (.next (.always (.action (atom% fun s => s req = none))))

/-! ## R: what the terminal shows -/

/-- The terminal always shows a part of "hi". -/
def subseqOfHi : Ltl Sig :=
  .always (.action (atom% fun s =>
    s terminal = [] ∨ s terminal = ['h'] ∨ s terminal = ['i'] ∨ s terminal = ['h', 'i']))

/-- Each call of `putchar` succeeds. -/
def outputWorks : Ltl Sig :=
  .always (.action (action% fun s s' => s req ≠ none → s' ok = true))

/-- From some instant, the terminal shows "hi". -/
def showsHi : Ltl Sig :=
  .eventually (.always (.action (atom% fun s => s terminal = ['h', 'i'])))

/-! ## The statements -/

/-- The terminal and `putchar`. -/
inductive Terminal where
  | stdout
  deriving DecidableEq, Repr

instance : KeyName Terminal := .ofRepr

def Terminal.stmt : Table Terminal (Stmt Sig (Ltl Sig))
  | .stdout => HelloWorld.stmt HelloWorld.stdout
      "The terminal starts empty. A call of putchar(c) adds c to the terminal and succeeds, or it fails and the terminal does not change. Without a call, the terminal does not change."

/-- The calls that the computer makes. -/
inductive Calls where
  | writes_h
  | then_i
  | then_stops
  deriving DecidableEq, Repr

instance : KeyName Calls := .ofRepr

def Calls.stmt : Table Calls (Stmt Sig (Ltl Sig))
  | .writes_h => HelloWorld.stmt writesH "At the first instant, the computer calls putchar('h')."
  | .then_i => HelloWorld.stmt thenI "At the second instant, the computer calls putchar('i')."
  | .then_stops => HelloWorld.stmt thenStops "From the third instant, the computer makes no call."

/-- What the terminal shows. The second requirement has a condition: if the
output works, the terminal shows "hi". Without the condition the requirement
is false, because a call of `putchar` can fail. -/
inductive Shown where
  | subseq_of_hi
  | shows_hi
  deriving DecidableEq, Repr

instance : KeyName Shown := .ofRepr

def Shown.stmt : Table Shown (Stmt Sig (Ltl Sig))
  | .subseq_of_hi => HelloWorld.stmt subseqOfHi "The terminal always shows a part of \"hi\"."
  | .shows_hi => HelloWorld.stmt (.implies outputWorks showsHi)
      "If each call of putchar succeeds, then from some instant the terminal shows \"hi\"."

/-! # The table of the system level -/

/-- The keys of all statements: the sum of the keys of each subject. -/
abbrev K : Type := Terminal ⊕ Calls ⊕ Shown

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

/-- The table of the system level: the join of the tables of each subject. -/
abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  Terminal.stmt ⊕ₜ Calls.stmt ⊕ₜ Shown.stmt

/-- The context of the system level: the context diagram and the table. -/
abbrev ctx : Context Ltl where
  diagram := diagram
  K := K
  stmts := stmts

/-! # The problem -/

/-- The machine of the problem: the computer. -/
abbrev computerMachine : Finset Dom := {.computer}

/-- The classes that the context gives for the computer. -/
def computerClass : Phen → Class
  | terminal => .eh
  | ok => .ev
  | req => .sv

theorem computerClass_eq : diagram.classOf computerMachine = computerClass := by
  decide

/-- The problem: the terminal (`W`), and what the terminal shows (`R`). The
machine is the computer. -/
def endToEnd : Problem ctx where
  name := "hello_world"
  machine := computerMachine
  W := {↑Terminal.stdout}
  R := {↑Shown.subseq_of_hi, ↑Shown.shows_hi}

/-- The specification of `endToEnd`: the calls that the computer makes. -/
def calls : Solution K where
  name := "hello_world"
  S := {↑Calls.writes_h, ↑Calls.then_i, ↑Calls.then_stops}

end HelloWorld
