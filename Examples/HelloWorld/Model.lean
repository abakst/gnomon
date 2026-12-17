import DarkCorners.Problems
import DarkCorners.Trace
import DarkCorners.ContractVerifier

/-!
# hello_world: the model

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal. The program cannot read the terminal: it
sees only the result of each call.

The development has three levels:

- `system`: the terminal and `putchar` (W), the calls that the program makes
  (S), and what the terminal shows (R).
- `program`: the platform that runs the program (W), the statements of the
  program (S), and the calls that the program makes (R). Its R is the S of
  `system`.
- `code`: what the verifier assumed (W), the file `hello.c` (S), and the
  statements of the program (R). Its R is the S of `program`. The evidence for
  this level is the certificate of the verifier, not a proof in Lean.

This file has the definitions that a reviewer must read: the phenomena, the
statements, the three problems, and the certificate. It has no proofs.

The statements are in tables, one table for each subject: the terminal, the
calls, what the terminal shows, the platform, the program, the tool, the
code. The key of a statement is its identity and its name. The table of the
development is the join of these tables (`stmts`). A problem and a
certificate hold keys.
-/

open DarkCorners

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
  phenomenonName
    | .terminal => "terminal"
    | .ok => "ok"
    | .req => "req"
    | .pc => "pc"
  denotation := Val
  designation
    | .terminal => ⟨"the characters that the terminal shows; the program cannot read them"⟩
    | .ok => ⟨"the result of the previous call of putchar, as the program gets it"⟩
    | .req => ⟨"the character that the program gives to putchar at this instant, if there is a call"⟩
    | .pc => ⟨"the program counter"⟩

/-- A statement that is a formula. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨text, .atom (.formal φ)⟩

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

/-! ## The statements -/

/-- The terminal and `putchar`. -/
inductive Terminal where
  | stdout
  deriving DecidableEq, Repr

instance : KeyName Terminal := .ofRepr

def Terminal.stmt : Table Terminal (Stmt Sig (Ltl Sig))
  | .stdout => HelloWorld.stmt HelloWorld.stdout
      "The terminal starts empty. A call of putchar(c) adds c to the terminal and succeeds, or it fails and the terminal does not change. Without a call, the terminal does not change."

/-- The calls that the program makes. -/
inductive Calls where
  | writes_h
  | then_i
  | then_stops
  deriving DecidableEq, Repr

instance : KeyName Calls := .ofRepr

def Calls.stmt : Table Calls (Stmt Sig (Ltl Sig))
  | .writes_h => HelloWorld.stmt writesH "At the first instant, the program calls putchar('h')."
  | .then_i => HelloWorld.stmt thenI "At the second instant, the program calls putchar('i')."
  | .then_stops => HelloWorld.stmt thenStops "From the third instant, the program makes no call."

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

/-- At this level the machine is the program together with its platform. The
program counter is inside the machine. -/
def systemClass : Phen → Class
  | .terminal => .eh
  | .ok => .ev
  | .req => .sv
  | .pc => .sh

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

/-! ## The statements -/

/-- The platform. -/
inductive Platform where
  | starts_at_zero
  | advances
  deriving DecidableEq, Repr

instance : KeyName Platform := .ofRepr

def Platform.stmt : Table Platform (Stmt Sig (Ltl Sig))
  | .starts_at_zero => HelloWorld.stmt (.action startsAtZero) "The program counter starts at 0."
  | .advances => HelloWorld.stmt (.always (.action HelloWorld.advances))
      "The program counter increases by 1 at each instant."

/-- The statements of the program. -/
inductive Steps where
  | statement_0
  | statement_1
  | no_more_calls
  deriving DecidableEq, Repr

instance : KeyName Steps := .ofRepr

def Steps.stmt : Table Steps (Stmt Sig (Ltl Sig))
  | .statement_0 => HelloWorld.stmt statement0
      "When the program counter is 0, the program calls putchar('h')."
  | .statement_1 => HelloWorld.stmt statement1
      "When the program counter is 1, the program calls putchar('i')."
  | .no_more_calls => HelloWorld.stmt noMoreCalls
      "When the program counter is 2 or more, the program makes no call."

/-! # Level 3: the code -/

/-! ## The statements -/

/-- What connects the model to the tool. The two statements are informal. -/
inductive Tool where
  /-- It connects the model to the input of the tool. -/
  | harness
  /-- The tool has the correct model of the language. -/
  | c_semantics
  deriving DecidableEq, Repr

instance : KeyName Tool := .ofRepr

def Tool.stmt : Table Tool (Stmt Sig (Ltl Sig))
  | .harness =>
    ⟨"One instant is one call of putchar. The ghost predicate world holds the program counter of the current instant. After hello returns, the program makes no call.",
     .atom (.informal ⟨"harness", ⟨"harness.h and stop.gh"⟩, {.pc, .req}⟩)⟩
  | .c_semantics =>
    ⟨"The platform runs C as VeriFast models it.",
     .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩, {.req}⟩)⟩

/-- The code. The specification of the last level is the file itself. The
model has no semantics of C, so this statement is informal. -/
inductive Code where
  | hello_c
  deriving DecidableEq, Repr

instance : KeyName Code := .ofRepr

def Code.stmt : Table Code (Stmt Sig (Ltl Sig))
  | .hello_c =>
    ⟨"The machine runs the function hello of hello.c.",
     .atom (.informal ⟨"hello_c", ⟨"hello.c"⟩, {.pc, .req}⟩)⟩

/-! # The table of the development -/

/-- The keys of all statements: the sum of the keys of each subject. -/
abbrev K : Type := Terminal ⊕ Calls ⊕ Shown ⊕ Platform ⊕ Steps ⊕ Tool ⊕ Code

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

/-- The table of the development: the join of the tables of each subject. -/
abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  Terminal.stmt ⊕ₜ Calls.stmt ⊕ₜ Shown.stmt ⊕ₜ Platform.stmt ⊕ₜ Steps.stmt ⊕ₜ Tool.stmt ⊕ₜ Code.stmt

/-! # Evidence -/

/-- The certificates of this example come from a verifier of function
contracts. -/
abbrev Cert : Type := VerifierCertificate K

/-- What evidence for adequacy can trust in this example: the result of the
verifier. -/
abbrev Trust : Type := ToolResult stmts Cert

/-- The evidence for a problem of this example is a proof in Lean, or a
certificate of the verifier. -/
abbrev J : Justification (AdequacyClaim stmts) :=
  fun P => ByProof (Structure Sig (Trace Sig)) P ⊕ ByCertificate Cert P

/-- The evidence that a problem of this example is realizable is a proof in
Lean for each interpretation of the informal statements, or a text. A text
trusts the claim itself. -/
abbrev JR : Justification (RealizabilityClaim stmts) :=
  fun c => ByProof (Interpretation Sig (Trace Sig)) c ⊕ ByText c

/-! # The problems -/

/-- Level 1. -/
def system : Problem stmts where
  name := "system"
  W := {↑Terminal.stdout}
  R := {↑Shown.subseq_of_hi, ↑Shown.shows_hi}
  phenomenonClass := systemClass
  W_scope := by decide
  R_scope := by decide

/-- The specification of `system`. -/
def system.solution : Solution system where
  name := "system"
  S := {↑Calls.writes_h, ↑Calls.then_i, ↑Calls.then_stops}
  specification_scope := by decide

/-- Level 2. The requirements of this problem are the specifications of
`system`. Its evidence is a proof in Lean. -/
def program : Problem stmts where
  name := "program"
  W := {↑Platform.starts_at_zero, ↑Platform.advances}
  R := {↑Calls.writes_h, ↑Calls.then_i, ↑Calls.then_stops}
  phenomenonClass := programClass
  W_scope := by decide
  R_scope := by decide

/-- The specification of `program`. -/
def program.solution : Solution program where
  name := "program"
  S := {↑Steps.statement_0, ↑Steps.statement_1, ↑Steps.no_more_calls}
  specification_scope := by decide

/-- Level 3. The requirements of this problem are the specifications of
`program`.

- `W` has each statement that the tool assumed.
- `S` is the code.
- `R` has the statements that the tool proved.

The evidence is the certificate `vfHello`. -/
def code : Problem stmts where
  name := "code"
  W := {↑Platform.starts_at_zero, ↑Platform.advances, ↑Tool.harness, ↑Tool.c_semantics}
  R := {↑Steps.statement_0, ↑Steps.statement_1, ↑Steps.no_more_calls}
  phenomenonClass := programClass
  W_scope := by decide
  R_scope := by decide

/-- The specification of `code`. -/
def code.solution : Solution code where
  name := "code"
  S := {↑Code.hello_c}
  specification_scope := by decide

/-! # The certificate -/

/-- The certificate of the verifier for `hello.c`. A person writes the
readings: what each contract means for a behavior.

- `hello` is the entry point. The tool assumed its precondition.
- `putchar` has no body. The tool proved its precondition at each call, and
  assumed its postcondition. -/
def vfHello : Cert where
  entry_proved := [
    -- The precondition: the program counter is at the start.
    ⟨"hello", [Platform.starts_at_zero], []⟩]
  extern_assumed := [
    -- The precondition: the call is one that the specification permits.
    -- The postcondition: the program counter moves by one.
    ⟨"putchar", [Steps.statement_0, Steps.statement_1, Steps.no_more_calls], [Platform.advances]⟩]
  other := []
  context := [Tool.harness, Tool.c_semantics]
  description := "VeriFast 26.10 on hello.c, with harness.h, stop.gh and spec.gh"

/-- What the tool assumed. These statements are `W` of `code`. -/
theorem vfHello_assumed : Certificate.assumed vfHello = code.W := by
  decide

/-- What the tool proved. These statements are `R` of `code`. -/
theorem vfHello_proved : Certificate.proved vfHello = code.R := by
  decide

end HelloWorld
