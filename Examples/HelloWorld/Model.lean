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
statements of each level, the three problems, and the certificate. It has no
proofs.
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

/-- The certificates of this example come from a verifier of function
contracts. -/
abbrev Cert : Type := VerifierCertificate Sig (Ltl Sig)

/-- The evidence for a problem of this example is a proof in Lean, or a
certificate of the verifier. -/
abbrev J : Justification (Problem Sig (Ltl Sig)) :=
  fun P => ByProof (Structure Sig (Trace Sig)) P ⊕ ByCertificate Cert P

/-- The evidence that a problem of this example is realizable is a proof in
Lean for each interpretation of the informal statements, or a text. A text
trusts the claim itself. -/
abbrev JR : Justification (RealizabilityClaim Sig (Ltl Sig)) :=
  fun c => ByProof (Interpretation Sig (Trace Sig)) c ⊕ ByText c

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
def system : Problem Sig (Ltl Sig) where
  name := "system"
  W := [stmt "stdout" stdout
       "The terminal starts empty. A call of putchar(c) adds c to the terminal and succeeds, or it fails and the terminal does not change. Without a call, the terminal does not change."
     ]
  S := [
    writesHStmt,
    thenIStmt,
    thenStopsStmt]
  R := [
    stmt "subseq_of_hi" subseqOfHi "The terminal always shows a part of \"hi\".",
    stmt "shows_hi" (.implies outputWorks showsHi) "If each call of putchar succeeds, then from some instant the terminal shows \"hi\"."
  ]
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

/-! ## The statements -/

def startsAtZeroStmt : Stmt Sig (Ltl Sig) :=
  stmt "starts_at_zero" (.action startsAtZero) "The program counter starts at 0."

def advancesStmt : Stmt Sig (Ltl Sig) :=
  stmt "advances" (.always (.action advances))
    "The program counter increases by 1 at each instant."

/-- An informal statement: it connects the model to the input of the tool. -/
def harnessStmt : Stmt Sig (Ltl Sig) :=
  ⟨"harness",
   "One instant is one call of putchar. The ghost predicate world holds the program counter of the current instant. After hello returns, the program makes no call.",
   .atom (.informal ⟨"harness", ⟨"harness.h and stop.gh"⟩, {.pc, .req}⟩)⟩

/-- An informal statement: the tool has the correct model of the language. -/
def cSemanticsStmt : Stmt Sig (Ltl Sig) :=
  ⟨"c_semantics", "The platform runs C as VeriFast models it.",
   .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩, {.req}⟩)⟩

def statement0Stmt : Stmt Sig (Ltl Sig) :=
  stmt "statement_0" statement0 "When the program counter is 0, the program calls putchar('h')."

def statement1Stmt : Stmt Sig (Ltl Sig) :=
  stmt "statement_1" statement1 "When the program counter is 1, the program calls putchar('i')."

def noMoreCallsStmt : Stmt Sig (Ltl Sig) :=
  stmt "no_more_calls" noMoreCalls "When the program counter is 2 or more, the program makes no call."

/-! ## The certificate -/

/-- The certificate of the verifier for `hello.c`. A person writes the
readings: what each contract means for a behavior.

- `hello` is the entry point. The tool assumed its precondition.
- `putchar` has no body. The tool proved its precondition at each call, and
  assumed its postcondition. -/
def vfHello : Cert where
  entry_proved := [
    -- The precondition: the program counter is at the start.
    ⟨"hello", [startsAtZeroStmt], []⟩]
  extern_assumed := [
    -- The precondition: the call is one that the specification permits.
    -- The postcondition: the program counter moves by one.
    ⟨"putchar", [statement0Stmt, statement1Stmt, noMoreCallsStmt], [advancesStmt]⟩]
  other := []
  context := [harnessStmt, cSemanticsStmt]
  description := "VeriFast 26.10 on hello.c, with harness.h, stop.gh and spec.gh"

/-- What the tool assumed. These statements are `W` of `code`. -/
theorem vfHello_assumed : Certificate.assumed vfHello =
    [harnessStmt.statement, cSemanticsStmt.statement, startsAtZeroStmt.statement,
      advancesStmt.statement] :=
  rfl

/-- What the tool proved. These statements are `R` of `code`. -/
theorem vfHello_proved : Certificate.proved vfHello =
    [statement0Stmt.statement, statement1Stmt.statement, noMoreCallsStmt.statement] :=
  rfl

/-! ## The problem -/

/-- The requirements of this problem are the specifications of `system`. Its
evidence is a proof in Lean. -/
def program : Problem Sig (Ltl Sig) where
  name := "program"
  W := [
    startsAtZeroStmt,
    advancesStmt
  ]
  S := [
    statement0Stmt,
    statement1Stmt,
    noMoreCallsStmt
  ]
  R := [
    writesHStmt,
    thenIStmt,
    thenStopsStmt
  ]
  phenomenonClass := programClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

/-! # Level 3: the code -/

/-- The specification of the last level is the file itself. The model has no
semantics of C, so this statement is informal. -/
def helloStmt : Stmt Sig (Ltl Sig) :=
  ⟨"hello_c", "The machine runs the function hello of hello.c.",
   .atom (.informal ⟨"hello_c", ⟨"hello.c"⟩, {.pc, .req}⟩)⟩

/-- The requirements of this problem are the specifications of `program`.

- `W` has each statement that the tool assumed.
- `S` is the code.
- `R` has the statements that the tool proved.

The evidence is the certificate `vfHello`. -/
def code : Problem Sig (Ltl Sig) where
  name := "code"
  W := [
    startsAtZeroStmt,
    advancesStmt,
    harnessStmt,
    cSemanticsStmt
  ]
  S := [
    helloStmt
  ]
  R := [
    statement0Stmt,
    statement1Stmt,
    noMoreCallsStmt
  ]
  phenomenonClass := programClass
  W_scope := by decide
  R_scope := by decide
  S_scope := by decide

end HelloWorld
