import DarkCorners.Problems
import DarkCorners.Trace
import DarkCorners.ContractVerifier

/-!
# hello_world: the model

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal. The program cannot read the terminal: it
sees only the result of each call.

The development starts from one problem, `endToEnd`: the terminal and
`putchar` (W), and what the terminal shows (R). The machine is the computer:
the program with the platform that runs it. Its specification is the calls
that the computer makes (`calls`).

The rule `narrow` moves the platform to the environment. The lower problem is
`program`: the machine is the program only, the platform is its domain
knowledge (W), and the calls are its requirement (R). Its specification is
the statements of the program.

The file `hello.c` is not a level. It is an implementation of the
specification of `program`: the verifier proved the statements of the program
from statements about the platform (`vfHello`).

This file has the definitions that a reviewer must read: the phenomena, the
statements, the problems, and the certificate. It has no proofs.

The statements are in tables, one table for each subject: the terminal, the
calls, what the terminal shows, the platform, the program, the tool. The key of a statement is its identity and its name. The table of the
development is the join of these tables (`stmts`). A problem and a
certificate hold keys.
-/

open DarkCorners

namespace HelloWorld

/-! ## Phenomena -/

/-- The domains. A domain controls its phenomena. -/
inductive Dom where
  /-- The terminal, with the library function `putchar`. -/
  | console
  /-- The program. -/
  | program
  /-- The platform that runs the program. -/
  | platform
  deriving DecidableEq, Repr

instance : Fintype Dom :=
  ⟨{.console, .program, .platform}, by intro d; cases d <;> decide⟩

instance : KeyName Dom := .ofRepr

inductive ConsolePhen where
  | terminal
  | ok
  deriving DecidableEq, Repr

inductive ProgramPhen where
  | req
  deriving DecidableEq, Repr

inductive PlatformPhen where
  | pc
  deriving DecidableEq, Repr

instance : Fintype ConsolePhen := ⟨{.terminal, .ok}, by intro p; cases p <;> decide⟩
instance : Fintype ProgramPhen := ⟨{.req}, by intro p; cases p; decide⟩
instance : Fintype PlatformPhen := ⟨{.pc}, by intro p; cases p; decide⟩

/-- The phenomena that a domain controls. -/
abbrev PhenOf : Dom → Type
  | .console => ConsolePhen
  | .program => ProgramPhen
  | .platform => PlatformPhen

instance : (d : Dom) → Fintype (PhenOf d)
  | .console => inferInstanceAs (Fintype ConsolePhen)
  | .program => inferInstanceAs (Fintype ProgramPhen)
  | .platform => inferInstanceAs (Fintype PlatformPhen)

instance : (d : Dom) → DecidableEq (PhenOf d)
  | .console => inferInstanceAs (DecidableEq ConsolePhen)
  | .program => inferInstanceAs (DecidableEq ProgramPhen)
  | .platform => inferInstanceAs (DecidableEq PlatformPhen)

abbrev Val : (d : Dom) → PhenOf d → Type
  | .console, .terminal => List Char
  | .console, .ok => Bool
  | .program, .req => Option Char
  | .platform, .pc => Nat

instance : (d : Dom) → (p : PhenOf d) → Nonempty (Val d p)
  | .console, .terminal => inferInstanceAs (Nonempty (List Char))
  | .console, .ok => inferInstanceAs (Nonempty Bool)
  | .program, .req => inferInstanceAs (Nonempty (Option Char))
  | .platform, .pc => inferInstanceAs (Nonempty Nat)

def phenName : (d : Dom) → PhenOf d → String
  | .console, .terminal => "terminal"
  | .console, .ok => "ok"
  | .program, .req => "req"
  | .platform, .pc => "pc"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .console, .terminal => ⟨"the characters that the terminal shows; the program cannot read them"⟩
  | .console, .ok => ⟨"the result of the previous call of putchar, as the program gets it"⟩
  | .program, .req => ⟨"the character that the program gives to putchar at this instant, if there is a call"⟩
  | .platform, .pc => ⟨"the program counter"⟩

/-- The signature of each domain. -/
abbrev domain : Table Dom Signature := fun d =>
  { Phenomenon := PhenOf d
    phenomenonName := phenName d
    denotation := Val d
    designation := phenDesignation d }

/-- The context diagram. Each interface gives the domains that it connects
and the phenomena that they share.

    console ──req, ok── program ──pc── platform

The terminal is in no interface: only the console sees it. -/
abbrev diagram : ContextDiagram where
  Dom := Dom
  domain := domain
  interfaces := [
    { domains := {.console, .program},
      phenomena := {⟨.program, .req⟩, ⟨.console, .ok⟩}, inside := by decide },
    { domains := {.platform, .program}, phenomena := {⟨.platform, .pc⟩}, inside := by decide }]

/-- The signature of the development: calculated from the domains.

`req` is an event: `some c` means that the program calls `putchar(c)` at
this instant. `ok` at the next instant is the result of that call. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev terminal : Phen := ⟨.console, .terminal⟩
@[match_pattern] abbrev ok : Phen := ⟨.console, .ok⟩
@[match_pattern] abbrev req : Phen := ⟨.program, .req⟩
@[match_pattern] abbrev pc : Phen := ⟨.platform, .pc⟩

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

/-- info: (=> (= program.req none) (= console.terminal' console.terminal)) -/
#guard_msgs in #export idleKeeps

def stdout : Ltl Sig :=
  .and (.action startsEmpty)
       (.always (.and (.action idleKeeps)
                      (.action putchar)))

/-! ## S: the calls that the program makes -/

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

/-! # The program -/

/-! ## W: the platform -/

/-- The platform starts the program at statement 0. -/
def startsAtZero : Action Sig := atom% fun s =>
  s pc = 0

/-- The platform executes one statement at each instant, in order. -/
def advances : Action Sig := action% fun s s' =>
  s' pc = s pc + 1

def platform : Ltl Sig :=
  .and (.action startsAtZero) (.always (.action advances))

/-! ## S: the statements of the program -/

/-- Statement 0 is `putchar('h')`. -/
def statement0 : Ltl Sig :=
  .always (.action (atom% fun s => s pc = 0 → s req = some 'h'))

/-- Statement 1 is `putchar('i')`. -/
def statement1 : Ltl Sig :=
  .always (.action (atom% fun s => s pc = 1 → s req = some 'i'))

/-- After statement 1, the program makes no call. -/
def noMoreCalls : Ltl Sig :=
  .always (.action (atom% fun s => 2 ≤ s pc → s req = none))

/-! ## The problem -/

/-- The machine of the problem: the computer. It is the program with the
platform that runs it. The program counter is inside it. -/
abbrev computerMachine : Finset Dom := {.program, .platform}

/-- The classes that the context gives for the computer. -/
def computerClass : Phen → Class
  | terminal => .eh
  | ok => .ev
  | req => .sv
  | pc => .sh

theorem computerClass_eq : diagram.classOf computerMachine = computerClass := by
  decide

/-- The smaller machine: the program. The platform is in its environment: it
controls the program counter, and the program reads it. -/
abbrev programMachine : Finset Dom := computerMachine \ {.platform}

/-- The classes that the context gives for the program. -/
def programClass : Phen → Class
  | terminal => .eh
  | ok => .ev
  | req => .sv
  | pc => .ev

theorem programClass_eq : diagram.classOf programMachine = programClass := by
  decide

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

/-! # The tool -/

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
     .atom (.informal ⟨"harness", ⟨"harness.h and stop.gh"⟩, {pc, req}⟩)⟩
  | .c_semantics =>
    ⟨"The platform runs C as VeriFast models it.",
     .atom (.informal ⟨"c_semantics", ⟨"VeriFast 26.10, symbolic execution of C"⟩, {req}⟩)⟩

/-! # The table of the development -/

/-- The keys of all statements: the sum of the keys of each subject. -/
abbrev K : Type := Terminal ⊕ Calls ⊕ Shown ⊕ Platform ⊕ Steps ⊕ Tool

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

/-- The table of the development: the join of the tables of each subject. -/
abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  Terminal.stmt ⊕ₜ Calls.stmt ⊕ₜ Shown.stmt ⊕ₜ Platform.stmt ⊕ₜ Steps.stmt ⊕ₜ Tool.stmt

/-- The context of the development: the context diagram and the table. -/
abbrev ctx : Context Ltl where
  diagram := diagram
  K := K
  stmts := stmts

/-! # Evidence -/

/-- The certificates of this example come from a verifier of function
contracts. -/
abbrev Cert : Type → Type := VerifierCertificate

/-! # The problems -/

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

/-- `endToEnd` with the platform in the environment: the result of the rule
`narrow`. The machine is the program, the platform is the domain knowledge
(`W`), and the calls are the requirement (`R`). -/
abbrev program : Problem ctx :=
  endToEnd.narrow calls {.platform} "program" {↑Platform.starts_at_zero, ↑Platform.advances}

/-- The specification of `program`: the statements of the program. -/
def program.solution : Solution K where
  name := "program"
  S := {↑Steps.statement_0, ↑Steps.statement_1, ↑Steps.no_more_calls}

/-! # The certificate -/

/-- The certificate of the verifier for `hello.c`. A person writes the
readings: what each contract means for a behavior.

- `hello` is the entry point. The tool assumed its precondition.
- `putchar` has no body. The tool proved its precondition at each call, and
  assumed its postcondition. -/
def vfHello : Cert K where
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

/-- The platform `M`: what the verifier assumed about what the program runs
on. Two statements are also in `W` of `program`. -/
abbrev platformStatements : Finset K :=
  {↑Platform.starts_at_zero, ↑Platform.advances, ↑Tool.harness, ↑Tool.c_semantics}

/-- What the tool assumed: the platform. -/
theorem vfHello_assumed : Certificate.assumed vfHello = platformStatements := by
  decide

/-- What the tool proved: the specification of `program`. -/
theorem vfHello_proved : Certificate.proved vfHello = program.solution.S := by
  decide

end HelloWorld
