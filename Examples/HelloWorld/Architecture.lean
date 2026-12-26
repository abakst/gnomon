import DarkCorners.ContractVerifier
import Examples.HelloWorld.Model

/-!
# hello_world: the architecture level

The system level (`Model.lean`) has one domain `computer`. This file says what
is inside it: the program, and the platform that runs the program.

- `diagram`: the finer context diagram.
- `refinement`: which domain and which phenomenon of the system level became
  which. `computer` became `program` and `platform`, and `req` is now a
  phenomenon of the program.
- `stmts`: the statements of the system level, about the phenomena of the
  finer diagram, and the new statements: the platform, the program, the tool.
- `program`: the problem of the program.

The program calls `putchar('h')`, then `putchar('i')`, then stops. The rule
`refineNarrow` goes from the problem of the computer to the problem of the
program: the machine is the program only, the platform is its domain
knowledge (W), and the calls are its requirement (R). Its specification is
the statements of the program.

The file `hello.c` is not a level. It is an implementation of the
specification of `program`: the verifier proved the statements of the program
from statements about the platform (`vfHello`).

This file has the definitions that a reviewer must read. It has no proofs.
-/

open DarkCorners

namespace HelloWorld.Architecture

/-! ## Phenomena -/

/-- The domains. The console is that of the system level. -/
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

inductive ProgramPhen where
  | req
  deriving DecidableEq, Repr

inductive PlatformPhen where
  | pc
  deriving DecidableEq, Repr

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
  | .console, p => HelloWorld.phenName .console p
  | .program, .req => "req"
  | .platform, .pc => "pc"

def phenDesignation : (d : Dom) → PhenOf d → Designation
  | .console, p => HelloWorld.phenDesignation .console p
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
    { domains := {.console, .program}, phenomena := {⟨.program, .req⟩, ⟨.console, .ok⟩} },
    { domains := {.platform, .program}, phenomena := {⟨.platform, .pc⟩} }]

/-- The signature of the architecture level: calculated from the domains. -/
abbrev Sig : Signature := diagram.signature

/-- The phenomena. Each one is a domain and a phenomenon of the domain. -/
abbrev Phen : Type := Sig.Phenomenon

@[match_pattern] abbrev terminal : Phen := ⟨.console, .terminal⟩
@[match_pattern] abbrev ok : Phen := ⟨.console, .ok⟩
@[match_pattern] abbrev req : Phen := ⟨.program, .req⟩
@[match_pattern] abbrev pc : Phen := ⟨.platform, .pc⟩

/-! ## The refinement of the diagram -/

/-- From the system level to this level. `computer` became `program` and
`platform`. The program controls `req`. The program counter is new. -/
abbrev diagramRefinement : ContextDiagram.Refinement HelloWorld.diagram diagram where
  parent := fun
    | .console => .console
    | .program | .platform => .computer
  hom :=
    { map := fun
        | ⟨.console, p⟩ => ⟨.console, p⟩
        | ⟨.computer, .req⟩ => req
      denotation := by rintro ⟨_ | _, _ | _⟩ <;> rfl }
  phenomenon_inj := by decide
  owner := by decide
  shared := by decide

/-- A statement that is a formula. -/
def stmt (φ : Ltl Sig) (text : String) : Stmt Sig (Ltl Sig) :=
  ⟨text, .atom (.formal φ)⟩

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

/-! ## The statements -/

/-- The platform. -/
inductive Platform where
  | starts_at_zero
  | advances
  deriving DecidableEq, Repr

instance : KeyName Platform := .ofRepr

def Platform.stmt : Table Platform (Stmt Sig (Ltl Sig))
  | .starts_at_zero => Architecture.stmt (.action startsAtZero) "The program counter starts at 0."
  | .advances => Architecture.stmt (.always (.action Architecture.advances))
      "The program counter increases by 1 at each instant."

/-- The statements of the program. -/
inductive Steps where
  | statement_0
  | statement_1
  | no_more_calls
  deriving DecidableEq, Repr

instance : KeyName Steps := .ofRepr

def Steps.stmt : Table Steps (Stmt Sig (Ltl Sig))
  | .statement_0 => Architecture.stmt statement0
      "When the program counter is 0, the program calls putchar('h')."
  | .statement_1 => Architecture.stmt statement1
      "When the program counter is 1, the program calls putchar('i')."
  | .no_more_calls => Architecture.stmt noMoreCalls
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

/-! # The table of the architecture level -/

/-- The keys: those of the system level, and those of the new statements. -/
abbrev K : Type := HelloWorld.K ⊕ Platform ⊕ Steps ⊕ Tool

/-- Lean can decide if two keys are the same. -/
instance : DecidableEq K := KeyEq.dec

/-- The statements of the system level after substitution, and the new
statements. -/
abbrev stmts : Table K (Stmt Sig (Ltl Sig)) :=
  (Stmt.subst (F := Ltl) diagramRefinement.hom ∘ HelloWorld.stmts) ⊕ₜ Platform.stmt ⊕ₜ Steps.stmt ⊕ₜ Tool.stmt

/-- The context of the architecture level: the context diagram and the
table. -/
abbrev ctx : Context Ltl where
  diagram := diagram
  K := K
  stmts := stmts

/-- This level refines the system level. Each statement of the system level
is in the table, after substitution. -/
abbrev refinement : Context.Refinement HelloWorld.ctx ctx where
  diagram := diagramRefinement

/-! # The machines -/

/-- The machine of the system level, in this context: the program with the
platform that runs it. The program counter is inside it. -/
abbrev computerMachine : Finset Dom := {.program, .platform}

/-- Lean calculates it from the refinement. -/
theorem computerMachine_eq :
    diagramRefinement.fiber HelloWorld.computerMachine = computerMachine := by
  decide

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

/-! # Evidence -/

/-- The certificates of this example come from a verifier of function
contracts. -/
abbrev Cert : Type → Type := VerifierCertificate

end HelloWorld.Architecture

namespace HelloWorld

open Architecture

/-! # The problem of the program -/

/-- `endToEnd` in the finer context, with the platform in the environment: the
result of the rule `refineNarrow`. The machine is the program, the platform is
the domain knowledge (`W`), and the calls are the requirement (`R`). -/
abbrev program : Problem Architecture.ctx :=
  endToEnd.refineNarrow refinement calls {.platform} "program"
    {↑Platform.starts_at_zero, ↑Platform.advances}

/-- The specification of `program`: the statements of the program. -/
def program.solution : Solution Architecture.K where
  name := "program"
  S := {↑Steps.statement_0, ↑Steps.statement_1, ↑Steps.no_more_calls}

/-! # The certificate -/

/-- The certificate of the verifier for `hello.c`. A person writes the
readings: what each contract means for a behavior.

- `hello` is the entry point. The tool assumed its precondition.
- `putchar` has no body. The tool proved its precondition at each call, and
  assumed its postcondition. -/
def vfHello : Cert Architecture.K where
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
abbrev platformStatements : List Architecture.K :=
  {↑Platform.starts_at_zero, ↑Platform.advances, ↑Tool.harness, ↑Tool.c_semantics}

/-- What the tool assumed: the platform. -/
theorem vfHello_assumed : Keys.Same (Certificate.assumed vfHello) platformStatements := by
  decide

/-- What the tool proved: the specification of `program`. -/
theorem vfHello_proved : Certificate.proved vfHello = program.solution.S := by
  decide

end HelloWorld
