import DarkCorners.Evidence
import Examples.HelloWorld.Model
import Examples.HelloWorld.Proofs

/-!
# hello_world

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal.

Read in this order:

1. `Model.lean`: the phenomena, the tables of statements, the problem
   (`endToEnd`), the lower problem that the rule `narrow` gives (`program`),
   and the certificate.
2. This file: the development, the implementation, and the end-to-end claim.

`Proofs.lean` has the proofs only.
-/

open DarkCorners

namespace HelloWorld

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J (Γ : Context Ltl) : Justification (Claim Γ) :=
  fun c => ByProof (Γ.Interp Trace) c

/-- The development of `endToEnd`: the rule `narrow` with the calls, and one
open problem, `program`. The development has no solution and no evidence. -/
def development : Development Trace endToEnd :=
  .narrow endToEnd calls (.leaf program program_nonVacuous)

/-- The solution of the open problem: the statements of the program. -/
def solutions : development.Solutions := fun _ => program.solution

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.narrow
    (ByProof.ofAdequate calls_adequate)
    ⟨fun i b _ => platform_specFeasible i b⟩
    ⟨calls_envFeasible⟩
    (Development.Evidence.leaf
      (ByProof.ofAdequate program_adequate)
      ⟨program_realizable⟩)

/-! ## The implementation

`hello.c` is not a level of the development. The verifier proved the
statements of the program from the platform statements. The result of the
verifier is the one item that a person must trust. -/

/-- `M, P ⊢ S`: `hello.c` on the platform implements the statements of the
program. Lean decides that the tool assumed only statements of the platform,
and that it proved each statement of the specification. -/
def implementation : Implementation ctx Cert where
  program := "hello.c"
  specification := program.solution.S
  platform := platformStatements
  certificate := vfHello
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The happy run satisfies the result of the verifier, `W`, and the
platform. -/
theorem consistent : ∃ m : Structure Sig (Trace Sig),
    (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
      Holds m stmts ((endToEnd.W ∪ development.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((development.specification solutions).head \
            Implementation.specifications [implementation]))) := by
  have hSys := (run_iff ⟨noInformal, happy⟩).mpr happy_run
  have hProg := (exec_iff ⟨noInformal, happy⟩).mpr happy_exec
  rw [holds_union] at hSys hProg
  refine ⟨⟨noInformal, happy⟩, ?_, ?_⟩
  · intro I hI
    rw [List.mem_singleton.mp hI]
    intro _ _
    change Holds _ stmts (Certificate.proved vfHello)
    rw [vfHello_proved]
    exact hProg.2
  · have part : (endToEnd.W ∪ development.introduced.head) ∪
        (Implementation.platforms [implementation] ∪
          ((development.specification solutions).head \
            Implementation.specifications [implementation])) ⊆
          endToEnd.W ∪ (program.W ∪ {↑Tool.harness, ↑Tool.c_semantics}) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨hSys.1, (holds_union _ _ _ _).mpr ⟨hProg.1, tool_happy⟩⟩)

/-- **The development, with its implementation.** All that a person must
review is reachable from this object. -/
def completed : CompletedDevelopment Trace Claim J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .one [implementation]
  consistent := CompletedDevelopment.consistent_one rfl consistent

/-! ## What follows from the development

`completed` is the result. The theorems below are consequences that a reader
can want to see in Lean. The report shows the same sets. -/

/-- What a person must accept about the inside of the machine: the platform
runs the program. The rule `narrow` introduced these statements. They are
also platform statements of the implementation. -/
theorem completed_introduced : completed.introduced =
    .one {↑Platform.starts_at_zero, ↑Platform.advances} :=
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
theorem trusted : completed.trusted = .one ∅ :=
  rfl

/-- The platform of the completed development is `platformStatements`. -/
theorem completed_platform : completed.platform = .one platformStatements :=
  rfl

/-- Each statement of the program has an implementation: no statement of a
specification stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = .one ∅ :=
  rfl

/-- **The end-to-end claim.** In each behavior in which the result of the
verifier and the platform statements are true: the domain knowledge about the
terminal gives the requirements. No statement about the code is a
hypothesis. -/
theorem final (m : Structure Sig (Trace Sig))
    (tool : Models.satisfies m (⟨vfHello⟩ : ToolResult ctx Cert))
    (hM : Holds m stmts platformStatements) (hW : Holds m stmts endToEnd.W) :
    Holds m stmts endToEnd.R :=
  completed.sound_one rfl m
    (by rw [show completed.trusted.head = ∅ from congrArg Groups.head trusted]; simp)
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    hM
    (by
      rw [show completed.unimplemented.head = ∅ from congrArg Groups.head completed_unimplemented,
        Finset.union_empty]
      have part : endToEnd.W ∪ {↑Platform.starts_at_zero, ↑Platform.advances} ⊆
          endToEnd.W ∪ platformStatements := by decide
      exact Holds.mono part ((holds_union _ _ _ _).mpr ⟨hW, hM⟩))

/-- info: 'HelloWorld.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end HelloWorld
