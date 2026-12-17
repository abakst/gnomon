import DarkCorners.Evidence
import Examples.HelloWorld.Model
import Examples.HelloWorld.Proofs

/-!
# hello_world

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal.

Read in this order:

1. `Model.lean`: the phenomena, the tables of statements, the two problems
   (`system`, `program`), and the certificate.
2. This file: the development, the implementation, and the end-to-end claim.

`Proofs.lean` has the proofs only.
-/

open DarkCorners

namespace HelloWorld

/-- From `system` to `program`, the environment keeps what it controls and
what it reads, and the machine reads nothing new. The program counter moves
from the machine to the environment: the platform controls it. -/
theorem inward : system.Subproblem program := by
  intro p
  cases p <;> decide

/-- The end-to-end problem: the terminal, `putchar` and the platform (W), the
statements of the program (S), what the terminal shows (R). -/
abbrev endToEnd : Problem stmts :=
  Problem.cut "hello_world" system program inward

/-- The specification of the end-to-end problem: the statements of the
program. -/
abbrev endToEnd.solution : Solution K := program.solution

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J : Justification (Claim stmts) :=
  fun c => ByProof (Interpretation Sig (Trace Sig)) c

/-- The domain knowledge of the two levels and the statements of the program
can be true together: the happy run satisfies them. -/
theorem endToEnd_consistent (i : Interpretation Sig (Trace Sig)) :
    endToEnd.solution.ConsistentAt endToEnd i := by
  have hSys := (run_iff ⟨i, happy⟩).mpr happy_run
  rw [holds_union] at hSys
  have part : endToEnd.W ∪ endToEnd.solution.S ⊆
      system.W ∪ (program.W ∪ program.solution.S) := by
    decide
  exact ⟨happy, Holds.mono part ((holds_union _ _ _ _).mpr
    ⟨hSys.1, (exec_iff ⟨i, happy⟩).mpr happy_exec⟩)⟩

/-- The machine cannot make the domain knowledge of the two levels false. -/
theorem endToEnd_envFeasible (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : Structure Sig (Trace Sig)) stmts endToEnd.W) :
    endToEnd.solution.EnvFeasibleAt endToEnd i b :=
  cut_envFeasible endToEnd (by decide) rfl i b (hW.mono (by decide))

/-- The development of `endToEnd`: a cut on the requirements of `program`, and
one open problem, `program`. It has no solution and no evidence. -/
def development : Development (Trace Sig) endToEnd :=
  .cut _ system program inward (.leaf program program_nonVacuous)

/-- The solution of the open problem: the statements of the program. -/
def solutions : development.Solutions := fun _ => program.solution

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.cut
    (ByProof.ofAdequate system_adequate) ⟨endToEnd_consistent⟩ ⟨endToEnd_envFeasible⟩
    (Development.Evidence.leaf
      (ByProof.ofAdequate program_adequate)
      ⟨program_consistent⟩
      ⟨program_realizable⟩)

/-- The end-to-end problem refines `system`: the same requirements, the domain
knowledge of `system` and more, and a boundary that is the same or inside. -/
theorem refines : endToEnd.Refines system :=
  Problem.cut_refines _ _ _ _

/-- The domain knowledge that the end-to-end problem adds to `system`: the
platform. `W` has no statement about the tool. -/
theorem added : endToEnd.addedKnowledge system =
    {↑Platform.starts_at_zero, ↑Platform.advances} := by
  decide

/-- The evidence trusts nothing. -/
theorem trusted : development.trusted (Claim stmts) solutions evidence = ∅ := by
  decide

/-- At each interpretation of the informal statements, the statements of the
program solve the end-to-end problem: they are adequate, consistent and
realizable. -/
theorem solves (i : Interpretation Sig (Trace Sig)) :
    endToEnd.solution.SolvesAt endToEnd i :=
  development.solves solutions (by decide) i
    (development.holds_of_evidence (Claim stmts) solutions evidence i (by rw [trusted]; simp))

/-! ## The implementation

`hello.c` is not a level of the development. The verifier proved the
statements of the program from the platform statements. The result of the
verifier is the one item that a person must trust. -/

/-- `M, P ⊢ S`: `hello.c` on the platform implements the statements of the
program. Lean decides that the tool assumed only statements of the platform,
and that it proved each statement of the specification. -/
def implementation : Implementation stmts Cert where
  program := "hello.c"
  specification := endToEnd.solution.S
  platform := platformStatements
  certificate := vfHello
  complete := rfl
  assumed := by decide
  proved := by decide

/-- The happy run satisfies the result of the verifier, `W`, and the
platform. -/
theorem consistent : ∃ m : Structure Sig (Trace Sig),
    (∀ I ∈ [implementation], Models.satisfies m I.result) ∧
      Holds m stmts (endToEnd.W ∪ (Implementation.platforms [implementation] ∪
        (endToEnd.solution.S \ Implementation.specifications [implementation]))) := by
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
  · have part : endToEnd.W ∪ (Implementation.platforms [implementation] ∪
        (endToEnd.solution.S \ Implementation.specifications [implementation])) ⊆
          system.W ∪ (program.W ∪ {↑Tool.harness, ↑Tool.c_semantics}) := by
      decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr
      ⟨hSys.1, (holds_union _ _ _ _).mpr ⟨hProg.1, tool_happy⟩⟩)

/-- **The development, with its implementation.** All that a person must
review is reachable from this object. -/
def completed : CompletedDevelopment (Trace Sig) (Claim stmts) J Cert endToEnd where
  development := development
  solutions := solutions
  evidence := evidence
  implementations := [implementation]
  consistent := consistent

/-- The platform of the completed development is `platformStatements`. -/
theorem completed_platform : completed.platform = platformStatements := by
  decide

/-- Each statement of the program has an implementation: no statement of `S`
stays a hypothesis. -/
theorem completed_unimplemented : completed.unimplemented = ∅ := by
  decide

/-- **The end-to-end claim.** In each behavior in which the result of the
verifier and the platform statements are true: the domain knowledge about the
terminal gives the requirements. No statement about the code is a
hypothesis. -/
theorem final (m : Structure Sig (Trace Sig))
    (tool : Models.satisfies m (⟨vfHello⟩ : ToolResult stmts Cert))
    (hM : Holds m stmts platformStatements) (hW : Holds m stmts system.W) :
    Holds m stmts system.R :=
  completed.sound m
    (by change ∀ t ∈ development.trusted (Claim stmts) solutions evidence, _; rw [trusted]; simp)
    (fun I hI => by rw [List.mem_singleton.mp hI]; exact tool)
    (completed_platform ▸ hM)
    (by
      rw [completed_unimplemented, Finset.union_empty]
      have part : endToEnd.W ⊆ system.W ∪ platformStatements := by decide
      exact Holds.mono part ((holds_union _ _ _ _).mpr ⟨hW, hM⟩))

/-- info: 'HelloWorld.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end HelloWorld
