import DarkCorners.Evidence
import Examples.HelloWorld.Model
import Examples.HelloWorld.Proofs

/-!
# hello_world

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal.

Read in this order:

1. `Model.lean`: the phenomena, the tables of statements, the three
   problems (`system`, `program`, `code`), and the certificate.
2. This file: the development, what it trusts, and the end-to-end claim.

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

/-- From `program` to `code`, the phenomena have the same classes. -/
theorem toCode : program.Subproblem code := by
  intro p
  cases p <;> decide

/-- The two lower levels together: the platform and what the tool assumed
(W), the code (S), the calls that the program makes (R). The code gives the
specification of `system`. -/
abbrev implementation : Problem stmts :=
  Problem.cut "implementation" program code toCode

/-- The specification of `implementation`: the code. -/
abbrev implementation.solution : Solution implementation :=
  code.solution.cut "implementation" toCode

/-- From `system` to `implementation`: the two steps, one after the other.
`implementation` has the classes of `code`. -/
theorem toImplementation : system.Subproblem implementation :=
  inward.trans toCode

/-- The end-to-end problem: the terminal, `putchar`, the platform and what the
tool assumed (W), the code (S), what the terminal shows (R). `W` is a set:
the two statements of the platform are in `program` and in `code`, and they
are in `W` one time. -/
abbrev endToEnd : Problem stmts :=
  Problem.cut "hello_world" system implementation toImplementation

/-- The specification of the end-to-end problem: the code. -/
abbrev endToEnd.solution : Solution endToEnd :=
  implementation.solution.cut "hello_world" toImplementation

/-- The development starts at `system` and proves `endToEnd`. It has three
levels, from the highest to the lowest: each cut has one level, and then the
development of the levels below it. The first two levels have proofs in Lean,
for adequacy and for realizability. The third has the certificate of the
verifier for adequacy, and a text for realizability.

The names of the two cuts come from the type: `endToEnd` and
`implementation` have them. -/
def development : Development (Trace Sig) J JR system endToEnd endToEnd.solution :=
  .expand _ system implementation rfl toImplementation
    (.claim system system.solution system_nonVacuous system_consistent
      (.inl ⟨system_realizable⟩)
      (.inl (ByProof.ofAdequate system_adequate)))
    (.expand _ program code rfl toCode
      (.claim program program.solution program_nonVacuous program_consistent
        (.inl ⟨program_realizable⟩)
        (.inl (ByProof.ofAdequate program_adequate)))
      (.claim code code.solution code_nonVacuous code_consistent
        (.inr "The specification of this level is the code itself. Code that exists is realizable.")
        (.inr ⟨vfHello, rfl, code_assumed, code_proved⟩)))

/-- The end-to-end problem refines `system`: the same requirements, the domain
knowledge of `system` and more, and a boundary that is the same or inside. -/
theorem refines : endToEnd.Refines system :=
  development.refines

/-- The domain knowledge that the end-to-end problem adds to `system`: the
platform, and what connects the model to the tool. -/
theorem added : endToEnd.addedKnowledge system =
    {↑Platform.starts_at_zero, ↑Platform.advances, ↑Tool.harness, ↑Tool.c_semantics} := by
  decide

/-- `W` of the end-to-end problem has five statements. -/
theorem endToEnd_W : endToEnd.W =
    {↑Terminal.stdout, ↑Platform.starts_at_zero, ↑Platform.advances, ↑Tool.harness,
      ↑Tool.c_semantics} := by
  decide

/-! ## What the development trusts

A person accepts `W` of `endToEnd`, and one more item: the result of the
tool. That item is not in `W`. It is not about the environment. It says that
what the tool assumed gives what the tool proved. -/

/-- The development trusts one item: the result of the verifier. -/
theorem trusted : development.trusted Trust = {⟨vfHello⟩} := by
  simp [development, Development.trusted, Justifies.trusted, ByCertificate.trusted]

/-- The end-to-end claim. In each behavior in which the result of the tool is
true: if the behavior satisfies `W` and the code, it satisfies the
requirements on the terminal. -/
theorem final (m : Structure Sig (Trace Sig))
    (result : Models.satisfies m (⟨vfHello⟩ : Trust)) :
    Models.satisfies m (⟨endToEnd, endToEnd.solution⟩ : AdequacyClaim stmts) :=
  development.sound Trust m (by
    intro t ht
    rw [trusted] at ht
    rw [Finset.mem_singleton.mp ht]
    exact result)

/-- info: 'HelloWorld.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

/-- The claim is not empty: the happy run satisfies the result of the tool,
`W`, and the code. -/
theorem final_consistent : ∃ m : Structure Sig (Trace Sig),
    Models.satisfies m (⟨vfHello⟩ : Trust) ∧ Holds m stmts (endToEnd.W ∪ endToEnd.solution.S) := by
  refine ⟨⟨noInformal, happy⟩, ?_, ?_⟩
  · -- the tool proved the specification of `program`, and the happy run satisfies it
    intro _ _
    have hP := (exec_iff ⟨noInformal, happy⟩).mpr happy_exec
    rw [holds_union] at hP
    change Holds _ stmts (Certificate.proved vfHello)
    rw [vfHello_proved]
    exact hP.2
  · have hSys := (run_iff ⟨noInformal, happy⟩).mpr happy_run
    rw [holds_union] at hSys
    have part : endToEnd.W ∪ endToEnd.solution.S ⊆ system.W ∪ (code.W ∪ code.solution.S) := by decide
    exact Holds.mono part ((holds_union _ _ _ _).mpr ⟨hSys.1, code_consistent_happy⟩)

/-! ## Realizability: what the development trusts

`system` and `program` are realizable at each interpretation of the informal
statements. The proofs are in Lean. `code` is not: its specification is an
informal statement, and the model does not know the code
(`code_not_realizable_everywhere`). A person accepts that `code` is realizable
at the real interpretation. -/

/-- For realizability, the development trusts one claim: `code` is
realizable. -/
theorem trustedRealizable : development.trustedRealizable = {⟨code, code.solution⟩} := by
  simp [development, Development.trustedRealizable, Justifies.trusted]

/-- At each interpretation at which `code` is realizable, each level is
realizable. -/
theorem levels_realizable (i : Interpretation Sig (Trace Sig))
    (codeRealizable : code.solution.RealizableAt i) :
    system.solution.RealizableAt i ∧
    program.solution.RealizableAt i ∧
    code.solution.RealizableAt i := by
  have h := development.leaves_realizable i (by
    intro c hc
    rw [trustedRealizable] at hc
    rw [Finset.mem_singleton.mp hc]
    exact codeRealizable)
  exact ⟨h ⟨system, system.solution⟩ (by simp [development, Development.leafClaims]),
    h ⟨program, program.solution⟩ (by simp [development, Development.leafClaims]),
    h ⟨code, code.solution⟩ (by simp [development, Development.leafClaims])⟩

/-- At each interpretation at which `code` is realizable: for each behavior
that satisfies `W` of the end-to-end problem, the machine can satisfy its
specification with the same visible behavior of the environment. -/
theorem final_spec_feasible (i : Interpretation Sig (Trace Sig))
    (codeRealizable : code.solution.RealizableAt i) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : Structure Sig (Trace Sig)) stmts endToEnd.W) :
    endToEnd.solution.SpecFeasibleAt i b :=
  development.spec_feasible i (by
    intro c hc
    rw [trustedRealizable] at hc
    rw [Finset.mem_singleton.mp hc]
    exact codeRealizable) b hW

/-- info: 'HelloWorld.levels_realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms levels_realizable

/-! ## The completed development

This development has no implementation outside the tree: its lowest level is
the code, as an informal statement, and the certificate of the verifier is
the evidence of a claim. So all of `S` stays a hypothesis of the end-to-end
claim. The lander example has the other form. -/

/-- **The development, as one object for a review.** -/
def completed : CompletedDevelopment (Trace Sig) Trust J JR Cert system endToEnd
    endToEnd.solution where
  development := development
  implementations := []
  consistent := by
    obtain ⟨m, tool, holds⟩ := final_consistent
    refine ⟨m, ?_, ?_, ?_⟩
    · intro t ht
      rw [trusted] at ht
      rw [Finset.mem_singleton.mp ht]
      exact tool
    · simp
    · have part : endToEnd.W ∪ (Implementation.platforms ([] : List (Implementation stmts Cert)) ∪
          (endToEnd.solution.S \ Implementation.specifications ([] : List (Implementation stmts Cert)))) ⊆
            endToEnd.W ∪ endToEnd.solution.S := by
        decide
      exact Holds.mono part holds

/-- No statement of the specification has an implementation. -/
theorem completed_unimplemented : completed.unimplemented = endToEnd.solution.S := by
  decide

end HelloWorld
