import DarkCorners.Problems.Soundness
import Examples.HelloWorld.Model
import Examples.HelloWorld.Proofs

/-!
# hello_world

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal.

Read in this order:

1. `Model.lean`: the phenomena, the statements of each level, the three
   problems (`system`, `program`, `code`), and the certificate.
2. This file: the development, what it trusts, and the end-to-end claim.

`Proofs.lean` has the proofs only.
-/

namespace HelloWorld

/-- From `system` to `program`, the environment keeps what it controls and
what it reads, and the machine reads nothing new. The program counter moves
from the machine to the environment: the platform controls it. -/
theorem inward : Problem.Subproblem Sig (Ltl Sig) system program := by
  intro p
  cases p <;> decide

/-- The first two levels together: the terminal, `putchar` and the platform
(W), the statements of the program (S), what the terminal shows (R). -/
abbrev design : Problem Sig (Ltl Sig) :=
  Problem.cut Sig (Ltl Sig) system program inward

/-- From `program` to `code`, the phenomena have the same classes. -/
theorem toCode : Problem.Subproblem Sig (Ltl Sig) design code := by
  intro p
  cases p <;> decide

/-- The end-to-end problem: the terminal, `putchar`, the platform and what the
tool assumed (W), the code (S), what the terminal shows (R). -/
abbrev endToEnd : Problem Sig (Ltl Sig) :=
  Problem.cut Sig (Ltl Sig) design code toCode

/-- The development has three levels. The first two have proofs in Lean. The
third has the certificate of the verifier. -/
def development : Development Sig (Ltl Sig) J endToEnd :=
  .expand design code rfl toCode
    (.expand system program rfl inward
      (.claim system system_nonVacuous system_consistent
        (.inl (ByProof.ofAdequate system_adequate)))
      (.claim program program_nonVacuous program_consistent
        (.inl (ByProof.ofAdequate program_adequate))))
    (.claim code code_nonVacuous code_consistent
      (.inr ⟨vfHello, rfl, code_assumed, code_proved⟩))

/-! ## What the development trusts

A person accepts `W` of `endToEnd`, and one more statement: the result of the
tool. That statement is not in `W`. It is not about the environment. It says
that what the tool assumed gives what the tool proved. -/

/-- The development trusts one statement: the result of the verifier. -/
theorem trusted : development.trusted (B := Trace Sig) = [Certificate.result vfHello] :=
  rfl

/-- The end-to-end claim. In each behavior in which the result of the tool is
true: if the behavior satisfies `W` and the code, it satisfies the
requirements on the terminal. -/
theorem final (m : Structure Sig (Trace Sig))
    (result : Models.satisfies m (Certificate.result vfHello)) :
    Models.satisfies m endToEnd :=
  development.sound J m (by rw [trusted]; exact result)

/-- info: 'HelloWorld.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

/-- The claim is not empty: the happy run satisfies the result of the tool,
`W`, and the code. -/
theorem final_consistent : ∃ m : Structure Sig (Trace Sig),
    Models.satisfies m (Certificate.result vfHello) ∧
    List.Forall (Models.satisfies m) (endToEnd.W ++ endToEnd.S) := by
  refine ⟨⟨noInformal, happy⟩, ?_, ?_⟩
  · intro _
    refine (satisfies_conj _ _).mpr fun φ hφ => ?_
    have e := happy_exec
    rw [vfHello_proved] at hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    have hP := (exec_iff ⟨noInformal, happy⟩).mpr e
    rw [List.forall_iff_forall_mem] at hP
    rcases hφ with rfl | rfl | rfl
    · exact hP statement0Stmt (by simp [program])
    · exact hP statement1Stmt (by simp [program])
    · exact hP noMoreCallsStmt (by simp [program])
  · rw [List.forall_iff_forall_mem]
    intro s hs
    have hSys := List.forall_iff_forall_mem.mp ((run_iff ⟨noInformal, happy⟩).mpr happy_run)
    have hCode := List.forall_iff_forall_mem.mp code_consistent_happy
    simp only [endToEnd, design, Problem.cut, List.mem_append] at hs
    rcases hs with ((h | h) | h) | h
    · exact hSys s (List.mem_append_left _ h)
    · exact hCode s (List.mem_append_left _ (by
        simp only [program, code, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl <;> simp))
    · exact hCode s (List.mem_append_left _ h)
    · exact hCode s (List.mem_append_right _ h)

end HelloWorld
