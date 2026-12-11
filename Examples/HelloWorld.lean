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
theorem inward : system.Subproblem program := by
  intro p
  cases p <;> decide

/-- The first two levels together: the terminal, `putchar` and the platform
(W), the statements of the program (S), what the terminal shows (R). -/
abbrev design : Problem Sig (Ltl Sig) :=
  Problem.cut "design" system program inward

/-- `system` and `program` have no statement of domain knowledge with the
same name. -/
theorem designNames : system.SameNames program := by
  intro s hs t ht h
  simp only [system, program, List.mem_cons, List.not_mem_nil, or_false] at hs ht
  subst hs
  rcases ht with rfl | rfl <;> exact absurd h (by decide)

/-- From `program` to `code`, the phenomena have the same classes. -/
theorem toCode : design.Subproblem code := by
  intro p
  cases p <;> decide

/-- `starts_at_zero` and `advances` are in `design` and in `code`. Each is the
same statement at the two levels. -/
theorem endToEndNames : design.SameNames code := by
  intro s hs t ht h
  simp only [code, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases Problem.mem_cut_W hs with hs | hs
  · simp only [system, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    rcases ht with rfl | rfl | rfl | rfl <;> exact absurd h (by decide)
  · simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | exact absurd h (by decide)

/-- The end-to-end problem: the terminal, `putchar`, the platform and what the
tool assumed (W), the code (S), what the terminal shows (R). -/
abbrev endToEnd : Problem Sig (Ltl Sig) :=
  Problem.cut "hello_world" design code toCode

/-- The development has three levels. The first two have proofs in Lean, for
adequacy and for realizability. The third has the certificate of the verifier
for adequacy, and a text for realizability.

The names of the two cuts come from the type: `endToEnd` and `design` have
them. -/
def development : Development (Trace Sig) J JR endToEnd :=
  .expand _ design code rfl toCode endToEndNames
    (.expand _ system program rfl inward designNames
      (.claim system system_nonVacuous system_consistent
        (.inl ⟨system_realizable⟩)
        (.inl (ByProof.ofAdequate system_adequate)))
      (.claim program program_nonVacuous program_consistent
        (.inl ⟨program_realizable⟩)
        (.inl (ByProof.ofAdequate program_adequate))))
    (.claim code code_nonVacuous code_consistent
      (.inr "The specification of this level is the code itself. Code that exists is realizable.")
      (.inr ⟨vfHello, rfl, code_assumed, code_proved⟩))

/-! ## What the development trusts

A person accepts `W` of `endToEnd`, and one more statement: the result of the
tool. That statement is not in `W`. It is not about the environment. It says
that what the tool assumed gives what the tool proved. -/

/-- The development trusts one statement: the result of the verifier. -/
theorem trusted : development.trusted = [Certificate.result vfHello] :=
  rfl

/-- The end-to-end claim. In each behavior in which the result of the tool is
true: if the behavior satisfies `W` and the code, it satisfies the
requirements on the terminal. -/
theorem final (m : Structure Sig (Trace Sig))
    (result : Models.satisfies m (Certificate.result vfHello)) :
    Models.satisfies m endToEnd :=
  development.sound m (by rw [trusted]; exact result)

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
    rcases List.mem_append.mp hs with h | h
    · rcases Problem.mem_cut_W h with h | h
      · rcases Problem.mem_cut_W h with h | h
        · exact hSys s (List.mem_append_left _ h)
        · exact hCode s (List.mem_append_left _ (by
            simp only [program, code, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with rfl | rfl <;> simp))
      · exact hCode s (List.mem_append_left _ h)
    · exact hCode s (List.mem_append_right _ h)

/-! ## Realizability: what the development trusts

`system` and `program` are realizable at each interpretation of the informal
statements. The proofs are in Lean. `code` is not: its specification is an
informal statement, and the model does not know the code
(`code_not_realizable_everywhere`). A person accepts that `code` is realizable
at the real interpretation. -/

/-- For realizability, the development trusts one claim: `code` is
realizable. -/
theorem trustedRealizable : development.trustedRealizable = [⟨code⟩] :=
  rfl

/-- At each interpretation at which `code` is realizable, each level is
realizable. -/
theorem levels_realizable (i : Interpretation Sig (Trace Sig))
    (codeRealizable : code.RealizableAt i) :
    system.RealizableAt i ∧
    program.RealizableAt i ∧
    code.RealizableAt i := by
  have h := development.leaves_realizable i (by rw [trustedRealizable]; exact codeRealizable)
  exact ⟨h system (by simp [development, Development.leaves]),
    h program (by simp [development, Development.leaves]),
    h code (by simp [development, Development.leaves])⟩

/-- At each interpretation at which `code` is realizable: for each behavior
that satisfies `W` of the end-to-end problem, the machine can satisfy its
specification with the same visible behavior of the environment. -/
theorem final_spec_feasible (i : Interpretation Sig (Trace Sig))
    (codeRealizable : code.RealizableAt i) (b : Trace Sig)
    (hW : List.Forall (Models.satisfies (⟨i, b⟩ : Structure Sig (Trace Sig))) endToEnd.W) :
    endToEnd.SpecFeasibleAt i b :=
  development.spec_feasible i (by rw [trustedRealizable]; exact codeRealizable) b hW

/-- info: 'HelloWorld.levels_realizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms levels_realizable

end HelloWorld
