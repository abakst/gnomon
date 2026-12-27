module

public import DarkCorners.Evidence
public import Examples.HelloWorld.Model
public import Examples.HelloWorld.Proofs
public import Examples.HelloWorld.Architecture
public import Examples.HelloWorld.ArchitectureProofs

/-!
# hello_world

A C program calls `putchar('h')`, then `putchar('i')`, then stops. The
requirement is about the terminal.

The example has two levels, each with its own context: the system level (the
console and the computer), and the architecture level (the computer is the
program and the platform). The files of the system level do not import the
architecture level.

Read in this order:

1. `Model.lean`: the system level. The phenomena, the tables of statements,
   and the problem (`endToEnd`).
2. `Architecture.lean`: the architecture level. The refinement, the lower
   problem that the rule `refineNarrow` gives (`program`), and the
   certificate.
3. This file: the development, the implementation, and the end-to-end claim.

`Proofs.lean` and `ArchitectureProofs.lean` have the proofs only.
-/

@[expose] public section

open DarkCorners

namespace HelloWorld

open Architecture

/-- The evidence for a claim: a proof in Lean at each interpretation of the
informal statements. -/
abbrev J (Γ : Context Ltl) : Justification (Claim Trace Γ) :=
  fun c => ByProof (Γ.Interp Trace) c

/-- The development of `endToEnd`: the rule `refineNarrow` with the calls,
and one open problem, `program`, in the finer context. The development has no
solution and no evidence. -/
def development : Development (.relative Trace) endToEnd :=
  .refineNarrow refinement endToEnd calls (.leaf program program_nonVacuous)

/-- The solution of the open problem: the statements of the program. -/
def solutions : development.Solutions := fun _ => program.solution

/-- The evidence: each obligation has a proof in Lean. -/
def evidence : development.Evidence J solutions :=
  Development.Evidence.refineNarrow
    (ByProof.ofAdequate calls_adequate)
    (.ofEnvFeasible calls_envFeasible)
    ⟨fun i b _ => platform_specFeasible i b⟩
    (Development.Evidence.leaf
      (ByProof.ofAdequate program_adequate)
      (.ofRelativelyConsistent program_relativelyConsistent))

/-! ## The implementation

`hello.c` is not a level of the development. The verifier proved the
statements of the program from the platform statements. The result of the
verifier is the one item that a person must trust. -/

/-- `M, P ⊢ S`: `hello.c` on the platform implements the statements of the
program. Lean decides that the tool assumed only statements of the platform,
and that it proved each statement of the specification. -/
def implementation : Implementation Architecture.ctx Cert where
  program := "hello.c"
  specification := program.solution.S
  platform := platformStatements
  certificate := vfHello
  complete := rfl
  assumed := by decide
  proved := by decide

/-- A model for each level: the happy run, with the program and the platform
inside the computer. -/
noncomputable def happyModels : ∀ Γ : Context Ltl, Γ.Model Trace :=
  refinement.models ⟨noInformal, inside happy⟩

private theorem happyModels_architecture :
    happyModels Architecture.ctx = ⟨noInformal, inside happy⟩ :=
  refinement.models_lower differ _

/-- The happy run satisfies the domain knowledge about the terminal. -/
private theorem known_happy : Holds (happyModels ctx) ctx.stmts endToEnd.W := by
  unfold happyModels
  rw [refinement.models_upper, restrict_inside]
  exact ((holds_union _ _ _ _).mp ((run_iff _).mpr happy_run)).1

/-- The happy run satisfies the result of the verifier and the platform. -/
private theorem below_happy :
    Models.satisfies (happyModels Architecture.ctx) implementation.result ∧
      Holds (happyModels Architecture.ctx) Architecture.ctx.stmts platformStatements := by
  have run := (holds_union _ _ _ _).mp ((exec_iff ⟨noInformal, inside happy⟩).mpr exec_happy)
  rw [happyModels_architecture]
  constructor
  · intro _ _
    change Holds _ Architecture.ctx.stmts (Certificate.proved vfHello)
    rw [vfHello_proved]
    exact run.2
  · exact Holds.mono (by decide) ((holds_union _ _ _ _).mpr ⟨run.1, tool_happy⟩)

/-- **The development, with its implementation.** All that a person must
review is reachable from this object. -/
def completed : CompletedDevelopment (.relative Trace) (Claim Trace) J Cert endToEnd where
  nonvacuous := endToEnd_nonVacuous
  development := development
  solutions := solutions
  evidence := evidence
  implementations := .cons [] (.one [implementation])
  consistent := by
    obtain ⟨tool, platform⟩ := below_happy
    exact ⟨_, fun _ => ⟨refinement.models_agree differ _, trivial⟩,
      ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩,
      known_happy,
      .second (platform.mono (by decide)), .second (platform.mono (by decide)),
      .second (((holds_empty _ _).mpr trivial).mono (by decide))⟩

/-! ## What follows from the development

`completed` is the result. The theorems below are consequences that a reader
can want to see in Lean. The report shows the same lists. -/

/-- What a person must accept about the inside of the machine: the platform
runs the program. The rule `refineNarrow` introduced these statements, at the
architecture level. They are also platform statements of the
implementation. -/
private theorem completed_introduced : completed.introduced =
    .cons ∅ (.one {↑Platform.starts_at_zero, ↑Platform.advances}) :=
  rfl

/-- The evidence trusts no claim: each obligation has a proof in Lean. -/
private theorem trusted : completed.trusted = .cons ∅ (.one ∅) :=
  rfl

/-- The platform of the completed development is `platformStatements`. -/
private theorem completed_platform : completed.platform = .cons ∅ (.one platformStatements) :=
  rfl

/-- Each statement of the program has an implementation: no statement of a
specification stays a hypothesis. -/
private theorem completed_unimplemented : completed.unimplemented = .cons ∅ (.one ∅) :=
  rfl

/-- **The end-to-end claim.** `M` has an interpretation and a behavior for
each level, and the two levels agree: an informal statement means the same
(`words`), and the system level sees the behavior of the architecture level
(`finer`). If the result of the verifier and the platform statements are true
at the architecture level, then at the system level the domain knowledge about
the terminal gives the requirements. No statement about the code is a
hypothesis. -/
theorem final (M : ∀ Γ : Context Ltl, Γ.Model Trace)
    (words : Interpretation.Along refinement.hom (M ctx).interpretation
      (M Architecture.ctx).interpretation)
    (finer : Restrict.restrict refinement.hom (M Architecture.ctx).behavior = (M ctx).behavior)
    (tool : Models.satisfies (M Architecture.ctx)
      (⟨vfHello⟩ : ToolResult Architecture.ctx Cert))
    (hM : Holds (M Architecture.ctx) Architecture.ctx.stmts platformStatements)
    (hW : Holds (M ctx) ctx.stmts endToEnd.W) :
    Holds (M ctx) ctx.stmts endToEnd.R :=
  completed.sound M (fun _ => ⟨⟨words, finer⟩, trivial⟩)
    (by rw [trusted]; exact ⟨nofun, nofun, trivial⟩)
    ⟨nofun, fun I hI => by rw [List.mem_singleton.mp hI]; exact tool, trivial⟩
    (by rw [completed_platform]; exact .second hM)
    hW
    (by rw [completed_introduced]; exact .second (hM.mono (by decide)))
    (by rw [completed_unimplemented]; exact .second ((holds_empty _ _).mpr trivial))

/-- info: 'HelloWorld.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end HelloWorld
