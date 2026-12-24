import Examples.HelloWorld.Architecture
import Examples.HelloWorld.Proofs

/-!
# hello_world: the proofs of the architecture level

The proofs about the problem of the program: adequate, relatively consistent, and not
vacuous. A reviewer does not need to read this file.

The structure `Exec` says what `W` and `S` of `program` mean for a trace in
ordinary Lean. A statement of the system level is true of a behavior of this
level exactly when it is true of the restriction of the behavior
(`lifted_iff`).
-/

open DarkCorners

namespace HelloWorld.Architecture

abbrev M := Structure Sig (Trace Sig)

/-- Unfold the formulas of this level. -/
local macro "unfold_program" : tactic => `(tactic|
  unfold_ltl [program, Problem.refineNarrow, Problem.narrow, program.solution,
    holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    stmts, Table.sum, Platform.stmt, Steps.stmt, Tool.stmt, Architecture.stmt,
    startsAtZero, Architecture.advances, statement0, statement1, noMoreCalls] at *)

/-- Statements of the system level are true in a behavior of this level
exactly when they are true in its restriction. -/
theorem lifted_iff (m : M) (ks : Finset HelloWorld.K) :
    Holds m stmts (ks.map refinement.key) ↔
      Holds (⟨m.interpretation.restrict diagramRefinement.hom,
          Restrict.restrict diagramRefinement.hom m.behavior⟩ :
          Structure HelloWorld.Sig (Trace HelloWorld.Sig))
        HelloWorld.stmts ks :=
  refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

/-- A behavior of the system level, with the program and the platform inside
the computer: the program counter counts the instants. -/
def inside (t : Trace HelloWorld.Sig) : Trace Sig := fun n p =>
  match p with
  | terminal => t n HelloWorld.terminal
  | ok => t n HelloWorld.ok
  | req => t n HelloWorld.req
  | pc => n

/-- The system level sees the same behavior again. -/
theorem restrict_inside (t : Trace HelloWorld.Sig) :
    Restrict.restrict diagramRefinement.hom (inside t) = t := by
  funext n p
  obtain ⟨d, q⟩ := p
  cases d <;> cases q <;> rfl

/-! ## The program: `W` and `S` in ordinary Lean -/

/-- What `W` and `S` of `program` say about a trace, without LTL. -/
structure Exec (t : Trace Sig) : Prop where
  starts : t 0 pc = 0
  advances : ∀ n, t (n + 1) pc = t n pc + 1
  statement0 : ∀ n, t n pc = 0 → t n req = some 'h'
  statement1 : ∀ n, t n pc = 1 → t n req = some 'i'
  noMoreCalls : ∀ n, 2 ≤ t n pc → t n req = none

theorem platform_iff (m : M) :
    Holds m stmts {↑Platform.starts_at_zero, ↑Platform.advances} ↔
      m.behavior 0 pc = 0 ∧ ∀ n, m.behavior (n + 1) pc = m.behavior n pc + 1 := by
  unfold_program

theorem exec_iff (m : M) :
    Holds m stmts (program.W ∪ program.solution.S) ↔ Exec m.behavior := by
  unfold_program
  constructor
  · rintro ⟨starts, advances, s0, s1, s2⟩
    exact ⟨starts, advances, s0, s1, s2⟩
  · rintro ⟨starts, advances, s0, s1, s2⟩
    exact ⟨starts, advances, s0, s1, s2⟩

/-- At instant `n`, the program counter is `n`. -/
theorem Exec.pc_eq {t : Trace Sig} (e : Exec t) (n : Nat) : t n pc = n := by
  induction n with
  | zero => exact e.starts
  | succ n ih => rw [e.advances n, ih]

theorem exec_happy : Exec (inside happy) where
  starts := rfl
  advances := fun _ => rfl
  statement0 := by
    intro n h
    simp_all [inside, happy]
  statement1 := by
    intro n h
    simp_all [inside, happy]
  noMoreCalls := by
    intro n h
    rcases n with _ | _ | n
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp [inside, happy]

/-! ## The program: the claim -/

theorem program_consistent (i : Interpretation Sig (Trace Sig)) :
    program.solution.ConsistentAt program i :=
  ⟨inside happy, (exec_iff _).mpr exec_happy⟩

/-- `W` alone does not give `R`: in `silent` the platform runs, but the
program makes no call. -/
theorem program_nonVacuous : program.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, inside silent⟩, ?_, fun h => ?_⟩
  · exact (platform_iff _).mpr ⟨rfl, fun _ => rfl⟩
  · exact absurd ((calls_iff _).mp ((lifted_iff _ _).mp h)).1 nofun

theorem program_adequate : program.solution.Adequate (B := Trace Sig) program := by
  intro i q hq b hm
  have e := (exec_iff ⟨i, b⟩).mp hm
  refine (lifted_iff ⟨i, b⟩ calls.S).mpr ((calls_iff _).mpr ⟨?_, ?_, fun n => ?_⟩) q hq
  · exact e.statement0 0 (e.pc_eq 0)
  · exact e.statement1 1 (e.pc_eq 1)
  · exact e.noMoreCalls (n + 2) (by rw [e.pc_eq]; exact Nat.le_add_left 2 n)

/-- `t`, in which the program counter counts the instants. -/
def counting (t : Trace Sig) : Trace Sig := fun n p =>
  match p with
  | terminal => t n terminal
  | ok => t n ok
  | req => t n req
  | pc => n

/-- The computer can make the platform statements true: the platform starts
the program counter at 0 and adds 1 at each instant. This is the obligation
of `refineNarrow` about the part of the machine that moves to the environment. -/
theorem platform_specFeasible (i : Interpretation Sig (Trace Sig)) (b : Trace Sig) :
    (⟨"program", {↑Platform.starts_at_zero, ↑Platform.advances}⟩ : Solution K).SpecFeasibleAt
      (endToEnd.lift refinement) i b := by
  refine ⟨counting b, ?_, ?_⟩
  · intro n p hp
    obtain ⟨d, q⟩ := p; cases d <;> cases q <;> first | rfl | exact absurd (Finset.mem_filter.mp hp).2 (by decide)
  · unfold_program
    simp [counting]

/-- `t`, in which the machine executes the statements of the program. -/
def obey (t : Trace Sig) : Trace Sig := fun n p =>
  match p with
  | terminal => t n terminal
  | ok => t n ok
  | req => if t n pc = 0 then some 'h' else if t n pc = 1 then some 'i' else none
  | pc => t n pc

/-- `program` is relatively consistent at each interpretation. `W` is about the program
counter only, and the machine sees the program counter, so `W` stays true. -/
theorem program_relativelyConsistent (i : Interpretation Sig (Trace Sig)) :
    program.solution.RelativelyConsistentAt program i := by
  intro b hW
  constructor
  · refine ⟨obey b, ?_, ?_⟩
    · intro n p hp
      obtain ⟨d, q⟩ := p; cases d <;> cases q <;> first | rfl | exact absurd (Finset.mem_filter.mp hp).2 (by decide)
    · unfold_program
      refine ⟨fun n h => ?_, fun n h => ?_, fun n h => ?_⟩
      · have h' : b n pc = 0 := h
        simp [obey, h']
      · have h' : b n pc = 1 := h
        simp [obey, h']
      · have h' : 2 ≤ b n pc := h
        have h0 : b n pc ≠ 0 := fun e => absurd (e ▸ h' : 2 ≤ 0) (by decide)
        have h1 : b n pc ≠ 1 := fun e => absurd (e ▸ h' : 2 ≤ 1) (by decide)
        simp [obey, h0, h1]
  · intro b' hagree _
    refine ⟨b', (Behavior.equiv _).refl _, ?_⟩
    have hpc : ∀ n, b n pc = b' n pc := fun n =>
      hagree n pc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    unfold_program
    simpa [hpc] using hW

/-! ## The models of the two levels -/

/-- The two contexts are different: this level has more domains. -/
theorem differ : HelloWorld.ctx ≠ ctx := fun h =>
  absurd (congrArg (fun Γ : Context Ltl => Fintype.card Γ.diagram.Dom) h) (by decide)

/-- With each informal statement read as true, the happy run satisfies the
statements that connect the model to the tool. -/
theorem tool_happy :
    Holds (⟨noInformal, inside happy⟩ : M) stmts {↑Tool.harness, ↑Tool.c_semantics} := by
  unfold_program
  simp [noInformal]

end HelloWorld.Architecture
