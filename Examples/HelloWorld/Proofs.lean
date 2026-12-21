import Examples.HelloWorld.Model

/-!
# hello_world: the proofs

The proofs of the claims of each level: not vacuous, and the evidence. A reviewer does not need to read this file. Lean checks it, and
`Examples.HelloWorld` uses only the theorems with the names `system_…`,
and `program_…`.

Each level has a structure (`Run`, `Exec`) that says what its `W` and `S`
mean for a trace in ordinary Lean. A theorem (`run_iff`, `exec_iff`) proves
that the structure and the formulas are equivalent.
-/

open DarkCorners

namespace HelloWorld

/-- Unfold the formulas of this file: the sets of keys of a problem, the
tables, and the formulas. -/
local macro "unfold_hello" : tactic => `(tactic|
  unfold_ltl [system, endToEnd, program, system.solution, program.solution,
    holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    stmts, Table.sum, Terminal.stmt, Calls.stmt, Shown.stmt, Platform.stmt, Steps.stmt,
    Tool.stmt, stmt,
    stdout, startsEmpty, idleKeeps, putchar, writesH, thenI, thenStops,
    subseqOfHi, outputWorks, showsHi,
    platform, startsAtZero, advances, statement0, statement1, noMoreCalls,
    Nat.add_comm 2] at *)

/-! ## Level 1: `W` and `S` in ordinary Lean -/

/-- What `W` and `S` of `system` say about a trace, without LTL. -/
structure Run (t : Trace Sig) : Prop where
  starts : t 0 terminal = []
  idle : ∀ n, t n req = none → t (n + 1) terminal = t n terminal
  put : ∀ n c, t n req = some c →
    (t (n + 1) ok = true ∧ t (n + 1) terminal = t n terminal ++ [c]) ∨
    (t (n + 1) ok = false ∧ t (n + 1) terminal = t n terminal)
  h : t 0 req = some 'h'
  i : t 1 req = some 'i'
  stops : ∀ n, t (n + 2) req = none

theorem run_iff (m : Structure Sig (Trace Sig)) :
    Holds m stmts (system.W ∪ system.solution.S) ↔ Run m.behavior := by
  unfold_hello
  constructor
  · rintro ⟨starts, step, h, i, stops⟩
    exact ⟨starts, fun n => (step n).1, fun n => (step n).2, h, i, stops⟩
  · rintro ⟨starts, idle, put, h, i, stops⟩
    exact ⟨starts, fun n => ⟨idle n, put n⟩, h, i, stops⟩

/-! ## Level 1: the terminal in a run -/

namespace Run

variable {t : Trace Sig} (r : Run t)
include r

/-- After the first call, the terminal shows nothing or "h". -/
lemma at_one : t 1 terminal = [] ∨ t 1 terminal = ['h'] := by
  rcases r.put 0 'h' r.h with ⟨_, h⟩ | ⟨_, h⟩
  · right
    rw [h, r.starts]
    rfl
  · left
    rw [h, r.starts]

/-- After the second call, the terminal shows a part of "hi". -/
lemma at_two :
    t 2 terminal = [] ∨ t 2 terminal = ['h'] ∨ t 2 terminal = ['i'] ∨
    t 2 terminal = ['h', 'i'] := by
  rcases r.put 1 'i' r.i with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases r.at_one with h₁ | h₁ <;>
    simp [h, h₁]

/-- After the second call, the terminal does not change. -/
lemma after_two (n : Nat) : t (n + 2) terminal = t 2 terminal := by
  induction n with
  | zero => rfl
  | succ n ih => exact (r.idle (n + 2) (r.stops n)).trans ih

lemma subseq (n : Nat) :
    t n terminal = [] ∨ t n terminal = ['h'] ∨ t n terminal = ['i'] ∨
    t n terminal = ['h', 'i'] := by
  match n with
  | 0 => exact .inl r.starts
  | 1 => rcases r.at_one with h | h <;> simp [h]
  | n + 2 =>
    rw [r.after_two n]
    exact r.at_two

/-- If each call succeeds, the terminal shows "hi" from instant 2. -/
lemma shows (works : ∀ n, t n req ≠ none → t (n + 1) ok = true) (n : Nat) :
    t (n + 2) terminal = ['h', 'i'] := by
  have ok₁ := works 0 (by simp [r.h])
  have ok₂ := works 1 (by simp [r.i])
  rw [r.after_two n]
  rcases r.put 0 'h' r.h with ⟨_, h₁⟩ | ⟨bad, _⟩
  · rcases r.put 1 'i' r.i with ⟨_, h₂⟩ | ⟨bad, _⟩
    · rw [h₂, h₁, r.starts]
      rfl
    · simp [ok₂] at bad
  · simp [ok₁] at bad

end Run

/-! ## Two traces for the hygiene checks -/

/-- The interpretation of informal statements. The example has none. -/
def noInformal : Interpretation Sig (Trace Sig) :=
  fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-- The run in which each call succeeds. -/
def happy : Trace Sig := fun n p =>
  match p with
  | terminal => if n = 0 then [] else if n = 1 then ['h'] else ['h', 'i']
  | ok => true
  | req => if n = 0 then some 'h' else if n = 1 then some 'i' else none
  | pc => n

theorem happy_run : Run happy where
  starts := rfl
  idle := by
    intro n
    rcases n with _ | _ | n <;> simp [happy]
  put := by
    intro n c
    rcases n with _ | _ | n <;> simp [happy]
  h := rfl
  i := rfl
  stops := by
    intro n
    simp [happy]

/-- A trace in which the program makes no call. -/
def silent : Trace Sig := fun n p =>
  match p with
  | terminal => []
  | ok => true
  | req => none
  | pc => n

/-! ## Level 1: the claim -/

theorem system_consistent (i : Interpretation Sig (Trace Sig)) :
    system.solution.ConsistentAt system i :=
  ⟨happy, (run_iff _).mpr happy_run⟩

/-- `W` alone does not give `R`: in `silent` the output works, but the
terminal does not show "hi". -/
theorem system_nonVacuous : system.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, silent⟩, ?_, ?_⟩
  · unfold_hello
    simp [silent]
  · unfold_hello
    simp [silent]

theorem system_adequate : system.solution.Adequate (B := Trace Sig) system := by
  intro i q hq b hm
  have r := (run_iff ⟨i, b⟩).mp hm
  simp only [system, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · unfold_hello
    exact r.subseq
  · unfold_hello
    intro works
    exact ⟨2, fun n => by rw [Nat.add_comm]; exact r.shows works n⟩

/-! ## Level 2: `W` and `S` in ordinary Lean -/

/-- What `W` and `S` of `program` say about a trace, without LTL. -/
structure Exec (t : Trace Sig) : Prop where
  starts : t 0 pc = 0
  advances : ∀ n, t (n + 1) pc = t n pc + 1
  statement0 : ∀ n, t n pc = 0 → t n req = some 'h'
  statement1 : ∀ n, t n pc = 1 → t n req = some 'i'
  noMoreCalls : ∀ n, 2 ≤ t n pc → t n req = none

theorem exec_iff (m : Structure Sig (Trace Sig)) :
    Holds m stmts (program.W ∪ program.solution.S) ↔ Exec m.behavior := by
  unfold_hello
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

theorem happy_exec : Exec happy where
  starts := rfl
  advances := fun _ => rfl
  statement0 := by
    intro n h
    simp_all [happy]
  statement1 := by
    intro n h
    simp_all [happy]
  noMoreCalls := by
    intro n h
    rcases n with _ | _ | n
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp [happy]

/-! ## Level 2: the claim -/

theorem program_consistent (i : Interpretation Sig (Trace Sig)) :
    program.solution.ConsistentAt program i :=
  ⟨happy, (exec_iff _).mpr happy_exec⟩

/-- `W` alone does not give `R`: in `silent` the platform runs, but the
program makes no call. -/
theorem program_nonVacuous : program.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, silent⟩, ?_, ?_⟩
  · unfold_hello
    simp [silent]
  · unfold_hello
    simp [silent]

theorem program_adequate : program.solution.Adequate (B := Trace Sig) program := by
  intro i q hq b hm
  have e := (exec_iff ⟨i, b⟩).mp hm
  simp only [program, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · unfold_hello
    exact e.statement0 0 (e.pc_eq 0)
  · unfold_hello
    exact e.statement1 1 (e.pc_eq 1)
  · unfold_hello
    intro n
    exact e.noMoreCalls (n + 2) (by rw [e.pc_eq]; exact Nat.le_add_left 2 n)

/-! ## The platform in the happy run -/

/-- With each informal statement read as true, the happy run satisfies the
statements that connect the model to the tool. -/
theorem tool_happy :
    Holds (⟨noInformal, happy⟩ : Structure Sig (Trace Sig)) stmts
      {↑Tool.harness, ↑Tool.c_semantics} := by
  unfold_hello
  simp [noInformal]

/-! ## Realizability

Each proof gives the behaviors that the definition asks for:

1. a behavior of the machine that satisfies `S`, with the same visible
   behavior of the environment;
2. for each such behavior of the machine, a hidden behavior of the
   environment that satisfies `W`. -/

/-- `t`, in which the machine makes the calls of the specification of
`system`. -/
def sayHi (t : Trace Sig) : Trace Sig := fun n p =>
  match p with
  | terminal => t n terminal
  | ok => t n ok
  | req => if n = 0 then some 'h' else if n = 1 then some 'i' else none
  | pc => t n pc

/-- What the terminal shows at each instant, if it obeys `stdout` for the
calls and the results in `t`. -/
def shown (t : Trace Sig) : Nat → List Char
  | 0 => []
  | n + 1 =>
    match t n req with
    | none => shown t n
    | some c => if t (n + 1) ok = true then shown t n ++ [c] else shown t n

/-- `t`, in which the terminal reacts to the calls of the machine. -/
def withTerminal (t : Trace Sig) : Trace Sig := fun n p =>
  match p with
  | terminal => shown t n
  | ok => t n ok
  | req => t n req
  | pc => t n pc

/-- `system` is realizable at each interpretation. The terminal is hidden from
the machine, so it is selected again: it shows what the machine wrote. -/
theorem system_realizable (i : Interpretation Sig (Trace Sig)) :
    system.solution.RealizableAt system i := by
  intro b _
  constructor
  · refine ⟨sayHi b, ?_, ?_⟩
    · intro n p hp
      obtain ⟨d, q⟩ := p; cases d <;> cases q <;> first | rfl | exact absurd (Finset.mem_filter.mp hp).2 (by decide)
    · unfold_hello
      simp [sayHi]
  · intro b' _ _
    refine ⟨withTerminal b', ?_, ?_⟩
    · intro n p hp
      obtain ⟨d, q⟩ := p; cases d <;> cases q <;> first | rfl | exact absurd rfl (Finset.mem_filter.mp hp).2
    · unfold_hello
      refine ⟨rfl, fun n => ⟨?_, ?_⟩⟩
      · intro h
        have h' : b' n req = none := h
        simp [withTerminal, shown, h']
      · intro c h
        have h' : b' n req = some c := h
        by_cases hok : b' (n + 1) ok = true <;> simp [withTerminal, shown, h', hok]

/-! ## The machine cannot make the domain knowledge false -/

/-- The terminal of `withTerminal t` obeys `stdout`. -/
theorem stdout_withTerminal (i : Interpretation Sig (Trace Sig)) (t : Trace Sig) :
    Holds (⟨i, withTerminal t⟩ : Structure Sig (Trace Sig)) stmts system.W := by
  unfold_hello
  refine ⟨rfl, fun n => ⟨?_, ?_⟩⟩
  · intro h
    have h' : t n req = none := h
    simp [withTerminal, shown, h']
  · intro c h
    have h' : t n req = some c := h
    by_cases hok : t (n + 1) ok = true <;> simp [withTerminal, shown, h', hok]

/-- The statements of the platform read the program counter only. -/
theorem platform_of_pc (i : Interpretation Sig (Trace Sig)) (t t' : Trace Sig)
    (h : ∀ n, t' n pc = t n pc)
    (ht : Holds (⟨i, t⟩ : Structure Sig (Trace Sig)) stmts program.W) :
    Holds (⟨i, t'⟩ : Structure Sig (Trace Sig)) stmts program.W := by
  unfold_hello
  simpa [h] using ht

/-- For a problem with the classes of `program` and a part of the domain
knowledge of the two steps: the machine cannot make the domain knowledge
false.

The machine sees the program counter, so the statements of the platform stay
true. The terminal is hidden from the machine, so it is selected again: it
shows what the machine wrote. -/
theorem world_envFeasible (P : Problem ctx stmts) {S : Solution K}
    (hW : P.W ⊆ system.W ∪ program.W)
    (hclass : P.phenomenonClass = programClass)
    (i : Interpretation Sig (Trace Sig))
    (b : Trace Sig)
    (hb : Holds (⟨i, b⟩ : Structure Sig (Trace Sig)) stmts program.W) :
    S.EnvFeasibleAt P i b := by
  intro b' hag _
  refine ⟨withTerminal b', ?_, ?_⟩
  · intro n p hp
    have hne : P.phenomenonClass p ≠ .eh := (Finset.mem_filter.mp hp).2
    rw [hclass] at hne
    obtain ⟨d, q⟩ := p; cases d <;> cases q <;> first | rfl | exact absurd rfl hne
  · have hpc : ∀ n, withTerminal b' n pc = b n pc := fun n =>
      (hag n pc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hclass]; rfl⟩)).symm
    exact Holds.mono hW ((holds_union _ _ _ _).mpr
      ⟨stdout_withTerminal i b', platform_of_pc i b _ hpc hb⟩)

/-- `t`, in which the machine executes the statements of the program. -/
def obey (t : Trace Sig) : Trace Sig := fun n p =>
  match p with
  | terminal => t n terminal
  | ok => t n ok
  | req => if t n pc = 0 then some 'h' else if t n pc = 1 then some 'i' else none
  | pc => t n pc

/-- `program` is realizable at each interpretation. `W` is about the program
counter only, and the machine sees the program counter, so `W` stays true. -/
theorem program_realizable (i : Interpretation Sig (Trace Sig)) :
    program.solution.RealizableAt program i := by
  intro b hW
  constructor
  · refine ⟨obey b, ?_, ?_⟩
    · intro n p hp
      obtain ⟨d, q⟩ := p; cases d <;> cases q <;> first | rfl | exact absurd (Finset.mem_filter.mp hp).2 (by decide)
    · unfold_hello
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
    unfold_hello
    simpa [hpc] using hW

/-! ## The problem with the statements of the program -/

/-- The statements of the program are adequate for `endToEnd`: with the
platform they give the calls, and the calls with the terminal give what the
terminal shows. -/
theorem endToEnd_adequate : program.solution.Adequate (B := Trace Sig) endToEnd := by
  intro i r hr b h
  rw [holds_union] at h
  exact system_adequate i r hr b ((holds_union _ _ _ _).mpr
    ⟨h.1.mono (by decide), fun k hk => program_adequate i k hk b
      ((holds_union _ _ _ _).mpr ⟨h.1.mono (by decide), h.2⟩)⟩)

/-- `W` alone does not give `R`: in `silent` the output works and the
platform runs, but the terminal does not show "hi". -/
theorem endToEnd_nonVacuous : endToEnd.NonVacuous (B := Trace Sig) := by
  refine ⟨⟨noInformal, silent⟩, ?_, ?_⟩
  · unfold_hello
    simp [silent]
  · unfold_hello
    simp [silent]

end HelloWorld
