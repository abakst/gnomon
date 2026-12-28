module

public import Examples.HelloWorld.Model
import DarkCorners.Alloy.Bridge
import Examples.HelloWorld.AlloyWitnesses

/-!
# hello_world: the proofs of the system level

The proofs about the problem of the computer. A reviewer does not need to read
this file. Lean checks it, and `Examples.HelloWorld` uses only the theorems
with the names `calls_…`.

The structure `Run` says what `W` and `S` mean for a trace in ordinary Lean.
The theorem `run_iff` proves that the structure and the formulas are
equivalent.
-/

open DarkCorners

namespace HelloWorld

/-- Unfold the formulas of this file: the lists of keys of a problem, the
tables, and the formulas. -/
local macro "unfold_hello" : tactic => `(tactic|
  unfold_ltl [endToEnd, calls,
    holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, Terminal.stmt, Calls.stmt, Shown.stmt,
    startsEmpty, idleKeeps, putchar,
    Nat.add_comm 2] at *)

/-! ## The computer: `W` and `S` in ordinary Lean -/

/-- What `W` and `S` of `endToEnd` say about a trace, without LTL. -/
public structure Run (t : Trace Sig) : Prop where
  starts : t 0 terminal = []
  idle : ∀ n, t n req = none → t (n + 1) terminal = t n terminal
  put : ∀ n c, t n req = some c →
    (t (n + 1) ok = true ∧ t (n + 1) terminal = t n terminal ++ [c]) ∨
    (t (n + 1) ok = false ∧ t (n + 1) terminal = t n terminal)
  h : t 0 req = some 'h'
  i : t 1 req = some 'i'
  stops : ∀ n, t (n + 2) req = none

public theorem run_iff (m : Structure Sig (Trace Sig)) :
    Holds m ctx.stmts (endToEnd.W ∪ calls.S) ↔ Run m.behavior := by
  unfold_hello
  constructor
  · rintro ⟨starts, step, h, i, stops⟩
    exact ⟨starts, fun n => (step n).1, fun n => (step n).2, h, i, stops⟩
  · rintro ⟨starts, idle, put, h, i, stops⟩
    exact ⟨starts, fun n => ⟨idle n, put n⟩, h, i, stops⟩

/-- What the calls say about a trace, without LTL. -/
public theorem calls_iff (m : Structure Sig (Trace Sig)) :
    Holds m ctx.stmts calls.S ↔ m.behavior 0 req = some 'h' ∧ m.behavior 1 req = some 'i' ∧
      ∀ n, m.behavior (n + 2) req = none := by
  unfold_hello

/-! ## The computer: the terminal in a run -/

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
@[expose] public def noInformal {S : Signature} : Interpretation S (Trace S) :=
  fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-- The run in which each call succeeds. -/
@[expose] public def happy : Trace Sig := fun n p =>
  match p with
  | terminal => if n = 0 then [] else if n = 1 then ['h'] else ['h', 'i']
  | ok => true
  | req => if n = 0 then some 'h' else if n = 1 then some 'i' else none

public theorem happy_run : Run happy where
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

/-- A trace in which the computer makes no call. -/
@[expose] public def silent : Trace Sig := fun _ p =>
  match p with
  | terminal => []
  | ok => true
  | req => none

/-! ## The computer: the claim -/

/-- `W` alone does not give `R`. Alloy found the behavior, and Lean checks
it: `AlloyWitnesses.hello_world_nonvacuous`. In it, `shows_hi` is false. -/
public theorem endToEnd_nonVacuous : endToEnd.NonVacuous (B := Trace Sig) :=
  Alloy.Module.problem_nonvacuous AlloyWitnesses.hello_world_nonvacuous_found

public theorem calls_adequate : calls.Adequate (B := Trace Sig) endToEnd := by
  intro i q hq b hm
  have r := (run_iff ⟨i, b⟩).mp hm
  simp only [endToEnd, Keys.mem_insert, Keys.mem_singleton] at hq
  rcases hq with rfl | rfl
  · unfold_hello
    exact r.subseq
  · unfold_hello
    intro works
    exact ⟨2, fun n => by rw [Nat.add_comm]; exact r.shows works n⟩

/-! ## The terminal can follow the computer -/

/-- What the terminal shows at each instant, if it obeys `stdout` for the
calls and the results in `t`. -/
@[expose] public def shown (t : Trace Sig) : Nat → List Char
  | 0 => []
  | n + 1 =>
    match t n req with
    | none => shown t n
    | some c => if t (n + 1) ok = true then shown t n ++ [c] else shown t n

/-- `t`, in which the terminal reacts to the calls of the machine. -/
@[expose] public def withTerminal (t : Trace Sig) : Trace Sig := fun n p =>
  match p with
  | terminal => shown t n
  | ok => t n ok
  | req => t n req

/-- The computer cannot make the domain knowledge false. The terminal is
hidden from the machine, so it is selected again: it shows what the machine
wrote. That the computer can make the calls has no proof here: the
development gets it from the level below. -/
public theorem calls_envFeasible (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (_ : Holds (⟨i, b⟩ : Structure Sig (Trace Sig)) ctx.stmts endToEnd.W) :
    calls.EnvFeasibleAt endToEnd i b := by
  intro b' _ _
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

end HelloWorld
