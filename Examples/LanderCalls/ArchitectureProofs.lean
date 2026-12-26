import Examples.LanderCalls.Architecture
import Examples.LanderCalls.Proofs

/-!
# lander with calls: the proofs of the architecture level

The proofs about the problem of the flight software and its two parts. A
reviewer does not need to read this file.

- `run`: the ghost of the function part, as a function of the calls.
- `EngineW`, `ClockW`, `SlowDescent`, `FunctionB`, `TimingB`, `WaitsAtTick`:
  the statements in ordinary Lean.
- `latch_design`, `filter_design`: obligation 1 of the join. The two designed
  behaviors and the domain knowledge give the design.
- `machine`: a software that makes one pass in each period. It gives
  obligation 2 of the join, and the behavior that shows that the end-to-end
  claim is not empty.
-/

open DarkCorners

namespace LanderCalls.Architecture

open Lander (Surface NaiveWorld ReviewedWorld Requirements noInformal)

abbrev M := Structure Sig (Trace Sig)

local macro "unfold_architecture" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    newStmts, Table.sum, Engine.stmt, World.stmt, Wrong.stmt,
      cutoffOnCall, cutoffOnlyOnCall, slowDescent, worldWaits] at *)

/-- Unfold the statements of the function part, in its context. -/
local macro "unfold_function" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, FunctionPart.functionStmt, prohibition, passComplete] at *)

/-- Unfold the statements of the timing part, in its context. -/
local macro "unfold_timing" : tactic => `(tactic|
  unfold_ltl [holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, TimingPart.clockStmt, TimingPart.timingStmt,
    Architecture.ticksRecur, Architecture.room, waitsAtTick, inPeriod, passesRecur] at *)

/-- The behavior of the system level that a behavior of this level gives. -/
abbrev system (t : Trace Sig) : Trace Lander.Sig :=
  Restrict.restrict diagramRefinement.hom t

/-! ## The ghost as a function of the calls -/

/-- The ghost before moment `n`: `c` gives the call of each moment, and `sv`
and `lv` the values of `sensor` and `low`. -/
def run (keep : Bool) (c : Nat → Call) (sv lv : Nat → Bool) : Nat → St
  | 0 => {}
  | n + 1 => St.next keep (run keep c sv lv n) (c n) (sv n) (lv n)

/-- The ghost of a behavior. -/
abbrev ghost (keep : Bool) (t : Trace Sig) : Nat → St :=
  run keep (t · call) (t · sensor) (t · low)

/-- What the function part sees of a behavior of this level. -/
abbrev functionView (t : Trace Sig) : Trace FunctionPart.Sig :=
  Restrict.restrict FunctionPart.diagramRefinement.hom t

/-- What the timing part sees of a behavior of this level. -/
abbrev timingView (t : Trace Sig) : Trace TimingPart.Sig :=
  Restrict.restrict TimingPart.diagramRefinement.hom t

theorem ghist_latch (t : Trace Sig) : ghist latchStep (functionView t) = ghost true t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

theorem ghist_filter (t : Trace Sig) : ghist filterStep (functionView t) = ghost false t := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

section
variable {keep : Bool} {c : Nat → Call} {sv lv : Nat → Bool}

/-- `seen` is true only after a call of `read_sensor` that returned true. For
the filtering design, the call is in the same pass. -/
theorem run_seen : ∀ n, (run keep c sv lv n).seen = true →
    ∃ k < n, c k = .read_sensor ∧ sv k = true ∧
      (keep = false → ∀ j, k < j → j < n → c j ≠ .wait_period) := by
  intro n
  induction n with
  | zero => intro h; exact Bool.noConfusion (show false = true from h)
  | succ n ih =>
    intro h
    have later : (run keep c sv lv n).seen = true → c n ≠ .wait_period →
        ∃ k < n + 1, c k = .read_sensor ∧ sv k = true ∧
          (keep = false → ∀ j, k < j → j < n + 1 → c j ≠ .wait_period) := by
      intro hs hn
      obtain ⟨k, hk, hc, hv, hw⟩ := ih hs
      refine ⟨k, by omega, hc, hv, fun hkeep j hj hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h' | rfl
      · exact hw hkeep j hj h'
      · exact hn
    simp only [run] at h
    cases hc : c n <;> simp only [hc, St.next] at h
    · exact later h (by simp [hc])
    · simp only [Bool.and_eq_true] at h
      obtain ⟨k, hk, hc', hv, _⟩ := ih h.2
      exact ⟨k, by omega, hc', hv, fun hkeep => absurd h.1 (by simp [hkeep])⟩
    · rcases Bool.or_eq_true _ _ ▸ h with hs | hv
      · exact later hs (by simp [hc])
      · exact ⟨n, by omega, hc, hv, fun _ j hj hj' => by omega⟩
    · exact later h (by simp [hc])
    · exact later h (by simp [hc])

/-- `low` is true only after a call of `below_40m` that returned true. For
the filtering design, the call is in the same pass. -/
theorem run_low : ∀ n, (run keep c sv lv n).low = true →
    ∃ k < n, c k = .below_40m ∧ lv k = true ∧
      (keep = false → ∀ j, k < j → j < n → c j ≠ .wait_period) := by
  intro n
  induction n with
  | zero => intro h; exact Bool.noConfusion (show false = true from h)
  | succ n ih =>
    intro h
    have later : (run keep c sv lv n).low = true → c n ≠ .wait_period →
        ∃ k < n + 1, c k = .below_40m ∧ lv k = true ∧
          (keep = false → ∀ j, k < j → j < n + 1 → c j ≠ .wait_period) := by
      intro hs hn
      obtain ⟨k, hk, hc, hv, hw⟩ := ih hs
      refine ⟨k, by omega, hc, hv, fun hkeep j hj hj' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h' | rfl
      · exact hw hkeep j hj h'
      · exact hn
    simp only [run] at h
    cases hc : c n <;> simp only [hc, St.next] at h
    · exact later h (by simp [hc])
    · simp only [Bool.and_eq_true] at h
      obtain ⟨k, hk, hc', hv, _⟩ := ih h.2
      exact ⟨k, by omega, hc', hv, fun hkeep => absurd h.1 (by simp [hkeep])⟩
    · exact later h (by simp [hc])
    · exact ⟨n, by omega, hc, h, fun _ j hj hj' => by omega⟩
    · exact later h (by simp [hc])

/-- `cut` is true only after a call of `engine_cutoff`. -/
theorem run_cut : ∀ n, (run keep c sv lv n).cut = true → ∃ k < n, c k = .engine_cutoff := by
  intro n
  induction n with
  | zero => intro h; exact Bool.noConfusion (show false = true from h)
  | succ n ih =>
    intro h
    have later : (run keep c sv lv n).cut = true → ∃ k < n + 1, c k = .engine_cutoff := fun hs => by
      obtain ⟨k, hk, hc⟩ := ih hs
      exact ⟨k, by omega, hc⟩
    simp only [run] at h
    cases hc : c n <;> simp only [hc, St.next] at h
    · exact later h
    · exact absurd h (by decide)
    · exact later h
    · exact later h
    · exact ⟨n, by omega, hc⟩

/-- In a pass that starts at `w`: `readSensor` is true only after a call of
`read_sensor` in the pass. -/
theorem run_readSensor {w : Nat} (hw : c w = .wait_period) : ∀ n, w < n →
    (∀ j, w < j → j < n → c j ≠ .wait_period) → (run keep c sv lv n).readSensor = true →
      ∃ k, w < k ∧ k < n ∧ c k = .read_sensor := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hlt hno h
    simp only [run] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · have later : (run keep c sv lv n).readSensor = true →
          ∃ k, w < k ∧ k < n + 1 ∧ c k = .read_sensor := fun hs => by
        obtain ⟨k, hk, hk', hc⟩ := ih hlt' (fun j hj hj' => hno j hj (by omega)) hs
        exact ⟨k, hk, by omega, hc⟩
      cases hc : c n <;> simp only [hc, St.next] at h
      · exact later h
      · exact absurd hc (hno n hlt' (by omega))
      · exact ⟨n, hlt', by omega, hc⟩
      · exact later h
      · exact later h
    · simp only [hw, St.next] at h
      exact absurd h (by decide)

/-- In a pass that starts at `w`: `readRadar` is true only after a call of
`below_40m` in the pass, and `low` is what the last one returned. -/
theorem run_readRadar {w : Nat} (hw : c w = .wait_period) : ∀ n, w < n →
    (∀ j, w < j → j < n → c j ≠ .wait_period) → (run keep c sv lv n).readRadar = true →
      ∃ k, w < k ∧ k < n ∧ c k = .below_40m ∧ (run keep c sv lv n).low = lv k := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hlt hno h
    simp only [run] at h ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · have later : (run keep c sv lv n).readRadar = true →
          ∃ k, w < k ∧ k < n + 1 ∧ c k = .below_40m ∧ (run keep c sv lv n).low = lv k := fun hs => by
        obtain ⟨k, hk, hk', hc, hl⟩ := ih hlt' (fun j hj hj' => hno j hj (by omega)) hs
        exact ⟨k, hk, by omega, hc, hl⟩
      cases hc : c n <;> simp only [hc, St.next] at h ⊢
      · exact later h
      · exact absurd hc (hno n hlt' (by omega))
      · exact later h
      · exact ⟨n, hlt', by omega, hc, rfl⟩
      · exact later h
    · simp only [hw, St.next] at h
      exact absurd h (by decide)

/-- After a call of `read_sensor` that returned true, `seen` is true to the
end of the pass. -/
theorem run_seen_of {k : Nat} (hk : c k = .read_sensor) (hv : sv k = true) : ∀ n, k < n →
    (∀ j, k < j → j < n → c j ≠ .wait_period) → (run keep c sv lv n).seen = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hlt hno
    simp only [run]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · have hs := ih hlt' (fun j hj hj' => hno j hj (by omega))
      cases hc : c n <;> simp only [St.next, hs, Bool.true_or]
      exact absurd hc (hno n hlt' (by omega))
    · simp only [hk, St.next, hv, Bool.or_true]

/-- The latching design keeps a report of any age: `seen` does not go back. -/
theorem run_seen_stays (n : Nat) (h : (run true c sv lv n).seen = true) :
    ∀ k, (run true c sv lv (n + k)).seen = true := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    change (St.next true (run true c sv lv (n + k)) (c (n + k)) (sv (n + k)) (lv (n + k))).seen = true
    cases c (n + k) <;> simp [St.next, ih]

/-- The filtering design forgets the report at `wait_period`. -/
theorem run_seen_forgets (n : Nat) (h : c n = .wait_period) :
    (run false c sv lv (n + 1)).seen = false := by
  simp [run, h, St.next]

end

/-! ## The statements in ordinary Lean -/

/-- The engines: `Engine`. -/
structure EngineW (t : Trace Sig) : Prop where
  onCall : ∀ n, t n call = Call.engine_cutoff → ∀ k, t (n + k) cutoff = true
  onlyOnCall : ∀ n, (∀ k ≤ n, ¬t k call = Call.engine_cutoff) → t n cutoff = false

/-- The clock: `Clock`. -/
structure ClockW (t : Trace Sig) : Prop where
  recur : ∀ n, ∃ k, t (n + k) tick = true
  room : ∀ n, t n tick = true →
    t (n + 1) tick = false ∧ t (n + 2) tick = false ∧ t (n + 3) tick = false

/-- The lander against the clock: `World.slow_descent`. -/
def SlowDescent (t : Trace Sig) : Prop :=
  ∀ n, t n deploying = true →
    ∀ k, (∀ j ≤ k, ¬t (n + j) tick = true) → t (n + k) low = false

/-- The designed behavior of the timing part: `Timing.in_period` and
`Timing.passes_recur`. -/
structure TimingB (t : Trace Sig) : Prop where
  inPeriod : ∀ n, t n call = Call.read_sensor ∨ t n call = Call.below_40m ∨
      t n call = Call.engine_cutoff →
    ∀ k, (∀ j ≤ k, ¬t (n + j) call = Call.wait_period) → t (n + k) tick = false
  recur : ∀ n, ∃ k, t (n + k) call = Call.wait_period

/-- The specification of the timing part: `Timing.waits_at_tick`. -/
def WaitsAtTick (t : Trace Sig) : Prop :=
  ∀ n, t n tick = true → t n call = Call.wait_period

/-- The function part, for a design: what a call needs from the ghost. -/
structure FunctionB (keep : Bool) (t : Trace Sig) : Prop where
  cutNeeds : ∀ n, t n call = Call.engine_cutoff →
    (ghost keep t n).seen = true ∧ (ghost keep t n).low = true
  pass : ∀ n, t n call = Call.wait_period →
    (ghost keep t n).readSensor = true ∧ (ghost keep t n).readRadar = true ∧
      ((ghost keep t n).seen = true ∧ (ghost keep t n).low = true → (ghost keep t n).cut = true)

section
variable (m : M)

/-- Statements of the system level are true in a behavior of this level
exactly when they are true in its restriction. -/
theorem lifted_iff (ks : List LanderCalls.ctx.K) :
    Holds m ctx.stmts (ks.map refinement.key) ↔
      Holds (⟨m.interpretation.restrict diagramRefinement.hom, system m.behavior⟩ : LanderCalls.M)
        LanderCalls.ctx.stmts ks :=
  refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

theorem engine_iff :
    Holds m ctx.stmts {↑Engine.cutoff_on_call, ↑Engine.cutoff_only_on_call} ↔ EngineW m.behavior := by
  unfold_architecture
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- Statements of the function part are true in a behavior of this level
exactly when they are true in what the part sees of it. -/
theorem function_lifted (ks : List FunctionPart.ctx.K) :
    Holds m ctx.stmts (ks.map FunctionPart.refinement.key) ↔
      Holds (⟨m.interpretation.restrict FunctionPart.diagramRefinement.hom,
          functionView m.behavior⟩ : Structure FunctionPart.Sig (Trace FunctionPart.Sig))
        FunctionPart.ctx.stmts ks :=
  FunctionPart.refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

/-- The same for the timing part. -/
theorem timing_lifted (ks : List TimingPart.ctx.K) :
    Holds m ctx.stmts (ks.map TimingPart.refinement.key) ↔
      Holds (⟨m.interpretation.restrict TimingPart.diagramRefinement.hom,
          timingView m.behavior⟩ : Structure TimingPart.Sig (Trace TimingPart.Sig))
        TimingPart.ctx.stmts ks :=
  TimingPart.refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

theorem clock_iff : Holds m ctx.stmts {↑Clock.ticks_recur, ↑Clock.room} ↔ ClockW m.behavior := by
  have e : ({↑Clock.ticks_recur, ↑Clock.room} : List ctx.K) =
      ({↑Clock.ticks_recur, ↑Clock.room} : List TimingPart.ctx.K).map TimingPart.refinement.key := by
    decide
  rw [e, timing_lifted]
  unfold_timing
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem inside_iff : Holds m ctx.stmts insideControl ↔ EngineW m.behavior ∧ ClockW m.behavior := by
  have e : insideControl = ({↑Engine.cutoff_on_call, ↑Engine.cutoff_only_on_call} : List ctx.K) ∪
      {↑Clock.ticks_recur, ↑Clock.room} := by
    decide
  rw [e, holds_union, engine_iff, clock_iff]

theorem slow_iff : Holds m ctx.stmts {↑World.slow_descent} ↔ SlowDescent m.behavior := by
  unfold_architecture
  exact Iff.rfl

theorem timingB_iff : Holds m ctx.stmts timing.R ↔ TimingB m.behavior := by
  refine (timing_lifted m TimingPart.timing.R).trans ?_
  unfold TimingPart.timing
  unfold_timing
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem waits_iff : Holds m ctx.stmts timing.solution.S ↔ WaitsAtTick m.behavior := by
  refine (timing_lifted m TimingPart.timing.solution.S).trans ?_
  unfold TimingPart.timing.solution
  unfold_timing
  exact Iff.rfl

theorem latch_iff : Holds m ctx.stmts Naive.function.R ↔ FunctionB true m.behavior := by
  refine (function_lifted m FunctionPart.naive.R).trans ?_
  unfold FunctionPart.naive
  unfold_function
  simp only [ghist_latch]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem filter_iff : Holds m ctx.stmts Reviewed.function.R ↔ FunctionB false m.behavior := by
  refine (function_lifted m FunctionPart.reviewed.R).trans ?_
  unfold FunctionPart.reviewed
  unfold_function
  simp only [ghist_filter]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx} {S : Solution ctx.K}
    (h : ∀ m : M, Holds m ctx.stmts (P.W ∪ S.S) → Holds m ctx.stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

/-! ## Obligation 1 of the join: the two parts give the design -/

/-- The radar event stays. -/
theorem _root_.Lander.Surface.low_of_le {t : Trace Lander.Sig} (w : Surface t) {k n : Nat}
    (hk : t k Lander.low = true) (h : k ≤ n) : t n Lander.low = true := by
  induction h with
  | refl => exact hk
  | step _ ih => exact w.lowStays _ ih

/-- A shutdown has a call of `engine_cutoff` at that moment or before. -/
theorem EngineW.cut_before {t : Trace Sig} (e : EngineW t) {n : Nat} (h : t n cutoff = true) :
    ∃ k ≤ n, t k call = Call.engine_cutoff := by
  by_contra hne
  have hf := e.onlyOnCall n (fun k hk hc => hne ⟨k, hk, hc⟩)
  rw [hf] at h
  exact Bool.noConfusion h

/-- **Liveness.** If the sensor reports contact and the radar has sensed 40 m
from moment `n`, the engines are shut down at some moment. The timing part
gives a complete pass after `n`. In that pass, the function part reads the
two values and calls `engine_cutoff`. -/
theorem function_live {keep : Bool} {t : Trace Sig} (e : EngineW t) (f : FunctionB keep t)
    (b : TimingB t) (n : Nat) (hs : ∀ m, n ≤ m → t m sensor = true)
    (hl : ∀ m, n ≤ m → t m low = true) : ∃ k, t (n + k) cutoff = true := by
  classical
  obtain ⟨k₁, hw₁⟩ := b.recur n
  have ex : ∃ w, n + k₁ < w ∧ t w call = Call.wait_period := by
    obtain ⟨k₂, h₂⟩ := b.recur (n + k₁ + 1)
    exact ⟨n + k₁ + 1 + k₂, by omega, h₂⟩
  obtain ⟨hlt, hw₂⟩ := Nat.find_spec ex
  have hno : ∀ j, n + k₁ < j → j < Nat.find ex → t j call ≠ Call.wait_period :=
    fun j hj hj' hc => Nat.find_min ex hj' ⟨hj, hc⟩
  obtain ⟨hrs, hrr, hcut⟩ := f.pass _ hw₂
  obtain ⟨a, ha, ha', hca⟩ := run_readSensor (c := (t · call)) hw₁ _ hlt hno hrs
  obtain ⟨r, hr, hr', hcr, hlow⟩ := run_readRadar (c := (t · call)) hw₁ _ hlt hno hrr
  have hseen := run_seen_of (keep := keep) (c := (t · call)) (sv := (t · sensor))
    (lv := (t · low)) hca (hs a (by omega)) _ ha' (fun j hj hj' => hno j (by omega) hj')
  have hc := hcut ⟨hseen, by rw [hlow]; exact hl r (by omega)⟩
  obtain ⟨kc, _, hkc⟩ := run_cut _ hc
  exact ⟨kc, by rw [Nat.add_comm]; exact e.onCall kc hkc n⟩

/-- With the naive `W`, the calls of the latching design and the timing give
the latching design. The safety part does not use the timing. -/
theorem latch_design {t : Trace Sig} (w : NaiveWorld (system t)) (e : EngineW t)
    (f : FunctionB true t) (b : TimingB t) : LatchDesign (system t) where
  onlyLow n hc := by
    obtain ⟨k, hk, hcut⟩ := e.cut_before hc
    obtain ⟨j, hj, _, hlow, _⟩ := run_low k (f.cutNeeds k hcut).2
    exact w.surface.low_of_le hlow (by omega)
  waits n hno := by
    by_contra hc
    obtain ⟨k, hk, hcut⟩ := e.cut_before (t := t) (n := n) (Bool.of_not_eq_false hc)
    obtain ⟨j, hj, _, hs, _⟩ := run_seen k (f.cutNeeds k hcut).1
    exact hno j (by omega) hs
  later n h := by
    have hl := w.onlyContact n h.1
    exact function_live e f b n
      (fun m hm => w.surface.contact m (w.surface.landed_of_le hl hm))
      (fun m hm => w.surface.low m (w.surface.landed_of_le hl hm))

/-- **Safety of the filtering design.** With the reviewed `W`, a shutdown is
on the surface. The two reads are in one pass, the pass is in one period
(the timing part), and the radar does not sense 40 m in the period of a false
report (`World.slow_descent`). -/
theorem filter_safe {t : Trace Sig} (w : ReviewedWorld (system t)) (e : EngineW t)
    (x : SlowDescent t) (f : FunctionB false t) (b : TimingB t) (n : Nat)
    (hc : t n cutoff = true) : t n landed = true := by
  obtain ⟨k, hk, hcut⟩ := e.cut_before hc
  obtain ⟨hseen, hlow⟩ := f.cutNeeds k hcut
  obtain ⟨n₁, h₁, hc₁, hs₁, hw₁⟩ := run_seen k hseen
  obtain ⟨n₂, h₂, hc₂, hl₂, hw₂⟩ := run_low k hlow
  have landed₁ : t n₁ landed = true := by
    by_contra hl
    have hdep : t n₁ deploying = true := w.spurious n₁ ⟨hs₁, Bool.of_not_eq_true hl⟩
    rcases Nat.lt_or_ge n₂ n₁ with hlt | hge
    · have := w.high n₁ hdep
      rw [w.surface.low_of_le hl₂ (Nat.le_of_lt hlt)] at this
      exact Bool.noConfusion this
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      have notick : ∀ j ≤ d, ¬t (n₁ + j) tick = true := fun j hj ht => by
        have := b.inPeriod n₁ (.inl hc₁) j (fun i hi hwait => by
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · rw [Nat.add_zero, hc₁] at hwait
            exact Call.noConfusion hwait
          · exact hw₁ rfl (n₁ + i) (by omega) (by omega) hwait)
        rw [this] at ht
        exact Bool.noConfusion ht
      have := x n₁ hdep d notick
      rw [hl₂] at this
      exact Bool.noConfusion this
  exact w.surface.landed_of_le landed₁ (by omega)

/-- With the reviewed `W`, the calls of the filtering design and the timing
give the filtering design. -/
theorem filter_design {t : Trace Sig} (w : ReviewedWorld (system t)) (e : EngineW t)
    (x : SlowDescent t) (f : FunctionB false t) (b : TimingB t) : FilterDesign (system t) where
  only n hc := by
    have hl := filter_safe w e x f b n hc
    exact ⟨w.surface.low n hl, w.surface.contact n hl⟩
  later n h := by
    have hl : t n landed = true := by
      by_contra hl
      have := w.high n (w.spurious n ⟨h.1, Bool.of_not_eq_true hl⟩)
      rw [h.2] at this
      exact Bool.noConfusion this
    exact function_live e f b n
      (fun m hm => w.surface.contact m (w.surface.landed_of_le hl hm))
      (fun m hm => w.surface.low m (w.surface.landed_of_le hl hm))

/-- The clock and the specification of the timing part give its designed
behavior. -/
theorem timing_design {t : Trace Sig} (c : ClockW t) (s : WaitsAtTick t) : TimingB t where
  inPeriod n _ k hno := by
    by_contra ht
    exact hno k le_rfl (s _ (by simpa using ht))
  recur n := by
    obtain ⟨k, hk⟩ := c.recur n
    exact ⟨k, s _ hk⟩

/-! ## A software that makes one pass in each period

`machine` is the calls of a software: `wait_period` at each tick, then
`read_sensor`, then `below_40m`, then `engine_cutoff` if the ghost has `seen`
and `low`. `Clock.room` gives it the three moments after a tick. -/

section
variable (keep : Bool) (tk sv lv : Nat → Bool)

/-- The number of moments since the last tick, at most 4. It is 4 before the
first tick. -/
def pos : Nat → Nat
  | 0 => if tk 0 then 0 else 4
  | n + 1 => if tk (n + 1) then 0 else min (pos n + 1) 4

/-- The call at the position `p` of a period, with the ghost `g`. -/
def act (p : Nat) (g : St) : Call :=
  match p with
  | 0 => .wait_period
  | 1 => .read_sensor
  | 2 => .below_40m
  | 3 => if g.seen && g.low then .engine_cutoff else .none
  | _ => .none

/-- The ghost of the machine before moment `n`. -/
def mstate : Nat → St
  | 0 => {}
  | n + 1 => St.next keep (mstate n) (act (pos tk n) (mstate n)) (sv n) (lv n)

/-- The calls of the machine. -/
def machine (n : Nat) : Call :=
  act (pos tk n) (mstate keep tk sv lv n)

variable {keep tk sv lv}

/-- The ghost of the calls of the machine is the ghost that it calculates. -/
theorem run_machine : run keep (machine keep tk sv lv) sv lv = mstate keep tk sv lv := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, mstate, ih]; rfl

theorem pos_zero_iff (n : Nat) : pos tk n = 0 ↔ tk n = true := by
  cases n <;> simp only [pos] <;> split <;> simp_all

/-- A position below 4 has its tick. -/
theorem pos_tick : ∀ n, pos tk n < 4 → pos tk n ≤ n ∧ tk (n - pos tk n) = true := by
  intro n
  induction n with
  | zero =>
    simp only [pos]
    split <;> simp_all
  | succ n ih =>
    simp only [pos]
    split
    · next h => intro _; exact ⟨Nat.zero_le _, by simpa using h⟩
    · intro h
      have h' : pos tk n < 3 := by omega
      obtain ⟨hle, ht⟩ := ih (by omega)
      rw [Nat.min_eq_left (by omega)]
      refine ⟨by omega, ?_⟩
      rwa [show n + 1 - (pos tk n + 1) = n - pos tk n by omega]

/-- With room after a tick, the position goes from 0 to 3. After that it is 4
to the next tick. -/
theorem pos_next (room : ∀ n, tk n = true →
      tk (n + 1) = false ∧ tk (n + 2) = false ∧ tk (n + 3) = false) (n : Nat) :
    (pos tk n ≤ 2 → pos tk (n + 1) = pos tk n + 1) ∧
      (3 ≤ pos tk n → pos tk (n + 1) = 0 ∨ pos tk (n + 1) = 4) := by
  constructor
  · intro h
    obtain ⟨hle, ht⟩ := pos_tick (tk := tk) n (by omega)
    obtain ⟨r₁, r₂, r₃⟩ := room _ ht
    have hf : tk (n + 1) = false := by
      have e : n + 1 = n - pos tk n + (pos tk n + 1) := by omega
      rcases Nat.lt_or_ge (pos tk n) 1 with h0 | h1
      · rw [e, show pos tk n + 1 = 1 by omega]; exact r₁
      · rcases Nat.lt_or_ge (pos tk n) 2 with h1' | h2
        · rw [e, show pos tk n + 1 = 2 by omega]; exact r₂
        · rw [e, show pos tk n + 1 = 3 by omega]; exact r₃
    simp only [pos, hf, Bool.false_eq_true, ite_false]
    omega
  · intro h
    simp only [pos]
    split
    · exact .inl rfl
    · exact .inr (by omega)

/-- A pass is complete. -/
def Complete (g : St) : Prop :=
  g.readSensor = true ∧ g.readRadar = true ∧ (g.seen = true ∧ g.low = true → g.cut = true)

/-- What the ghost of the machine has at each position. -/
def MInv (p : Nat) (g : St) : Prop :=
  match p with
  | 1 => True
  | 2 => g.readSensor = true
  | 3 => g.readSensor = true ∧ g.readRadar = true
  | _ => Complete g

theorem MInv.step {p p' : Nat} {g : St} (h : MInv p g) (up : p ≤ 2 → p' = p + 1)
    (wrap : 3 ≤ p → p' = 0 ∨ p' = 4) (s l : Bool) : MInv p' (St.next keep g (act p g) s l) := by
  rcases p with _ | _ | _ | _ | p
  · rw [up (by omega)]; trivial
  · rw [up (by omega)]; rfl
  · rw [up (by omega)]; exact ⟨h, rfl⟩
  · have done : Complete (St.next keep g (act 3 g) s l) := by
      simp only [act]
      cases hc : g.seen && g.low
      · simp only [Bool.false_eq_true, ite_false, St.next]
        refine ⟨h.1, h.2, fun hsl => ?_⟩
        rw [hsl.1, hsl.2] at hc
        exact Bool.noConfusion hc
      · simp only [ite_true, St.next]
        exact ⟨h.1, h.2, fun _ => rfl⟩
    rcases wrap (by omega) with e | e <;> rw [e] <;> exact done
  · have done : Complete (St.next keep g (act (p + 4) g) s l) := h
    rcases wrap (by omega) with e | e <;> rw [e] <;> exact done

theorem minv (room : ∀ n, tk n = true →
      tk (n + 1) = false ∧ tk (n + 2) = false ∧ tk (n + 3) = false) :
    ∀ n, MInv (pos tk n) (mstate keep tk sv lv n) := by
  intro n
  induction n with
  | zero =>
    have done : Complete ({} : St) := ⟨rfl, rfl, fun h => Bool.noConfusion h.1⟩
    simp only [pos, mstate]
    split <;> exact done
  | succ n ih => exact ih.step (pos_next room n).1 (pos_next room n).2 _ _

end

/-! ## Behaviors from a world and calls -/

/-- The engines are shut down at moment `n`: a call of `engine_cutoff` is at
`n` or before. -/
def cutBy (c : Nat → Call) (n : Nat) : Bool :=
  (List.range (n + 1)).any fun k => c k == Call.engine_cutoff

theorem cutBy_iff (c : Nat → Call) (n : Nat) :
    cutBy c n = true ↔ ∃ k ≤ n, c k = Call.engine_cutoff := by
  simp [cutBy, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]

/-- The world of `w` (the lander, the legs, the radar, the clock), the calls
`c`, and engines that follow the calls. -/
def compose (w : Trace Sig) (c : Nat → Call) : Trace Sig := fun n p =>
  match p with
  | landed => w n landed
  | deploying => w n deploying
  | low => w n low
  | sensor => w n sensor
  | tick => w n tick
  | cutoff => cutBy c n
  | call => c n

/-- The phenomena of the world: all but the calls and the engines. -/
abbrev worldPhen : PhenSet Sig := {landed, deploying, low, sensor, tick}

theorem compose_agree (w : Trace Sig) (c : Nat → Call) : Trace.agree worldPhen w (compose w c) := by
  intro n p hp
  obtain ⟨d, q⟩ := p
  cases d <;> cases q <;> first | rfl | exact absurd hp (by decide)

theorem compose_engine (w : Trace Sig) (c : Nat → Call) : EngineW (compose w c) where
  onCall n h k := (cutBy_iff c (n + k)).mpr ⟨n, Nat.le_add_right n k, h⟩
  onlyOnCall n h := by
    by_contra hc
    obtain ⟨k, hk, hcall⟩ := (cutBy_iff c n).mp (Bool.of_not_eq_false hc)
    exact h k hk hcall

/-- Statements that read only the world are true of `b'` if they are true of
`b`, and the two have the same world. -/
theorem holds_of_agree {X : PhenSet Sig} {ks : List ctx.K}
    (hscope : ∀ k ∈ ks, (Scope.scope (ctx.stmts k) : PhenSet Sig) ⊆ X)
    {i : Interpretation Sig (Trace Sig)} {b b' : Trace Sig} (ag : Trace.agree X b b')
    (h : Holds (⟨i, b⟩ : M) ctx.stmts ks) : Holds (⟨i, b'⟩ : M) ctx.stmts ks :=
  fun k hk => (Formula.depends i (ctx.stmts k).statement b b'
    (Trace.agree_mono (hscope k hk) ag)).mp (h k hk)

/-- The machine, in a world with room after each tick, satisfies the
function part and the specification of the timing part. -/
theorem machine_spec (keep : Bool) (w : Trace Sig) (c : ClockW w) :
    FunctionB keep (compose w (machine keep (w · tick) (w · sensor) (w · low))) ∧
      WaitsAtTick (compose w (machine keep (w · tick) (w · sensor) (w · low))) := by
  have hg : ghost keep (compose w (machine keep (w · tick) (w · sensor) (w · low))) =
      mstate keep (w · tick) (w · sensor) (w · low) := run_machine
  have inv := minv (keep := keep) (sv := (w · sensor)) (lv := (w · low)) c.room
  refine ⟨⟨fun n h => ?_, fun n h => ?_⟩, fun n h => ?_⟩
  · rw [hg]
    change act (pos (w · tick) n) (mstate keep (w · tick) (w · sensor) (w · low) n) =
      Call.engine_cutoff at h
    generalize mstate keep (w · tick) (w · sensor) (w · low) n = g at h ⊢
    generalize pos (w · tick) n = p at h
    rcases p with _ | _ | _ | _ | p <;> simp only [act] at h
    · exact Call.noConfusion h
    · exact Call.noConfusion h
    · exact Call.noConfusion h
    · cases hs : g.seen <;> cases hl : g.low <;> simp [hs, hl] at h ⊢
    · exact Call.noConfusion h
  · rw [hg]
    change act (pos (w · tick) n) (mstate keep (w · tick) (w · sensor) (w · low) n) =
      Call.wait_period at h
    have hi := inv n
    generalize mstate keep (w · tick) (w · sensor) (w · low) n = g at h hi ⊢
    generalize pos (w · tick) n = p at h hi
    rcases p with _ | _ | _ | _ | p <;> simp only [act] at h
    · exact hi
    · exact Call.noConfusion h
    · exact Call.noConfusion h
    · split at h <;> exact Call.noConfusion h
    · exact Call.noConfusion h
  · change act (pos (w · tick) n) _ = Call.wait_period
    rw [(pos_zero_iff n).mpr h]
    rfl

/-! ## Relative consistency -/

/-- The classes of a problem whose machine is the flight software. -/
theorem class_of_machine {P : Problem ctx} (hm : P.machine = softwareMachine) (p : Phen) :
    P.phenomenonClass p = softwareClass p := by
  unfold Problem.phenomenonClass
  rw [hm, softwareClass_eq]

/-- Two behaviors with the same sensor, radar and clock are the same for the
software. -/
theorem agree_visible {P : Problem ctx} (hm : P.machine = softwareMachine) {b b' : Trace Sig}
    (h : ∀ n, b n sensor = b' n sensor ∧ b n low = b' n low ∧ b n tick = b' n tick) :
    Behavior.agree P.envVisible b b' := by
  intro n p hp
  have hc := (Finset.mem_filter.mp hp).2
  rw [class_of_machine hm] at hc
  obtain ⟨d, q⟩ := p
  cases d <;> cases q <;>
    first | exact (h n).1 | exact (h n).2.1 | exact (h n).2.2 | exact absurd hc (by decide)

theorem visible_eq {P : Problem ctx} (hm : P.machine = softwareMachine) {b b' : Trace Sig}
    (ag : Behavior.agree P.envVisible b b') (n : Nat) :
    b n sensor = b' n sensor ∧ b n low = b' n low ∧ b n tick = b' n tick :=
  ⟨ag n sensor (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [class_of_machine hm]; rfl⟩),
    ag n low (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [class_of_machine hm]; rfl⟩),
    ag n tick (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [class_of_machine hm]; rfl⟩)⟩

/-- A function part alone is relatively consistent: a software that makes no
call satisfies it, and the part has no domain knowledge. -/
theorem function_relativelyConsistent {P : Problem ctx} (hW : P.W = ∅)
    (hm : P.machine = softwareMachine) (keep : Bool) {Sol : Solution ctx.K}
    (hS : ∀ m : M, FunctionB keep m.behavior → Holds m ctx.stmts Sol.S)
    (i : Interpretation Sig (Trace Sig)) : Sol.RelativelyConsistentAt P i := by
  intro b _
  refine ⟨⟨compose b (fun _ => .none), agree_visible hm (fun n => ⟨rfl, rfl, rfl⟩),
      hS ⟨i, _⟩ ⟨fun n h => ?_, fun n h => ?_⟩⟩,
    fun b' _ _ => ⟨b', (Behavior.equiv _).refl _, by rw [hW]; exact (holds_empty _ _).mpr trivial⟩⟩
  · exact absurd (show Call.none = Call.engine_cutoff from h) (by decide)
  · exact absurd (show Call.none = Call.wait_period from h) (by decide)

/-- The timing part alone is relatively consistent: a software that only
calls `wait_period` at each tick satisfies it, and the clock does not read
the calls. -/
theorem timing_relativelyConsistent (i : Interpretation Sig (Trace Sig)) :
    timing.solution.RelativelyConsistentAt timing i := by
  intro b hW
  have c : ClockW b := (clock_iff ⟨i, b⟩).mp hW
  refine ⟨⟨compose b (fun n => if b n tick = true then .wait_period else .none),
      agree_visible rfl (fun n => ⟨rfl, rfl, rfl⟩), (waits_iff ⟨i, _⟩).mpr (fun n h => ?_)⟩,
    fun b' hag _ => ⟨b', (Behavior.equiv _).refl _, (clock_iff ⟨i, b'⟩).mpr ?_⟩⟩
  · simp [compose, show b n tick = true from h]
  · have e : ∀ n, b n tick = b' n tick := fun n => (visible_eq rfl hag n).2.2
    refine ⟨fun n => ?_, fun n h => ?_⟩
    · obtain ⟨k, hk⟩ := c.recur n
      exact ⟨k, show b' (n + k) tick = true by rw [← e]; exact hk⟩
    · have := c.room n (by rw [e]; exact h)
      rw [e, e, e] at this
      exact this

/-- **Obligation 2 of the join.** The software can satisfy the function part
and the timing part together: `machine` makes one pass in each period. The
proof uses `Clock.room`. With the two parts, the software cannot make the
domain knowledge false: the world does not read the calls, and the engines
follow them. -/
theorem software_relativelyConsistent {P : Problem ctx} (hm : P.machine = softwareMachine)
    {world : List ctx.K}
    (hW : Keys.Same P.W (world ∪ {↑Engine.cutoff_on_call, ↑Engine.cutoff_only_on_call}))
    (hscope : ∀ k ∈ world, (Scope.scope (ctx.stmts k) : PhenSet Sig) ⊆ worldPhen)
    (hclock : ({↑Clock.ticks_recur, ↑Clock.room} : List ctx.K) ⊆ world)
    (keep : Bool) {Sol : Solution ctx.K}
    (hS : ∀ m : M, FunctionB keep m.behavior → WaitsAtTick m.behavior → Holds m ctx.stmts Sol.S)
    (i : Interpretation Sig (Trace Sig)) : Sol.RelativelyConsistentAt P i := by
  intro b hb
  rw [holds_same _ _ hW, holds_union] at hb
  have c : ClockW b := (clock_iff ⟨i, b⟩).mp (hb.1.mono hclock)
  obtain ⟨hf, hw⟩ := machine_spec keep b c
  refine ⟨⟨compose b (machine keep (b · tick) (b · sensor) (b · low)),
    agree_visible hm (fun n => ⟨rfl, rfl, rfl⟩), hS ⟨i, _⟩ hf hw⟩, fun b' hag _ => ?_⟩
  refine ⟨compose b (b' · call), ?_, ?_⟩
  · intro n p hp
    have hc := (Finset.mem_filter.mp hp).2
    rw [class_of_machine hm] at hc
    have e := visible_eq hm hag n
    obtain ⟨d, q⟩ := p
    cases d <;> cases q <;>
      first | exact e.1.symm | exact e.2.1.symm | exact e.2.2.symm | rfl | exact absurd rfl hc
  · rw [holds_same _ _ hW, holds_union]
    exact ⟨holds_of_agree hscope (compose_agree b _) hb.1,
      (engine_iff ⟨i, _⟩).mpr (compose_engine b _)⟩

/-! ## The descent control can make the new statements true -/

/-- Ticks at each fourth moment, with a tick at moment `r`. -/
def period (r n : Nat) : Bool := decide (n % 4 = r % 4)

/-- `w` with the ticks `tk`. -/
def setTick (w : Trace Sig) (tk : Nat → Bool) : Trace Sig := fun n p =>
  match p with
  | landed => w n landed
  | deploying => w n deploying
  | low => w n low
  | sensor => w n sensor
  | tick => tk n
  | cutoff => w n cutoff
  | call => w n call

theorem clock_of_period {t : Trace Sig} {r : Nat} (h : ∀ n, t n tick = period r n) : ClockW t where
  recur n := ⟨(r % 4 + 4 - n % 4) % 4, by rw [h]; simp only [period, decide_eq_true_eq]; omega⟩
  room n hn := by
    rw [h] at hn
    simp only [h, period, decide_eq_true_eq, decide_eq_false_iff_not] at hn ⊢
    omega

open Classical in
/-- The first moment at which the radar has sensed 40 m, or 0. -/
noncomputable def firstLow (b : Trace Sig) : Nat :=
  if h : ∃ m, b m low = true then Nat.find h else 0

open Classical in
theorem firstLow_spec {b : Trace Sig} {m : Nat} (h : b m low = true) :
    b (firstLow b) low = true ∧ firstLow b ≤ m := by
  have ex : ∃ m, b m low = true := ⟨m, h⟩
  unfold firstLow
  rw [dite_eq_left_of_eq_true (eq_true ex)]
  exact ⟨Nat.find_spec ex, Nat.find_min' ex h⟩

/-- With a tick at the moment at which the radar senses 40 m, the radar does
not sense 40 m in a period that starts before that moment. -/
theorem slow_of_firstLow {b t : Trace Sig} (w : ReviewedWorld (system b))
    (hd : ∀ n, t n deploying = b n deploying) (hl : ∀ n, t n low = b n low)
    (ht : ∀ n, t n tick = period (firstLow b) n) : SlowDescent t := by
  intro n hdep k hno
  rw [hd] at hdep
  by_contra hlow
  have hlow' : b (n + k) low = true := by rw [← hl]; exact Bool.of_not_eq_false hlow
  obtain ⟨hspec, hle⟩ := firstLow_spec hlow'
  have hgt : n < firstLow b := by
    by_contra hge
    have hn : b n low = true := w.surface.low_of_le hspec (Nat.le_of_not_lt hge)
    have hh : b n low = false := w.high n hdep
    rw [hn] at hh
    exact Bool.noConfusion hh
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
  exact hno j (by omega) (by rw [ht, ← hj]; simp [period])

/-- The four phenomena of the system level that the lander controls. -/
abbrev landerPhen : PhenSet Sig := {landed, deploying, low, sensor}

theorem quiet_agree (b : Trace Sig) (tk : Nat → Bool) :
    Trace.agree landerPhen b (compose (setTick b tk) (fun _ => .none)) := by
  intro n p hp
  obtain ⟨d, q⟩ := p
  cases d <;> cases q <;> first | rfl | exact absurd hp (by decide)

/-- A behavior with other ticks, no calls and no shutdown is the same for the
descent control: it sees the sensor and the radar only. -/
theorem quiet_visible (P : Problem LanderCalls.ctx) (hm : P.machine = Lander.controlMachine)
    (b : Trace Sig) (tk : Nat → Bool) :
    Behavior.agree (P.lift refinement).envVisible b (compose (setTick b tk) (fun _ => .none)) := by
  intro n p hp
  have hc : diagram.classOf (diagramRefinement.fiber P.machine) p = .ev := (Finset.mem_filter.mp hp).2
  rw [hm, controlMachine_eq, controlClass_eq] at hc
  obtain ⟨d, q⟩ := p
  cases d <;> cases q <;> first | rfl | exact absurd hc (by decide)

/-- The obligation of `refineNarrow` about the parts that move to the
environment, for the naive development: the descent control can make the
statements about the engines and the clock true. -/
theorem naive_canSatisfy (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : M) ctx.stmts (Naive.endToEnd.lift refinement).W) :
    (⟨"naive_software", Naive.software.W⟩ : Solution ctx.K).SpecFeasibleAt
      (Naive.endToEnd.lift refinement) i b := by
  refine ⟨compose (setTick b (period 0)) (fun _ => .none), quiet_visible _ rfl b _, ?_⟩
  refine (holds_union _ _ _ _).mpr ⟨?_, ?_⟩
  · exact holds_of_agree (X := landerPhen) (by decide) (quiet_agree b _) hW
  · exact (inside_iff ⟨i, _⟩).mpr ⟨compose_engine _ _, clock_of_period (r := 0) fun _ => rfl⟩

/-- A behavior with other ticks, no calls and no shutdown is the same for the
environment of the descent control: the lander, the legs and the radar. -/
theorem quiet_controlled (P : Problem LanderCalls.ctx) (hm : P.machine = Lander.controlMachine)
    (b : Trace Sig) (tk : Nat → Bool) :
    Behavior.agree (P.lift refinement).envControlled b
      (compose (setTick b tk) (fun _ => .none)) := by
  intro n p hp
  have hc : diagram.classOf (diagramRefinement.fiber P.machine) p ∈ envControls :=
    (Finset.mem_filter.mp hp).2
  rw [hm, controlMachine_eq, controlClass_eq] at hc
  obtain ⟨d, q⟩ := p
  cases d <;> cases q <;> first | rfl | exact absurd hc (by decide)

/-- The obligation of `refineAssume` for the reviewed development: the
statements about the engines and the clock, and `World.slow_descent`, exclude
no behavior of the lander, the legs and the radar. The witness keeps these,
and it has a tick at the moment at which the radar senses 40 m. -/
theorem reviewed_conservative (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : M) ctx.stmts (Reviewed.endToEnd.lift refinement).W) :
    (⟨"reviewed_software", Reviewed.software.W⟩ : Solution ctx.K).ConservativeAt
      (Reviewed.endToEnd.lift refinement) i b := by
  have w := (reviewedW_iff _).mp ((lifted_iff ⟨i, b⟩ _).mp hW)
  have hW' := holds_of_agree (X := landerPhen) (by decide)
    (quiet_agree b (period (firstLow b))) hW
  refine ⟨compose (setTick b (period (firstLow b))) (fun _ => .none),
    quiet_controlled _ rfl b _, ?_⟩
  refine (holds_union _ _ _ _).mpr
    ⟨hW', (holds_union _ _ _ _).mpr ⟨(holds_union _ _ _ _).mpr ⟨hW', ?_⟩, ?_⟩⟩
  · exact (inside_iff ⟨i, _⟩).mpr ⟨compose_engine _ _, clock_of_period fun _ => rfl⟩
  · exact (slow_iff ⟨i, _⟩).mpr
      (slow_of_firstLow w (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

/-! ## The claims of the two developments -/

/-- A part whose specification has its designed behavior is adequate. -/
theorem self_adequate {P : Problem ctx} {S : Solution ctx.K} (h : P.R ⊆ S.S) :
    S.Adequate (B := Trace Sig) P :=
  fun _ r hr _ hm => ((holds_union _ _ _ _).mp hm).2 r (h hr)

/-- The timing part: the clock and `waits_at_tick` give its designed
behavior. -/
theorem timing_adequate : timing.solution.Adequate (B := Trace Sig) timing :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (timingB_iff m).mpr (timing_design ((clock_iff m).mp h.1) ((waits_iff m).mp h.2))

/-- **Obligation 1 of the join, naive development.** The domain knowledge of
the software and the designed behaviors of the two parts give the latching
design. -/
theorem naive_join_adequate :
    (Problem.designed "naive_software" Naive.parts).Adequate (B := Trace Sig) Naive.software :=
  adequate_of_holds fun m h => by
    obtain ⟨hW, hB⟩ := (holds_union _ _ _ _).mp h
    have hB' := (holds_biUnion m ctx.stmts fun j => (Naive.parts j).R).mp hB
    obtain ⟨hworld, hin⟩ := (holds_union _ _ _ _).mp hW
    obtain ⟨e, _⟩ := (inside_iff m).mp hin
    have w := (naiveW_iff _).mp ((lifted_iff m _).mp hworld)
    exact (lifted_iff m _).mpr ((latchDesign_iff _).mpr
      (latch_design w e ((latch_iff m).mp (hB' 0)) ((timingB_iff m).mp (hB' 1))))

/-- **Obligation 1 of the join, reviewed development.** The proof uses
`World.slow_descent` and the designed behavior of the timing part. -/
theorem reviewed_join_adequate :
    (Problem.designed "reviewed_software" Reviewed.parts).Adequate (B := Trace Sig)
      Reviewed.software :=
  adequate_of_holds fun m h => by
    obtain ⟨hW, hB⟩ := (holds_union _ _ _ _).mp h
    have hB' := (holds_biUnion m ctx.stmts fun j => (Reviewed.parts j).R).mp hB
    obtain ⟨hW', hslow⟩ := (holds_union _ _ _ _).mp hW
    obtain ⟨hworld, hin⟩ := (holds_union _ _ _ _).mp hW'
    obtain ⟨e, _⟩ := (inside_iff m).mp hin
    have w := (reviewedW_iff _).mp ((lifted_iff m _).mp hworld)
    exact (lifted_iff m _).mpr ((filterDesign_iff _).mpr
      (filter_design w e ((slow_iff m).mp hslow) ((filter_iff m).mp (hB' 0))
        ((timingB_iff m).mp (hB' 1))))

/-- The specifications of the two parts, as one list. -/
abbrev joined (name : String) (function : Solution ctx.K) : Solution ctx.K :=
  Solution.union name ![function, timing.solution]

theorem joined_holds (name : String) (function : Solution ctx.K) (m : M) :
    Holds m ctx.stmts (joined name function).S ↔
      Holds m ctx.stmts function.S ∧ Holds m ctx.stmts timing.solution.S := by
  unfold joined Solution.union
  rw [holds_biUnion]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h => Fin.both h.1 h.2⟩

/-- **Obligation 2 of the join, naive development.** -/
theorem naive_join_consistent (i : Interpretation Sig (Trace Sig)) :
    (joined "naive_software" Naive.function.solution).RelativelyConsistentAt Naive.software i :=
  software_relativelyConsistent (world := Naive.endToEnd.W.map refinement.key ∪
      {↑Clock.ticks_recur, ↑Clock.room}) rfl (by decide) (by decide) (by decide) true
    (fun m hf hw => (joined_holds _ _ m).mpr ⟨(latch_iff m).mpr hf, (waits_iff m).mpr hw⟩) i

/-- **Obligation 2 of the join, reviewed development.** -/
theorem reviewed_join_consistent (i : Interpretation Sig (Trace Sig)) :
    (joined "reviewed_software" Reviewed.function.solution).RelativelyConsistentAt
      Reviewed.software i :=
  software_relativelyConsistent (world := Reviewed.endToEnd.W.map refinement.key ∪
      {↑Clock.ticks_recur, ↑Clock.room, ↑World.slow_descent}) rfl (by decide) (by decide)
    (by decide) false
    (fun m hf hw => (joined_holds _ _ m).mpr ⟨(filter_iff m).mpr hf, (waits_iff m).mpr hw⟩) i

theorem naive_function_relativelyConsistent (i : Interpretation Sig (Trace Sig)) :
    Naive.function.solution.RelativelyConsistentAt Naive.function i :=
  function_relativelyConsistent rfl rfl true (fun m hf => (latch_iff m).mpr hf) i

theorem reviewed_function_relativelyConsistent (i : Interpretation Sig (Trace Sig)) :
    Reviewed.function.solution.RelativelyConsistentAt Reviewed.function i :=
  function_relativelyConsistent rfl rfl false (fun m hf => (filter_iff m).mpr hf) i

/-! ## Behaviors -/

/-- A world: the lander, the legs, the radar and the clock. It has no call
and no shutdown. -/
def worldOf (landed' deploying' low' sensor' tick' : Nat → Bool) : Trace Sig := fun n p =>
  match p with
  | landed => landed' n
  | deploying => deploying' n
  | low => low' n
  | sensor => sensor' n
  | tick => tick' n
  | cutoff => false
  | call => Call.none

/-- A descent with no false report. The radar has sensed 40 m from moment 4.
The lander is on the surface from moment 8. A period is 4 moments. -/
def calmWorld : Trace Sig :=
  worldOf (fun n => decide (8 ≤ n)) (fun _ => false) (fun n => decide (4 ≤ n))
    (fun n => decide (8 ≤ n)) (period 0)

/-- **The loss.** The legs deploy at moment 1, and the sensor gives its false
report then. The radar has sensed 40 m from moment 4. The lander is not on
the surface. -/
def lossWorld : Trace Sig :=
  worldOf (fun _ => false) (fun n => decide (n = 1)) (fun n => decide (4 ≤ n))
    (fun n => decide (n = 1)) (period 0)

theorem naive_calmWorld : NaiveWorld (system calmWorld) :=
  ⟨⟨fun _ h => h,
      fun n h => by
        change decide (8 ≤ n) = true at h
        change decide (4 ≤ n) = true
        simp only [decide_eq_true_eq] at h ⊢
        omega,
      fun n h => by
        change decide (8 ≤ n) = true at h
        change decide (8 ≤ n + 1) = true
        simp only [decide_eq_true_eq] at h ⊢
        omega,
      fun n h => by
        change decide (4 ≤ n) = true at h
        change decide (4 ≤ n + 1) = true
        simp only [decide_eq_true_eq] at h ⊢
        omega⟩,
    fun _ h => h⟩

theorem reviewed_lossWorld : ReviewedWorld (system lossWorld) :=
  ⟨⟨fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h,
      fun n h => by
        change decide (4 ≤ n) = true at h
        change decide (4 ≤ n + 1) = true
        simp only [decide_eq_true_eq] at h ⊢
        omega⟩,
    fun _ h => h.1,
    fun n h => by
      change decide (n = 1) = true at h
      change decide (4 ≤ n) = false
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      omega⟩

theorem clock_world (l d r s : Nat → Bool) (k : Nat) : ClockW (worldOf l d r s (period k)) :=
  clock_of_period fun _ => rfl

theorem slow_lossWorld : SlowDescent lossWorld := by
  intro n hsl k hno
  have hdep : decide (n = 1) = true := hsl
  change decide (4 ≤ n + k) = false
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hdep ⊢
  intro hk
  subst hdep
  refine hno 3 (by omega) ?_
  rfl

/-- The domain knowledge of the software in the naive development, without
the statements about the engines. -/
abbrev naiveWorld : List ctx.K :=
  Naive.endToEnd.W.map refinement.key ∪ {↑Clock.ticks_recur, ↑Clock.room}

/-- The same for the reviewed development. -/
abbrev reviewedWorld : List ctx.K :=
  Reviewed.endToEnd.W.map refinement.key ∪ {↑Clock.ticks_recur, ↑Clock.room, ↑World.slow_descent}

theorem calmWorld_holds (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, calmWorld⟩ : M) ctx.stmts naiveWorld :=
  (holds_union _ _ _ _).mpr ⟨(lifted_iff _ _).mpr ((naiveW_iff _).mpr naive_calmWorld),
    (clock_iff _).mpr (clock_world _ _ _ _ _)⟩

theorem lossWorld_holds (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, lossWorld⟩ : M) ctx.stmts reviewedWorld := by
  refine (holds_union _ _ _ _).mpr
    ⟨(lifted_iff _ _).mpr ((reviewedW_iff _).mpr reviewed_lossWorld), ?_⟩
  have h : Holds (⟨i, lossWorld⟩ : M) ctx.stmts
      ({↑Clock.ticks_recur, ↑Clock.room} ∪ {↑World.slow_descent}) :=
    (holds_union _ _ _ _).mpr ⟨(clock_iff _).mpr (clock_world _ _ _ _ _),
      (slow_iff _).mpr slow_lossWorld⟩
  exact h.mono (by decide)

/-- A world with the calls `c` satisfies the statements about the world, and
the statements about the engines. -/
theorem compose_holds {world : List ctx.K}
    (hscope : ∀ k ∈ world, (Scope.scope (ctx.stmts k) : PhenSet Sig) ⊆ worldPhen)
    {i : Interpretation Sig (Trace Sig)} {w : Trace Sig} (hw : Holds (⟨i, w⟩ : M) ctx.stmts world)
    (c : Nat → Call) :
    Holds (⟨i, compose w c⟩ : M) ctx.stmts
      (world ∪ {↑Engine.cutoff_on_call, ↑Engine.cutoff_only_on_call}) :=
  (holds_union _ _ _ _).mpr ⟨holds_of_agree hscope (compose_agree w c) hw,
    (engine_iff _).mpr (compose_engine w c)⟩

/-- The calm descent with the software of the latching design. -/
def calm : Trace Sig :=
  compose calmWorld (machine true (calmWorld · tick) (calmWorld · sensor) (calmWorld · low))

/-- The loss with the software of the latching design. -/
def loss : Trace Sig :=
  compose lossWorld (machine true (lossWorld · tick) (lossWorld · sensor) (lossWorld · low))

/-- The loss with the software of the filtering design. -/
def descent : Trace Sig :=
  compose lossWorld (machine false (lossWorld · tick) (lossWorld · sensor) (lossWorld · low))

/-! ## The latching design with the reviewed `W` -/

/-- **The design that flew is not adequate with the reviewed `W`.** `loss`
satisfies the domain knowledge of the software after the review, the function
part of the latching design, and the timing part. The software reads the
false report at moment 1 and keeps it. In the next period the radar has
sensed 40 m, and the software calls `engine_cutoff` at moment 7. The lander
is not on the surface. The timing part does not help. -/
theorem latch_reviewed_not_adequate (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, loss⟩ : M) ctx.stmts
        (Reviewed.software.W ∪ Naive.function.solution.S ∪ timing.solution.S) ∧
      ¬ Holds (⟨i, loss⟩ : M) ctx.stmts Reviewed.software.R ∧
      ¬ Holds (⟨i, loss⟩ : M) ctx.stmts (Reviewed.endToEnd.R.map refinement.key) := by
  obtain ⟨hf, hw⟩ := machine_spec true lossWorld (clock_world _ _ _ _ _)
  have cut : loss 7 cutoff = true := by decide
  refine ⟨(holds_union _ _ _ _).mpr ⟨(holds_union _ _ _ _).mpr ⟨?_, (latch_iff _).mpr hf⟩,
    (waits_iff _).mpr hw⟩, fun h => ?_, fun h => ?_⟩
  · exact (compose_holds (world := reviewedWorld) (by decide) (lossWorld_holds i) _).mono
      (by decide)
  · have d := (filterDesign_iff _).mp ((lifted_iff _ _).mp h)
    exact Bool.noConfusion (d.only 7 cut).2
  · have r := (mission_iff _).mp ((lifted_iff _ _).mp h)
    exact Bool.noConfusion (r.noEarly 7 cut)

/-! ## The filtering design without the timing part -/

/-- A software of the filtering design that is late: it reads the sensor at
moment 1, and the radar at moment 5, in the next period. -/
def lateCalls : Nat → Call
  | 0 => .wait_period
  | 1 => .read_sensor
  | 5 => .below_40m
  | 6 => .engine_cutoff
  | _ => .none

/-- The loss with the late software. -/
def late : Trace Sig := compose lossWorld lateCalls

theorem late_function : FunctionB false late where
  cutNeeds n h := by
    change lateCalls n = Call.engine_cutoff at h
    rcases n with _ | _ | _ | _ | _ | _ | _ | n
    iterate 6 exact absurd h (by decide)
    · exact ⟨by decide, by decide⟩
    · exact absurd h (by simp [lateCalls])
  pass n h := by
    change lateCalls n = Call.wait_period at h
    rcases n with _ | _ | _ | _ | _ | _ | _ | n
    · exact ⟨rfl, rfl, fun h => Bool.noConfusion h.1⟩
    iterate 6 exact absurd h (by decide)
    · exact absurd h (by simp [lateCalls])

/-- **The filtering design needs the timing part.** `late` satisfies the
domain knowledge of the software after the review and the function part of
the filtering design. Its pass is not inside one period: a tick is between
the two reads. The software calls `engine_cutoff` at moment 6, and the lander
is not on the surface. -/
theorem filter_needs_timing (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, late⟩ : M) ctx.stmts (Reviewed.software.W ∪ Reviewed.function.solution.S) ∧
      ¬ TimingB late ∧
      ¬ Holds (⟨i, late⟩ : M) ctx.stmts Reviewed.software.R := by
  have cut : late 6 cutoff = true := by decide
  refine ⟨(holds_union _ _ _ _).mpr ⟨?_, (filter_iff _).mpr late_function⟩, fun b => ?_, fun h => ?_⟩
  · exact (compose_holds (world := reviewedWorld) (by decide) (lossWorld_holds i) _).mono
      (by decide)
  · have := b.inPeriod 1 (.inl rfl) 3 (fun j hj hc => by
      change lateCalls (1 + j) = Call.wait_period at hc
      rcases j with _ | _ | _ | _ | j
      all_goals first | exact absurd hc (by decide) | omega)
    exact Bool.noConfusion (show true = false from this)
  · have d := (filterDesign_iff _).mp ((lifted_iff _ _).mp h)
    exact Bool.noConfusion (d.only 6 cut).2

/-! ## A statement about the world is not a specification -/

/-- The wrong timing part: "the world waits for the software". -/
abbrev worldWaitsSolution : Solution ctx.K := ⟨"world_waits", {↑Wrong.world_waits}⟩

/-- It reads only what the software sees, so the scope check accepts it. -/
theorem world_waits_in_scope : worldWaitsSolution.ScopeOK timing := by
  decide

/-- **The software cannot satisfy it.** In `lossWorld` the report of the
sensor ends before the next tick, and the software does not control the
sensor. So relative consistency refuses the statement as a specification. -/
theorem world_waits_not_consistent (i : Interpretation Sig (Trace Sig)) :
    ¬ worldWaitsSolution.RelativelyConsistentAt timing i := by
  intro h
  obtain ⟨⟨b', hag, hS⟩, _⟩ := h lossWorld ((clock_iff _).mpr (clock_world _ _ _ _ _))
  have e := visible_eq (P := timing) rfl hag
  unfold_architecture
  have := hS 1 (by rw [← (e 1).1]; rfl) 1 (fun j hj ht => by
    rw [← (e (1 + j)).2.2] at ht
    rcases j with _ | _ | j
    all_goals first | exact absurd ht (by decide) | omega)
  rw [← (e (1 + 1)).1] at this
  exact absurd this (by decide)

/-! ## The open problems are not vacuous -/

/-- A function part is not vacuous: a software that calls `engine_cutoff` at
the first moment does not satisfy it. -/
theorem function_nonVacuous {P : Problem ctx} (hW : P.W = ∅) (keep : Bool)
    (hR : ∀ m : M, Holds m ctx.stmts P.R → FunctionB keep m.behavior) :
    P.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, compose calmWorld (fun _ => .engine_cutoff)⟩,
    by rw [hW]; exact (holds_empty _ _).mpr trivial,
    fun h => Bool.noConfusion (show false = true from ((hR _ h).cutNeeds 0 rfl).1)⟩

theorem naive_function_nonVacuous : Naive.function.NonVacuous (B := Trace Sig) :=
  function_nonVacuous rfl true fun m h => (latch_iff m).mp h

theorem reviewed_function_nonVacuous : Reviewed.function.NonVacuous (B := Trace Sig) :=
  function_nonVacuous rfl false fun m h => (filter_iff m).mp h

/-- The timing part is not vacuous: a software that makes no call does not
satisfy it. -/
theorem timing_nonVacuous : timing.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, calmWorld⟩, (clock_iff _).mpr (clock_world _ _ _ _ _), fun h => by
    obtain ⟨k, hk⟩ := ((timingB_iff _).mp h).recur 0
    exact absurd (show Call.none = Call.wait_period from hk) (by decide)⟩

/-! ## The claims about each part, in its context

Each claim comes from the claim about the lifted part at this level
(`of_lift`). The proofs above are about the lifted parts. -/

section
variable {Γ₀ : Context Temporal} (ρ : Context.Refinement Γ₀ ctx)

theorem adequate_of_lift {P : Problem Γ₀} {S : Solution Γ₀.K}
    (h : (S.lift ρ).Adequate (B := Trace Sig) (P.lift ρ)) :
    S.Adequate (B := Trace Γ₀.signature) P :=
  fun i => .of_lift ρ (Interpretation.extend_along _ ρ.diagram.phenomenon_inj i) (h _)

theorem relativelyConsistent_of_lift {P : Problem Γ₀} {S : Solution Γ₀.K}
    (h : ∀ i, (S.lift ρ).RelativelyConsistentAt (B := Trace Sig) (P.lift ρ) i)
    (i : Interpretation Γ₀.signature (Trace Γ₀.signature)) : S.RelativelyConsistentAt P i :=
  .of_lift ρ (Interpretation.extend_along _ ρ.diagram.phenomenon_inj i) (h _)

end

theorem timing_part_adequate :
    TimingPart.timing.solution.Adequate (B := Trace TimingPart.Sig) TimingPart.timing :=
  adequate_of_lift TimingPart.refinement timing_adequate

theorem timing_part_relativelyConsistent (i : Interpretation TimingPart.Sig (Trace TimingPart.Sig)) :
    TimingPart.timing.solution.RelativelyConsistentAt TimingPart.timing i :=
  relativelyConsistent_of_lift TimingPart.refinement timing_relativelyConsistent i

theorem timing_part_nonVacuous : TimingPart.timing.NonVacuous (B := Trace TimingPart.Sig) :=
  .of_lift TimingPart.refinement timing_nonVacuous

theorem naive_part_adequate :
    FunctionPart.naive.solution.Adequate (B := Trace FunctionPart.Sig) FunctionPart.naive :=
  fun _ r hr _ hm => ((holds_union _ _ _ _).mp hm).2 r hr

theorem naive_part_relativelyConsistent
    (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.naive.solution.RelativelyConsistentAt FunctionPart.naive i :=
  relativelyConsistent_of_lift FunctionPart.refinement naive_function_relativelyConsistent i

theorem naive_part_nonVacuous : FunctionPart.naive.NonVacuous (B := Trace FunctionPart.Sig) :=
  .of_lift FunctionPart.refinement naive_function_nonVacuous

theorem reviewed_part_adequate :
    FunctionPart.reviewed.solution.Adequate (B := Trace FunctionPart.Sig) FunctionPart.reviewed :=
  fun _ r hr _ hm => ((holds_union _ _ _ _).mp hm).2 r hr

theorem reviewed_part_relativelyConsistent
    (i : Interpretation FunctionPart.Sig (Trace FunctionPart.Sig)) :
    FunctionPart.reviewed.solution.RelativelyConsistentAt FunctionPart.reviewed i :=
  relativelyConsistent_of_lift FunctionPart.refinement reviewed_function_relativelyConsistent i

theorem reviewed_part_nonVacuous : FunctionPart.reviewed.NonVacuous (B := Trace FunctionPart.Sig) :=
  .of_lift FunctionPart.refinement reviewed_function_nonVacuous

/-! ## What a part cannot say -/

/-- **The function part cannot speak of time.** Its context has no
phenomenon that is `tick` at this level. So no statement of the function
part, and no platform statement of its program, reads `tick`. -/
theorem function_has_no_tick :
    (∀ p : FunctionPart.Phen, FunctionPart.diagramRefinement.hom.map p ≠ tick) ∧
      ∀ k : FunctionPart.ctx.K,
        tick ∉ (Scope.scope (ctx.stmts (FunctionPart.refinement.key k)) : PhenSet Sig) := by
  decide

/-- **The timing part cannot read a sensor value.** Its context has no
phenomenon that is `sensor` or `low` at this level. So no statement of the
timing part reads them. -/
theorem timing_reads_no_sensor :
    (∀ p : TimingPart.Phen, TimingPart.diagramRefinement.hom.map p ≠ sensor ∧
        TimingPart.diagramRefinement.hom.map p ≠ low) ∧
      ∀ k : TimingPart.ctx.K,
        sensor ∉ (Scope.scope (ctx.stmts (TimingPart.refinement.key k)) : PhenSet Sig) ∧
          low ∉ (Scope.scope (ctx.stmts (TimingPart.refinement.key k)) : PhenSet Sig) := by
  decide

/-- The wrong timing statement reads `sensor`. So it has no form in the
context of the timing part. -/
theorem world_waits_reads_sensor :
    sensor ∈ (Scope.scope (ctx.stmts ↑Wrong.world_waits) : PhenSet Sig) := by
  decide

/-- A phenomenon that a part keeps has the same class in the part as at this
level. -/
theorem part_classes :
    (∀ p, FunctionPart.naive.phenomenonClass p =
        softwareClass (FunctionPart.diagramRefinement.hom.map p)) ∧
      ∀ p, TimingPart.timing.phenomenonClass p =
        softwareClass (TimingPart.diagramRefinement.hom.map p) := by
  decide

end LanderCalls.Architecture
