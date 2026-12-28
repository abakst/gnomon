module

public import Examples.LanderSteps.Architecture.Statements

/-!
# lander with steps: what the proofs of the architecture level share

A reviewer does not need to read this file.

- Facts about the histories `histRun` and `callsRun`: where a pending call
  comes from, and one step of the ghost `SoftwareMemory` (`SoftwareMemory.step`, `st_succ`).
- `still`: a behavior in which nothing changes. It satisfies the domain
  knowledge of the software (`still_spec`).
- `software_iff`, `naive_software_iff`: the domain knowledge of the software
  in ordinary Lean.

`Architecture/Adequacy.lean`, `Architecture/Consistency.lean` and
`Architecture/NonVacuity.lean` use them.
-/

open DarkCorners Instant

namespace LanderSteps.Architecture

variable {t : Trace Sig}

/-- The step to the state `n` is an action of the software: a call of a
driver function, or the return of an entry function. -/
@[expose] public def Called (t : Trace Sig) (n : Nat) : Prop := (histRun t n).softwareActed (t n cbit) = true

/-- The step to the state `n` is a return of the drivers. -/
@[expose] public def Returned (t : Trace Sig) (n : Nat) : Prop := (histRun t n).driverReturned (t n rbit) = true

/-- The step to the state `n` is a tick. -/
@[expose] public def Ticked (t : Trace Sig) (n : Nat) : Prop := (histRun t n).ticked (t n period) = true

/-- The step to the state `n` is the return of an entry function. -/
@[expose] public def Waits (t : Trace Sig) (n : Nat) : Prop := Called t n ∧ t n call = SoftwareAction.endPass

/-! ## The history of the calls -/

public theorem pending_succ (t : Trace Sig) (n : Nat) : (histRun t (n + 1)).pending =
    if (histRun t n).softwareActed (t n cbit) then true
    else if ((histRun t n).driverReturned (t n rbit) && !decide ((histRun t n).lastAction = SoftwareAction.endPass)) ||
        ((histRun t n).ticked (t n period) && decide ((histRun t n).lastAction = SoftwareAction.endPass))
      then false
    else (histRun t n).pending :=
  rfl

public theorem not_called_zero (t : Trace Sig) : ¬Called t 0 := by
  simp [Called, histRun, PrevCallBit.softwareActed]

public theorem ticked_iff (t : Trace Sig) (n : Nat) :
    Ticked t (n + 1) ↔ t (n + 1) period ≠ t n period := by
  simp [Ticked, histRun, TimingHistory.ticked, TimingHistory.next]

/-- After a call, the call is pending. -/
public theorem pending_of_called {n : Nat} (h : Called t n) :
    (histRun t (n + 1)).pending = true ∧ (histRun t (n + 1)).lastAction = t n call := by
  grind [Called, pending_succ, histRun, TimingHistory.next]

/-- With no call, the function of the last call is the same. -/
public theorem fn_of_not_called {n : Nat} (h : ¬Called t n) :
    (histRun t (n + 1)).lastAction = (histRun t n).lastAction := by
  grind [Called, histRun, TimingHistory.next]

public theorem fn_stable {a b : Nat} (hab : a ≤ b) (h : ∀ j, a ≤ j → j < b → ¬Called t j) :
    (histRun t b).lastAction = (histRun t a).lastAction := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => grind [fn_of_not_called]

/-- A pending call comes from a call: the last call before, with its
function. -/
public theorem called_of_pending : ∀ n, (histRun t n).pending = true →
    ∃ c, c < n ∧ Called t c ∧ (histRun t n).lastAction = t c call ∧
      ∀ j, c < j → j < n → ¬Called t j := by
  intro n
  induction n with
  | zero => simp [histRun]
  | succ n ih => grind [Called, pending_succ, histRun, TimingHistory.next]

/-- A call becomes pending only by a call. -/
public theorem called_between {a b : Nat} (hab : a ≤ b) (ha : (histRun t a).pending = false)
    (hb : (histRun t b).pending = true) : ∃ c, a ≤ c ∧ c < b ∧ Called t c := by
  induction b, hab using Nat.le_induction with
  | base => grind
  | succ b hab ih =>
    by_cases hc : Called t b <;> by_cases hp : (histRun t b).pending = true <;>
      grind [Called, pending_succ]

/-- A pending call ends only by a return of the drivers. The time with no
open entry function ends only by a tick. -/
public theorem ended_of_pending {n : Nat} (hp : (histRun t n).pending = true)
    (hn : (histRun t (n + 1)).pending = false) :
    ¬Called t n ∧ ((Returned t n ∧ (histRun t n).lastAction ≠ SoftwareAction.endPass) ∨
      (Ticked t n ∧ (histRun t n).lastAction = SoftwareAction.endPass)) := by
  grind [Called, Returned, Ticked, pending_succ]

/-- After a return of a pending call that the drivers answer, with no call
in the same step, no call is pending. -/
public theorem not_pending_of_returned {n : Nat} (hr : Returned t n)
    (hf : (histRun t n).lastAction ≠ SoftwareAction.endPass) (hc : ¬Called t n) :
    (histRun t (n + 1)).pending = false := by
  grind [Called, Returned, pending_succ]


public theorem called_iff (t : Trace Sig) (n : Nat) :
    Called t (n + 1) ↔ t (n + 1) cbit ≠ t n cbit := by
  simp [Called, histRun, PrevCallBit.softwareActed, TimingHistory.next]

/-! ## The history of the function part -/

public theorem called_eq (kind : DesignKind) (t : Trace Sig) (n : Nat) (b : Bool) :
    (callsRun kind t n).softwareActed b = (histRun t n).softwareActed b := by
  cases n <;> rfl

theorem returned_eq (kind : DesignKind) (t : Trace Sig) (n : Nat) (b : Bool) :
    (callsRun kind t n).driverReturned b = (histRun t n).driverReturned b := by
  cases n <;> rfl

theorem calls_fn (kind : DesignKind) (t : Trace Sig) : ∀ n, (callsRun kind t n).lastAction = (histRun t n).lastAction := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (if (callsRun kind t n).softwareActed (t n cbit) then t n call else (callsRun kind t n).lastAction) = _
    rw [called_eq, ih]
    rfl

/-- One step of the ghost `SoftwareMemory`: a call, then a return. -/
@[expose] public def SoftwareMemory.step (kind : DesignKind) (g : SoftwareMemory) (called : Bool) (call : SoftwareAction) (returned : Bool) (fn : SoftwareAction)
    (result : Bool) : SoftwareMemory :=
  let st := if called then g.afterCall kind call else g
  if returned then st.afterReturn fn result else st

public theorem st_succ (kind : DesignKind) (t : Trace Sig) (n : Nat) : (callsRun kind t (n + 1)).memory =
    SoftwareMemory.step kind (callsRun kind t n).memory ((histRun t n).softwareActed (t n cbit)) (t n call)
      ((histRun t n).driverReturned (t n rbit)) (histRun t (n + 1)).lastAction (t n result) := by
  show (if (callsRun kind t n).driverReturned (t n rbit) then
      (if (callsRun kind t n).softwareActed (t n cbit) then (callsRun kind t n).memory.afterCall kind (t n call)
        else (callsRun kind t n).memory).afterReturn
        (if (callsRun kind t n).softwareActed (t n cbit) then t n call else (callsRun kind t n).lastAction)
        (t n result)
      else (if (callsRun kind t n).softwareActed (t n cbit) then (callsRun kind t n).memory.afterCall kind (t n call)
        else (callsRun kind t n).memory)) = _
  rw [called_eq, returned_eq, calls_fn]
  rfl


public theorem TimingHistory.busy_iff (g : TimingHistory) :
    g.busy = true ↔ g.pending = true ∧ g.lastAction ≠ SoftwareAction.endPass := by
  simp [TimingHistory.busy]

public theorem TimingHistory.waiting_iff (g : TimingHistory) :
    g.waiting = true ↔ g.pending = true ∧ g.lastAction = SoftwareAction.endPass := by
  simp [TimingHistory.waiting]


/-! ## A play in which nothing changes

The game form asks that some play that respects control satisfies the domain
knowledge. In `still` the lander is on the surface and nothing changes. A
trace in which nothing changes is a play for each machine. -/

/-- A state with the lander on the surface, and the engines not shut
down. -/
@[expose] public def start : State Sig := fun p =>
  match p with
  | ⟨.body, _⟩ => true
  | ⟨.legs, .sensor⟩ => true
  | ⟨.legs, .deploying⟩ => false
  | ⟨.radar, _⟩ => true
  | ⟨.engine, _⟩ => false
  | ⟨.drivers, _⟩ => false
  | ⟨.clock, _⟩ => false
  | ⟨.software, .call⟩ => SoftwareAction.endPass
  | ⟨.software, .cbit⟩ => false

/-- The behavior in which nothing changes. -/
@[expose] public def still : Trace Sig := fun _ => start

theorem still_no_call (n : Nat) : ¬Called still n := by
  cases n with
  | zero => exact not_called_zero still
  | succ n => exact fun h => (called_iff still n).mp h rfl

public theorem still_not_pending (n : Nat) : (histRun still n).pending = false := by
  have := @called_of_pending still n
  grind [still_no_call]

/-- In `still` the domain knowledge of the software is true, and the software
issues no call. -/
public theorem still_spec : WorldW (system still) ∧ DriversW still ∧ EngineW still ∧ ClockW still ∧
    ReplyW still ∧ FunctionB .filtering still ∧ PassShort still := by
  have nr : ∀ n, ¬Returned still n := fun n => by
    cases n with
    | zero => simp [Returned, histRun, PrevWireBits.driverReturned]
    | succ n => simp [Returned, histRun, PrevWireBits.driverReturned, TimingHistory.next, still]
  have nc : ∀ n, ¬(callsRun .filtering still n).softwareActed (still n cbit) = true := fun n h =>
    still_no_call n (by rw [called_eq] at h; exact h)
  refine ⟨⟨⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun n h => ?_, fun n h => ?_⟩, fun n h => ?_, rfl⟩,
    ⟨fun n h => absurd h (nr n), fun n h => absurd h.1 (nr n), fun n h => absurd h.1 (nr n),
      fun n h => absurd h.1 (nr n)⟩,
    fun n h => Bool.noConfusion (show false = true from h.2.2),
    ⟨fun n h => ?_, fun n => ⟨0, by simp [TimingHistory.waiting, still_not_pending]⟩⟩,
    fun n => ⟨0, by simp [TimingHistory.busy, still_not_pending]⟩,
    ⟨fun n h => absurd h.1 (nc n), fun n h => absurd h.1 (nc n)⟩,
    (passShort_iff _).mpr fun n h => absurd h (still_no_call n)⟩
  · exact Bool.noConfusion (show true = false from h.2)
  · exact Bool.noConfusion (show false = true from h)
  · exact Bool.noConfusion (show false = true from h)
  · cases n with
    | zero => exact absurd h (by simp [histRun, TimingHistory.ticked])
    | succ n => exact absurd rfl ((ticked_iff still n).mp h)

/-! ## The domain knowledge of the software -/

/-- The domain knowledge of the software, in ordinary Lean. -/
public theorem software_iff (m : M) : Holds m ctx.stmts software.W ↔
    WorldW (system m.behavior) ∧ DriversW m.behavior ∧ EngineW m.behavior ∧
      ClockW m.behavior ∧ ReplyW m.behavior := by
  show Holds m ctx.stmts (endToEnd.W.map refinement.key ∪ insideControl) ↔ _
  rw [holds_union, world_iff, inside_iff]

/-- The domain knowledge of the software in the naive development. -/
public theorem naive_software_iff (m : M) : Holds m ctx.stmts Naive.software.W ↔
    NaiveW (system m.behavior) ∧ DriversW m.behavior ∧ EngineW m.behavior ∧
      ClockW m.behavior ∧ ReplyW m.behavior := by
  show Holds m ctx.stmts (Naive.endToEnd.W.map refinement.key ∪ insideControl) ↔ _
  rw [holds_union, naive_iff, inside_iff]

end LanderSteps.Architecture
