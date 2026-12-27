module

public import Examples.LanderSteps.Statements

/-!
# lander with steps: the two parts give the design

A reviewer does not need to read this file.

- Facts about the histories `histRun` and `callsRun`: where a pending call and
  a value of the ghost come from.
- `timing_design`: `Schedule.pass_fits` and `Function.pass_short` give that
  no entry function is open at each tick.
- `filter_design`: obligation 1 of the join. The domain knowledge and the
  two designed behaviors give the filtering design.
-/

open DarkCorners

namespace LanderSteps.Architecture

variable {t : Trace Sig}

/-- The step to the state `n` is an action of the software: a call of a
driver function, or the return of an entry function. -/
@[expose] public def Called (t : Trace Sig) (n : Nat) : Prop := (histRun t n).called (t n cbit) = true

/-- The step to the state `n` is a return of the drivers. -/
@[expose] public def Returned (t : Trace Sig) (n : Nat) : Prop := (histRun t n).returned (t n rbit) = true

/-- The step to the state `n` is a tick. -/
@[expose] public def Ticked (t : Trace Sig) (n : Nat) : Prop := (histRun t n).ticked (t n period) = true

/-- The step to the state `n` is the return of an entry function. -/
@[expose] public def Waits (t : Trace Sig) (n : Nat) : Prop := Called t n ∧ t n call = Fn.finish

/-! ## The history of the calls -/

public theorem pending_succ (t : Trace Sig) (n : Nat) : (histRun t (n + 1)).pending =
    if (histRun t n).called (t n cbit) then true
    else if ((histRun t n).returned (t n rbit) && !decide ((histRun t n).fn = Fn.finish)) ||
        ((histRun t n).ticked (t n period) && decide ((histRun t n).fn = Fn.finish))
      then false
    else (histRun t n).pending :=
  rfl

theorem fn_succ (t : Trace Sig) (n : Nat) : (histRun t (n + 1)).fn =
    if (histRun t n).called (t n cbit) then t n call else (histRun t n).fn :=
  rfl

public theorem not_called_zero (t : Trace Sig) : ¬Called t 0 := by
  simp [Called, histRun, Hist.called]

public theorem ticked_iff (t : Trace Sig) (n : Nat) :
    Ticked t (n + 1) ↔ t (n + 1) period ≠ t n period := by
  simp [Ticked, histRun, Hist.ticked, Hist.next]

/-- After a call, the call is pending. -/
public theorem pending_of_called {n : Nat} (h : Called t n) :
    (histRun t (n + 1)).pending = true ∧ (histRun t (n + 1)).fn = t n call := by
  unfold Called at h
  rw [pending_succ, fn_succ, h]
  exact ⟨rfl, rfl⟩

/-- With no call, the function of the last call is the same. -/
public theorem fn_of_not_called {n : Nat} (h : ¬Called t n) :
    (histRun t (n + 1)).fn = (histRun t n).fn := by
  unfold Called at h
  rw [fn_succ, Bool.not_eq_true] at *
  rw [h]
  rfl

public theorem fn_stable {a b : Nat} (hab : a ≤ b) (h : ∀ j, a ≤ j → j < b → ¬Called t j) :
    (histRun t b).fn = (histRun t a).fn := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [fn_of_not_called (h b hb (Nat.lt_succ_self b))]
    exact ih fun j h₁ h₂ => h j h₁ (by omega)

/-- A pending call comes from a call: the last call before, with its
function. -/
public theorem called_of_pending : ∀ n, (histRun t n).pending = true →
    ∃ c, c < n ∧ Called t c ∧ (histRun t n).fn = t c call ∧
      ∀ j, c < j → j < n → ¬Called t j := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [histRun])
  | succ n ih =>
    intro h
    by_cases hc : Called t n
    · exact ⟨n, Nat.lt_succ_self n, hc, (pending_of_called hc).2, fun j h₁ h₂ => by omega⟩
    · have hp : (histRun t n).pending = true := by
        unfold Called at hc
        rw [pending_succ, Bool.not_eq_true] at *
        rw [hc] at h
        by_contra hn
        rw [Bool.not_eq_true] at hn
        rw [hn] at h
        simp at h
      obtain ⟨c, hcn, hcc, hfn, hno⟩ := ih hp
      refine ⟨c, by omega, hcc, by rw [fn_of_not_called hc]; exact hfn, fun j h₁ h₂ => ?_⟩
      rcases Nat.lt_or_ge j n with hlt | hge
      · exact hno j h₁ hlt
      · obtain rfl : j = n := by omega
        exact hc

/-- A call becomes pending only by a call. -/
public theorem called_between {a b : Nat} (hab : a ≤ b) (ha : (histRun t a).pending = false)
    (hb : (histRun t b).pending = true) : ∃ c, a ≤ c ∧ c < b ∧ Called t c := by
  induction b, hab using Nat.le_induction with
  | base => rw [ha] at hb; exact absurd hb (by simp)
  | succ b hab ih =>
    by_cases hc : Called t b
    · exact ⟨b, hab, Nat.lt_succ_self b, hc⟩
    · by_cases hp : (histRun t b).pending = true
      · obtain ⟨c, h₁, h₂, h₃⟩ := ih hp
        exact ⟨c, h₁, by omega, h₃⟩
      · exfalso
        unfold Called at hc
        rw [pending_succ, Bool.not_eq_true] at *
        rw [hc, hp] at hb
        simp at hb

/-- A pending call ends only by a return of the drivers. The time with no
open entry function ends only by a tick. -/
public theorem ended_of_pending {n : Nat} (hp : (histRun t n).pending = true)
    (hn : (histRun t (n + 1)).pending = false) :
    ¬Called t n ∧ ((Returned t n ∧ (histRun t n).fn ≠ Fn.finish) ∨
      (Ticked t n ∧ (histRun t n).fn = Fn.finish)) := by
  have hc : ¬Called t n := by
    intro hc
    rw [(pending_of_called hc).1] at hn
    exact absurd hn (by simp)
  refine ⟨hc, ?_⟩
  unfold Called at hc
  rw [pending_succ, Bool.not_eq_true] at *
  rw [hc, hp] at hn
  simp only [Bool.false_eq_true, ite_false] at hn
  by_contra hcon
  rw [not_or] at hcon
  have : (((histRun t n).returned (t n rbit) && !decide ((histRun t n).fn = Fn.finish)) ||
      ((histRun t n).ticked (t n period) && decide ((histRun t n).fn = Fn.finish))) =
        false := by
    by_cases hf : (histRun t n).fn = Fn.finish
    · have := hcon.2
      simp only [Ticked, hf, and_true, Bool.not_eq_true] at this
      simp [hf, this]
    · have := hcon.1
      simp only [Returned, ne_eq, hf, not_false_eq_true, and_true, Bool.not_eq_true] at this
      simp [hf, this]
  rw [this] at hn
  simp at hn

/-- After a return of a pending call that the drivers answer, with no call
in the same step, no call is pending. -/
public theorem not_pending_of_returned {n : Nat} (hr : Returned t n)
    (hf : (histRun t n).fn ≠ Fn.finish) (hc : ¬Called t n) :
    (histRun t (n + 1)).pending = false := by
  unfold Called at hc
  unfold Returned at hr
  rw [pending_succ, Bool.not_eq_true] at *
  rw [hc, hr]
  simp [hf]

/-- If each call has no call of the same function before it in its pass, no
pass is long. -/
theorem not_long (h : ∀ n, Called t n → (histRun t n).repeats (t n call) = false) :
    ∀ n, (histRun t n).long = false := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (if (histRun t n).called (t n cbit) then
      (decide (t n call ≠ Fn.finish) && ((histRun t n).long || (histRun t n).repeats (t n call)))
      else (histRun t n).long) = false
    by_cases hc : Called t n
    · have := h n hc
      unfold Called at hc
      rw [hc, ih, this]
      simp
    · unfold Called at hc
      rw [Bool.not_eq_true] at hc
      rw [hc]
      exact ih

/-- **No entry function is open at each tick.** `Schedule.pass_fits`
says that a pass with at most one call of each driver function is inside one
period. `Function.pass_short` says that each pass has this form. -/
public theorem timing_design (c : ClockW t) (s : TimingS t) : TimingB t where
  legal := s.legal
  waits n h := by
    rcases c.inPass n h with hw | hl
    · exact hw
    · rw [not_long s.short n] at hl
      exact absurd hl (by simp)
  recur := s.recur

/-! ## The history of the function part -/

public theorem called_eq (keep : Bool) (t : Trace Sig) (n : Nat) (b : Bool) :
    (callsRun keep t n).called b = (histRun t n).called b := by
  cases n <;> rfl

theorem returned_eq (keep : Bool) (t : Trace Sig) (n : Nat) (b : Bool) :
    (callsRun keep t n).returned b = (histRun t n).returned b := by
  cases n <;> rfl

theorem calls_fn (keep : Bool) (t : Trace Sig) : ∀ n, (callsRun keep t n).fn = (histRun t n).fn := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (if (callsRun keep t n).called (t n cbit) then t n call else (callsRun keep t n).fn) = _
    rw [called_eq, ih]
    rfl

/-- One step of the ghost `St`: a call, then a return. -/
@[expose] public def St.step (keep : Bool) (g : St) (called : Bool) (call : Fn) (returned : Bool) (fn : Fn)
    (result : Bool) : St :=
  let st := if called then g.call keep call else g
  if returned then st.ret fn result else st

public theorem st_succ (keep : Bool) (t : Trace Sig) (n : Nat) : (callsRun keep t (n + 1)).st =
    St.step keep (callsRun keep t n).st ((histRun t n).called (t n cbit)) (t n call)
      ((histRun t n).returned (t n rbit)) (histRun t (n + 1)).fn (t n result) := by
  show (if (callsRun keep t n).returned (t n rbit) then
      (if (callsRun keep t n).called (t n cbit) then (callsRun keep t n).st.call keep (t n call)
        else (callsRun keep t n).st).ret
        (if (callsRun keep t n).called (t n cbit) then t n call else (callsRun keep t n).fn)
        (t n result)
      else (if (callsRun keep t n).called (t n cbit) then (callsRun keep t n).st.call keep (t n call)
        else (callsRun keep t n).st)) = _
  rw [called_eq, returned_eq, calls_fn]
  rfl

section Step
variable (keep : Bool) (g : St) (cd rt res : Bool) (cl fn : Fn)

theorem St.step_seen (h : (St.step false g cd cl rt fn res).seen = true) :
    (rt = true ∧ fn = Fn.read_sensor ∧ res = true) ∨
      (g.seen = true ∧ ¬(cd = true ∧ cl = Fn.finish)) := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret] <;> exact h.symm

theorem St.step_low (h : (St.step false g cd cl rt fn res).low = true) :
    (rt = true ∧ fn = Fn.below_40m ∧ res = true) ∨
      (g.low = true ∧ ¬(cd = true ∧ cl = Fn.finish)) := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret]

theorem St.step_cut (h : (St.step keep g cd cl rt fn res).cut = true) :
    (cd = true ∧ cl = Fn.engine_cutoff) ∨
      (g.cut = true ∧ ¬(cd = true ∧ cl = Fn.finish)) := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret]

theorem St.step_readSensor (h : (St.step keep g cd cl rt fn res).readSensor = true) :
    (rt = true ∧ fn = Fn.read_sensor) ∨
      (g.readSensor = true ∧ ¬(cd = true ∧ cl = Fn.finish)) := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret]

theorem St.step_readRadar (h : (St.step keep g cd cl rt fn res).readRadar = true) :
    (rt = true ∧ fn = Fn.below_40m ∧ (St.step keep g cd cl rt fn res).low = res) ∨
      (g.readRadar = true ∧ ¬(cd = true ∧ cl = Fn.finish) ∧
        (St.step keep g cd cl rt fn res).low = g.low) := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret]

theorem St.step_seen_of_return (h₁ : rt = true) (h₂ : fn = Fn.read_sensor) (h₃ : res = true) :
    (St.step keep g cd cl rt fn res).seen = true := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases cl <;> simp_all [St.step, St.call, St.ret]

theorem St.step_seen_keeps (h₁ : g.seen = true) (h₂ : ¬(cd = true ∧ cl = Fn.finish)) :
    (St.step keep g cd cl rt fn res).seen = true := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret]

/-- For the latching design, `seen` is kept from one pass to the next. -/
theorem St.step_seen_kept (h : (St.step true g cd cl rt fn res).seen = true) :
    (rt = true ∧ fn = Fn.read_sensor ∧ res = true) ∨ g.seen = true := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret] <;> exact h.symm

/-- For the latching design, `low` is kept from one pass to the next. -/
theorem St.step_low_kept (h : (St.step true g cd cl rt fn res).low = true) :
    (rt = true ∧ fn = Fn.below_40m ∧ res = true) ∨ g.low = true := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret]

end Step

/-- For the filtering design, `seen` comes from a return of `read_sensor`
with the value true, in the same pass. -/
theorem seen_source : ∀ n, (callsRun false t n).st.seen = true →
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).fn = Fn.read_sensor ∧ t r result = true ∧
      ∀ j, r < j → j < n → ¬Waits t j := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [callsRun])
  | succ n ih =>
    intro h
    rw [st_succ] at h
    rcases St.step_seen _ _ _ _ _ _ h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
    · exact ⟨n, Nat.lt_succ_self n, h₁, h₂, h₃, fun j a b => by omega⟩
    · obtain ⟨r, hr, a, b, c, no⟩ := ih h₁
      refine ⟨r, by omega, a, b, c, fun j h₃ h₄ => ?_⟩
      rcases Nat.lt_or_ge j n with hlt | hge
      · exact no j h₃ hlt
      · obtain rfl : j = n := by omega
        exact h₂

/-- For the filtering design, `low` comes from a return of `below_40m` with
the value true, in the same pass. -/
theorem low_source : ∀ n, (callsRun false t n).st.low = true →
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).fn = Fn.below_40m ∧ t r result = true ∧
      ∀ j, r < j → j < n → ¬Waits t j := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [callsRun])
  | succ n ih =>
    intro h
    rw [st_succ] at h
    rcases St.step_low _ _ _ _ _ _ h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
    · exact ⟨n, Nat.lt_succ_self n, h₁, h₂, h₃, fun j a b => by omega⟩
    · obtain ⟨r, hr, a, b, c, no⟩ := ih h₁
      refine ⟨r, by omega, a, b, c, fun j h₃ h₄ => ?_⟩
      rcases Nat.lt_or_ge j n with hlt | hge
      · exact no j h₃ hlt
      · obtain rfl : j = n := by omega
        exact h₂

/-- For the latching design, `seen` comes from a return of `read_sensor` with
the value true, in this pass or in an earlier one. -/
theorem seen_ever : ∀ n, (callsRun true t n).st.seen = true →
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).fn = Fn.read_sensor ∧ t r result = true := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [callsRun])
  | succ n ih =>
    intro h
    rw [st_succ] at h
    rcases St.step_seen_kept _ _ _ _ _ _ h with ⟨h₁, h₂, h₃⟩ | h₁
    · exact ⟨n, Nat.lt_succ_self n, h₁, h₂, h₃⟩
    · obtain ⟨r, hr, a, b, c⟩ := ih h₁
      exact ⟨r, by omega, a, b, c⟩

/-- For the latching design, `low` comes from a return of `below_40m` with
the value true, in this pass or in an earlier one. -/
theorem low_ever : ∀ n, (callsRun true t n).st.low = true →
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).fn = Fn.below_40m ∧ t r result = true := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [callsRun])
  | succ n ih =>
    intro h
    rw [st_succ] at h
    rcases St.step_low_kept _ _ _ _ _ _ h with ⟨h₁, h₂, h₃⟩ | h₁
    · exact ⟨n, Nat.lt_succ_self n, h₁, h₂, h₃⟩
    · obtain ⟨r, hr, a, b, c⟩ := ih h₁
      exact ⟨r, by omega, a, b, c⟩

/-- `cut` comes from a call of `engine_cutoff` in the same pass. -/
theorem cut_source (keep : Bool) : ∀ n, (callsRun keep t n).st.cut = true →
    ∃ c, c < n ∧ Called t c ∧ t c call = Fn.engine_cutoff ∧ ∀ j, c < j → j < n → ¬Waits t j := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [callsRun])
  | succ n ih =>
    intro h
    rw [st_succ] at h
    rcases St.step_cut _ _ _ _ _ _ _ h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨n, Nat.lt_succ_self n, h₁, h₂, fun j a b => by omega⟩
    · obtain ⟨c, hc, a, b, no⟩ := ih h₁
      refine ⟨c, by omega, a, b, fun j h₃ h₄ => ?_⟩
      rcases Nat.lt_or_ge j n with hlt | hge
      · exact no j h₃ hlt
      · obtain rfl : j = n := by omega
        exact h₂

/-- `readSensor` comes from a return of `read_sensor` in the same pass, or
no pass has started. -/
theorem readSensor_source (keep : Bool) : ∀ n, (callsRun keep t n).st.readSensor = true →
    (∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).fn = Fn.read_sensor ∧
      ∀ j, r < j → j < n → ¬Waits t j) ∨ ∀ j, j < n → ¬Waits t j := by
  intro n
  induction n with
  | zero => intro _; exact Or.inr fun j hj => by omega
  | succ n ih =>
    intro h
    rw [st_succ] at h
    rcases St.step_readSensor _ _ _ _ _ _ _ h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨n, Nat.lt_succ_self n, h₁, h₂, fun j a b => by omega⟩
    · have last : ∀ j, n ≤ j → j < n + 1 → ¬Waits t j := fun j a b => by
        obtain rfl : j = n := by omega
        exact h₂
      rcases ih h₁ with ⟨r, hr, a, b, no⟩ | no
      · refine Or.inl ⟨r, by omega, a, b, fun j h₃ h₄ => ?_⟩
        rcases Nat.lt_or_ge j n with hlt | hge
        · exact no j h₃ hlt
        · exact last j hge h₄
      · refine Or.inr fun j hj => ?_
        rcases Nat.lt_or_ge j n with hlt | hge
        · exact no j hlt
        · exact last j hge hj

/-- `readRadar` comes from a return of `below_40m` in the same pass, and
`low` is the value of the last one. Or no pass has started. -/
theorem readRadar_source (keep : Bool) : ∀ n, (callsRun keep t n).st.readRadar = true →
    (∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).fn = Fn.below_40m ∧
      (callsRun keep t n).st.low = t r result ∧ ∀ j, r < j → j < n → ¬Waits t j) ∨
        ∀ j, j < n → ¬Waits t j := by
  intro n
  induction n with
  | zero => intro _; exact Or.inr fun j hj => by omega
  | succ n ih =>
    intro h
    rw [st_succ] at h ⊢
    rcases St.step_readRadar _ _ _ _ _ _ _ h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact Or.inl ⟨n, Nat.lt_succ_self n, h₁, h₂, h₃, fun j a b => by omega⟩
    · have last : ∀ j, n ≤ j → j < n + 1 → ¬Waits t j := fun j a b => by
        obtain rfl : j = n := by omega
        exact h₂
      rcases ih h₁ with ⟨r, hr, a, b, c, no⟩ | no
      · refine Or.inl ⟨r, by omega, a, b, by rw [h₃, c], fun j h₄ h₅ => ?_⟩
        rcases Nat.lt_or_ge j n with hlt | hge
        · exact no j h₄ hlt
        · exact last j hge h₅
      · refine Or.inr fun j hj => ?_
        rcases Nat.lt_or_ge j n with hlt | hge
        · exact no j hlt
        · exact last j hge hj

/-- After a return of `read_sensor` with the value true, `seen` is true to
the end of the pass. -/
theorem seen_of_return (keep : Bool) {r : Nat} (hr : Returned t r)
    (hf : (histRun t (r + 1)).fn = Fn.read_sensor) (hv : t r result = true) :
    ∀ n, r < n → (∀ j, r < j → j < n → ¬Waits t j) → (callsRun keep t n).st.seen = true := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    rw [st_succ]
    exact St.step_seen_of_return _ _ _ _ _ _ _ hr hf hv
  | succ n hn ih =>
    intro no
    rw [st_succ]
    exact St.step_seen_keeps _ _ _ _ _ _ _ (ih fun j a b => no j a (by omega))
      (no n hn (Nat.lt_succ_self n))

/-! ## Obligation 1 of the join -/

public theorem Hist.busy_iff (g : Hist) :
    g.busy = true ↔ g.pending = true ∧ g.fn ≠ Fn.finish := by
  simp [Hist.busy]

public theorem Hist.waiting_iff (g : Hist) :
    g.waiting = true ↔ g.pending = true ∧ g.fn = Fn.finish := by
  simp [Hist.waiting]

/-- The first instant from `a` where `f` is true. -/
public theorem first_true (f : Nat → Bool) (a k : Nat) (h : f (a + k) = true) :
    ∃ e, a ≤ e ∧ e ≤ a + k ∧ f e = true ∧ ∀ j, a ≤ j → j < e → f j = false := by
  have ex : ∃ k, f (a + k) = true := ⟨k, h⟩
  refine ⟨a + Nat.find ex, Nat.le_add_right _ _, ?_, Nat.find_spec ex, fun j h₁ h₂ => ?_⟩
  · have := Nat.find_min' ex h
    omega
  · have := Nat.find_min ex (m := j - a) (by omega)
    rw [show a + (j - a) = j by omega] at this
    simpa using this

/-- The first step from `a` where `f` becomes true. -/
public theorem rise_after (f : Nat → Bool) (a k : Nat) (h₀ : f a = false) (h : f (a + k) = true) :
    ∃ e, a ≤ e ∧ e < a + k ∧ f e = false ∧ f (e + 1) = true ∧
      ∀ j, a ≤ j → j ≤ e → f j = false := by
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := first_true f a k h
  have lt : a < e := by
    rcases Nat.eq_or_lt_of_le h₁ with rfl | h
    · rw [h₀] at h₃
      exact absurd h₃ (by simp)
    · exact h
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  exact ⟨e, by omega, by omega, h₄ e (by omega) (by omega), h₃, fun j a b => h₄ j a (by omega)⟩

theorem stays {f : Nat → Bool} (h : ∀ n, f n = true → f (n + 1) = true) {a b : Nat}
    (hab : a ≤ b) (ha : f a = true) : f b = true := by
  induction b, hab using Nat.le_induction with
  | base => exact ha
  | succ b _ ih => exact h b ih

/-- No step is a call and a return of the drivers. -/
theorem not_both (d : DriversW t) (b : TimingB t) {n : Nat} (hc : Called t n)
    (hr : Returned t n) : False := by
  have h₁ := b.legal n hc
  have h₂ := ((histRun t n).busy_iff).mp (d.legal n hr)
  rw [h₁] at h₂
  exact absurd h₂.1 (by simp)

/-- With no call, a call that is pending after the step was pending before. -/
theorem pending_before {n : Nat} (hc : ¬Called t n) (h : (histRun t (n + 1)).pending = true) :
    (histRun t n).pending = true := by
  unfold Called at hc
  rw [pending_succ, Bool.not_eq_true] at *
  rw [hc] at h
  by_contra hn
  rw [Bool.not_eq_true] at hn
  rw [hn] at h
  simp at h

/-- An entry function is closed only by its return. -/
theorem waits_of_rise {e : Nat} (h₀ : (histRun t e).waiting = false)
    (h₁ : (histRun t (e + 1)).waiting = true) : Waits t e := by
  obtain ⟨hp, hf⟩ := (Hist.waiting_iff _).mp h₁
  by_cases hc : Called t e
  · exact ⟨hc, by rw [← (pending_of_called hc).2]; exact hf⟩
  · exfalso
    rw [fn_of_not_called hc] at hf
    rw [(Hist.waiting_iff _).mpr ⟨pending_before hc hp, hf⟩] at h₀
    exact absurd h₀ (by simp)

/-- After each instant, the software returns from an entry function. -/
theorem waits_after (c : ClockW t) (b : TimingB t) (n : Nat) : ∃ e, n ≤ e ∧ Waits t e := by
  obtain ⟨k₁, h₁⟩ := c.runs n
  obtain ⟨k₂, h₂⟩ := b.recur (n + k₁)
  obtain ⟨e, he, -, h₃, h₄, -⟩ := rise_after (fun j => (histRun t j).waiting) (n + k₁) k₂ h₁ h₂
  exact ⟨e, by omega, waits_of_rise h₃ h₄⟩

/-- No tick is between a return of the drivers and the next return of an
entry function: no entry function is open at each tick. -/
theorem no_tick_in_pass (d : DriversW t) (b : TimingB t) {r e : Nat} (hr : Returned t r)
    (hre : r ≤ e) (no : ∀ j, r < j → j ≤ e → ¬Waits t j)
    (tick : t (e + 1) period ≠ t e period) : False := by
  have hw := (Hist.waiting_iff _).mp (b.waits (e + 1) ((ticked_iff t e).mpr tick))
  obtain ⟨c, hc, hcalled, hfn, hno⟩ := called_of_pending (e + 1) hw.1
  have hwait : Waits t c := ⟨hcalled, by rw [← hfn]; exact hw.2⟩
  rcases Nat.lt_trichotomy c r with h | h | h
  · have h₁ : (histRun t r).fn = (histRun t (c + 1)).fn :=
      fn_stable (by omega) fun j a b => hno j (by omega) (by omega)
    have h₂ := ((Hist.busy_iff _).mp (d.legal r hr)).2
    rw [h₁, (pending_of_called hcalled).2] at h₂
    exact h₂ hwait.2
  · subst h
    exact not_both d b hcalled hr
  · exact no c h (by omega) hwait

/-- The period does not change between a return of the drivers and the next
return of an entry function. -/
theorem period_const (d : DriversW t) (b : TimingB t) {r e : Nat} (hr : Returned t r)
    (no : ∀ j, r < j → j < e → ¬Waits t j) :
    ∀ j, r ≤ j → j ≤ e → t j period = t r period := by
  intro j h₁ h₂
  induction j, h₁ using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih (by omega)]
    by_contra hne
    exact no_tick_in_pass d b hr hj (fun i a b' => no i a (by omega)) hne

/-- With the lander on the surface, the engines are shut down at that instant
or later, for each of the two designs. A full pass after this instant reads
the two values, so it has a call of `engine_cutoff`, and the call returns. -/
theorem cuts_after_landing (keep : Bool) (w : Surface (system t)) (d : DriversW t) (c : ClockW t)
    (r : ReplyW t) (f : FunctionB keep t) (b : TimingB t) {n : Nat}
    (land : t n landed = true) : ∃ k, t (n + k) cutoff = true := by
  have landed_stays : ∀ a n, a ≤ n → t a landed = true → t n landed = true := fun a n h ha =>
    stays (f := fun n => t n landed) w.stays h ha
  have fn_at : ∀ {x : Nat} {g : Fn}, Returned t x → (histRun t (x + 1)).fn = g →
      (histRun t x).fn = g := fun ret h => by
    rw [← fn_of_not_called fun h => not_both d b h ret]
    exact h
  have sensor_on : ∀ j, n ≤ j → t j sensor = true := fun j hj =>
    w.contact j (landed_stays n j hj land)
  have low_on : ∀ j, n ≤ j → t j low = true := fun j hj =>
    w.low j (landed_stays n j hj land)
  obtain ⟨e₁, he₁, w₁⟩ := waits_after c b n
  obtain ⟨e₂, he₂, w₂⟩ := waits_after c b (e₁ + 1)
  obtain ⟨rs, rr, cut⟩ := f.pass e₂ ⟨by rw [called_eq]; exact w₂.1, w₂.2⟩
  have after : ∀ {x : Nat}, (∀ j, x < j → j < e₂ → ¬Waits t j) → e₁ ≤ x := fun no => by
    by_contra h
    exact no e₁ (by omega) (by omega) w₁
  have seen : (callsRun keep t e₂).st.seen = true := by
    rcases readSensor_source keep e₂ rs with ⟨x, hx, ret, fn, no⟩ | no
    · refine seen_of_return keep ret fn ?_ e₂ hx no
      rw [d.sensor x ⟨ret, fn_at ret fn⟩]
      exact sensor_on x (by have := after no; omega)
    · exact absurd w₁ (no e₁ (by omega))
  have low : (callsRun keep t e₂).st.low = true := by
    rcases readRadar_source keep e₂ rr with ⟨x, hx, ret, fn, val, no⟩ | no
    · rw [val, d.low x ⟨ret, fn_at ret fn⟩]
      exact low_on x (by have := after no; omega)
    · exact absurd w₁ (no e₁ (by omega))
  obtain ⟨c₀, hc₀, called, hfn, no⟩ := cut_source keep e₂ (cut ⟨seen, low⟩)
  have hc₁ := after no
  obtain ⟨hp, hf⟩ := pending_of_called called
  have busy₀ : (histRun t (c₀ + 1)).busy = true :=
    (Hist.busy_iff _).mpr ⟨hp, by rw [hf, hfn]; decide⟩
  obtain ⟨k, hk⟩ := r (c₀ + 1)
  obtain ⟨x, hx₁, -, -, hx₃, hall⟩ :=
    rise_after (fun j => !(histRun t j).busy) (c₀ + 1) k (by simp [busy₀]) (by simp [hk])
  have busy_on : ∀ j, c₀ + 1 ≤ j → j ≤ x → (histRun t j).busy = true := fun j a b' => by
    simpa using hall j a b'
  have no_call : ∀ j, c₀ + 1 ≤ j → j ≤ x → ¬Called t j := fun j a b' hc => by
    have := b.legal j hc
    rw [((Hist.busy_iff _).mp (busy_on j a b')).1] at this
    exact Bool.noConfusion this
  have fnx : (histRun t x).fn = Fn.engine_cutoff := by
    rw [fn_stable hx₁ fun j a b' => no_call j a (by omega), hf, hfn]
  obtain ⟨px, fx⟩ := (Hist.busy_iff _).mp (busy_on x hx₁ (le_refl x))
  have ncx := no_call x hx₁ (le_refl x)
  have ret : Returned t x := by
    have np : (histRun t (x + 1)).pending = false := by
      by_contra hpp
      rw [Bool.not_eq_false] at hpp
      have : (histRun t (x + 1)).busy = true :=
        (Hist.busy_iff _).mpr ⟨hpp, by rw [fn_of_not_called ncx]; exact fx⟩
      simp [this] at hx₃
    rcases (ended_of_pending px np).2 with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h fx
  refine ⟨x - n, ?_⟩
  rw [show n + (x - n) = x by omega]
  exact d.cutoff x ⟨ret, fnx⟩

/-- **Obligation 1 of the join, for the filtering design.** The domain
knowledge of the software, the designed behavior of the function part and the
designed behavior of the timing part give the filtering design. -/
public theorem filter_design (w : WorldW (system t)) (d : DriversW t) (e : EngineW t) (c : ClockW t)
    (r : ReplyW t) (f : FunctionB false t) (b : TimingB t) :
    FilterDesign (system t) := by
  have landed_stays : ∀ a n, a ≤ n → t a landed = true → t n landed = true := fun a n h ha =>
    stays (f := fun n => t n landed) w.reviewed.surface.stays h ha
  have low_stays : ∀ a n, a ≤ n → t a low = true → t n low = true := fun a n h ha =>
    stays (f := fun n => t n low) w.reviewed.surface.lowStays h ha
  have fn_at : ∀ {x : Nat} {g : Fn}, Returned t x → (histRun t (x + 1)).fn = g →
      (histRun t x).fn = g := fun ret h => by
    rw [← fn_of_not_called fun h => not_both d b h ret]
    exact h
  refine ⟨fun n hc => ?_, fun n hn => ?_⟩
  · -- The first step where the engines are shut down is in a call of
    -- `engine_cutoff`. The call needs `seen` and `low`: two returns in its pass.
    have hc : t n cutoff = true := hc
    have h0 : t 0 cutoff = false := w.run
    obtain ⟨m, -, hmn, hm₀, hm₁, -⟩ := rise_after (fun j => t j cutoff) 0 n h0 (by simpa using hc)
    obtain ⟨hp, hf⟩ := e (m + 1) ⟨rfl, hm₀, hm₁⟩
    obtain ⟨c₀, hc₀, hcalled, hfn, -⟩ := called_of_pending (m + 1) hp
    obtain ⟨hseen, hlow⟩ :=
      f.cutNeeds c₀ ⟨by rw [called_eq]; exact hcalled, by rw [← hfn]; exact hf⟩
    obtain ⟨r₁, hr₁, ret₁, fn₁, val₁, no₁⟩ := seen_source c₀ hseen
    obtain ⟨r₂, hr₂, ret₂, fn₂, val₂, no₂⟩ := low_source c₀ hlow
    have s₁ : t r₁ sensor = true := by
      rw [← d.sensor r₁ ⟨ret₁, fn_at ret₁ fn₁⟩]
      exact val₁
    have l₂ : t r₂ low = true := by
      rw [← d.low r₂ ⟨ret₂, fn_at ret₂ fn₂⟩]
      exact val₂
    -- The lander was on the surface at the return of `read_sensor`. If not,
    -- the legs deployed then, and `low` is false to the end of the period.
    have land : t r₁ landed = true := by
      by_contra hl
      rw [Bool.not_eq_true] at hl
      have dep : t r₁ deploying = true := w.reviewed.spurious r₁ ⟨s₁, hl⟩
      rcases Nat.le_total r₁ r₂ with h | h
      · have pc := period_const d b (e := r₂) ret₁ (fun j a b' => no₁ j a (by omega))
        have h₂ : t (r₁ + (r₂ - r₁)) low = false :=
          w.slow r₁ dep (r₂ - r₁) fun j hj => pc (r₁ + j) (by omega) (by omega)
        rw [show r₁ + (r₂ - r₁) = r₂ by omega, l₂] at h₂
        exact Bool.noConfusion h₂
      · have h₁ : t r₁ low = true := low_stays r₂ r₁ h l₂
        have h₂ : t r₁ low = false := w.reviewed.high r₁ dep
        rw [h₁] at h₂
        exact Bool.noConfusion h₂
    have here : t n landed = true := landed_stays r₁ n (by omega) land
    exact ⟨w.reviewed.surface.low n here, w.reviewed.surface.contact n here⟩
  · -- A report below 40 m is a report at contact.
    obtain ⟨hs, hl⟩ : t n sensor = true ∧ t n low = true := hn
    have land : t n landed = true := by
      by_contra h
      rw [Bool.not_eq_true] at h
      have h₂ : t n low = false := w.reviewed.high n (w.reviewed.spurious n ⟨hs, h⟩)
      rw [hl] at h₂
      exact Bool.noConfusion h₂
    exact cuts_after_landing false w.reviewed.surface d c r f b land

/-- **Obligation 1 of the join, for the latching design.** With the naive
domain knowledge, the designed behavior of the function part of the latching
design and the designed behavior of the timing part give the latching
design. -/
public theorem latch_design (w : NaiveW (system t)) (d : DriversW t) (e : EngineW t) (c : ClockW t)
    (r : ReplyW t) (f : FunctionB true t) (b : TimingB t) :
    LatchDesign (system t) := by
  have fn_at : ∀ {x : Nat} {g : Fn}, Returned t x → (histRun t (x + 1)).fn = g →
      (histRun t x).fn = g := fun ret h => by
    rw [← fn_of_not_called fun h => not_both d b h ret]
    exact h
  -- The first step where the engines are shut down is in a call of
  -- `engine_cutoff`. The call needs `seen` and `low`: two returns before it.
  have source : ∀ n, t n cutoff = true →
      ∃ r₁ r₂, r₁ < n ∧ r₂ < n ∧ t r₁ sensor = true ∧ t r₂ low = true := by
    intro n hc
    have h0 : t 0 cutoff = false := w.run
    obtain ⟨m, -, hmn, hm₀, hm₁, -⟩ := rise_after (fun j => t j cutoff) 0 n h0 (by simpa using hc)
    obtain ⟨hp, hf⟩ := e (m + 1) ⟨rfl, hm₀, hm₁⟩
    obtain ⟨c₀, hc₀, hcalled, hfn, -⟩ := called_of_pending (m + 1) hp
    obtain ⟨hseen, hlow⟩ :=
      f.cutNeeds c₀ ⟨by rw [called_eq]; exact hcalled, by rw [← hfn]; exact hf⟩
    obtain ⟨r₁, hr₁, ret₁, fn₁, val₁⟩ := seen_ever c₀ hseen
    obtain ⟨r₂, hr₂, ret₂, fn₂, val₂⟩ := low_ever c₀ hlow
    refine ⟨r₁, r₂, by omega, by omega, ?_, ?_⟩
    · rw [← d.sensor r₁ ⟨ret₁, fn_at ret₁ fn₁⟩]
      exact val₁
    · rw [← d.low r₂ ⟨ret₂, fn_at ret₂ fn₂⟩]
      exact val₂
  refine ⟨fun n hc => ?_, fun n no => ?_, fun n hn => ?_⟩
  · obtain ⟨-, r₂, -, h₂, -, l⟩ := source n hc
    exact stays (f := fun n => t n low) w.surface.lowStays (show r₂ ≤ n by omega) l
  · by_contra hc
    rw [Bool.not_eq_false] at hc
    obtain ⟨r₁, -, h₁, -, s, -⟩ := source n hc
    exact no r₁ (by omega) s
  · exact cuts_after_landing true w.surface d c r f b (w.onlyContact n hn.1)

end LanderSteps.Architecture
