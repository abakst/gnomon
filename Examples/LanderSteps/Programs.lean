module

public import Examples.LanderSteps.Adequacy

/-!
# lander with steps: the two programs

A reviewer does not need to read this file.

The claims of the game form need strategies. This file has two programs
(`Game.Program`), and what each fair run of them satisfies.

- `softProgram keep`: the flight software, of the latching design if `keep`
  is true and of the filtering design if not. When no call is pending and an
  entry function is open, it issues the next call of the pass, or it returns
  from the entry function (`nextCall`). Each fair run
  satisfies the function part (`SoftRun.function`). If each call returns, it
  satisfies the specification of the timing part (`SoftRun.timing`).
- `serveProgram`: the drivers, the clock and the engines. They answer the
  pending call. When no entry function is open, the clock ends the period:
  the platform calls `step`. Each fair run satisfies the statements about them
  (`Served.drivers`, `Served.engine`, `Served.inPass`, `Served.runs`,
  `Served.reply`).

`serveProgram` has two uses: as the strategy of the parts that left the
machine, and as the strategy with which the environment of the software
keeps its domain knowledge true.
-/

open DarkCorners

namespace LanderSteps.Architecture

variable {t u : Trace Sig} {k : Nat} {own : Nat → Prop}

public theorem called_iff (t : Trace Sig) (n : Nat) :
    Called t (n + 1) ↔ t (n + 1) cbit ≠ t n cbit := by
  simp [Called, histRun, Hist.called, Hist.next]

theorem returned_iff (t : Trace Sig) (n : Nat) :
    Returned t (n + 1) ↔ t (n + 1) rbit ≠ t n rbit := by
  simp [Returned, histRun, Hist.returned, Hist.next]

/-- After a tick while no entry function is open, with no call in the
same step, no call is pending. -/
theorem not_pending_of_ticked {n : Nat} (ht : Ticked t n)
    (hf : (histRun t n).fn = Fn.finish) (hc : ¬Called t n) :
    (histRun t (n + 1)).pending = false := by
  unfold Called at hc
  unfold Ticked at ht
  rw [pending_succ, Bool.not_eq_true] at *
  rw [hc, ht]
  simp [hf]

public theorem at_ {P : Nat → Prop} {n x : Nat} (h : n ≤ x) (hx : P x) : ∃ j, P (n + j) := by
  refine ⟨x - n, ?_⟩
  rw [show n + (x - n) = x by omega]
  exact hx

/-! ## The software -/

/-- The next call of a pass: the two reads, the command if the two values of
the ghost are true, then the return (`finish`). The ghost has the design: for the
latching design it keeps the two values from one pass to the next. -/
@[expose] public def nextCall (st : St) : Fn :=
  if st.readSensor = false then .read_sensor
  else if st.readRadar = false then .below_40m
  else if st.seen = true ∧ st.low = true ∧ st.cut = false then .engine_cutoff
  else .finish

theorem nextCall_sensor {st : St} (h : nextCall st = Fn.read_sensor) : st.readSensor = false := by
  obtain ⟨a, b, c, d, e⟩ := st
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem nextCall_radar {st : St} (h : nextCall st = Fn.below_40m) : st.readRadar = false := by
  obtain ⟨a, b, c, d, e⟩ := st
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem nextCall_cutoff {st : St} (h : nextCall st = Fn.engine_cutoff) :
    st.seen = true ∧ st.low = true ∧ st.cut = false := by
  obtain ⟨a, b, c, d, e⟩ := st
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem nextCall_wait {st : St} (h : nextCall st = Fn.finish) :
    st.readSensor = true ∧ st.readRadar = true ∧
      (st.seen = true ∧ st.low = true → st.cut = true) := by
  obtain ⟨a, b, c, d, e⟩ := st
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- What a fair run of the software satisfies, with no word about a game.
Each call is the next call of the pass, and no call is pending then. When no
call is pending, a call comes. -/
public structure SoftRun (keep : Bool) (t : Trace Sig) : Prop where
  issue : ∀ n, Called t n → (histRun t n).pending = false ∧
    t n call = nextCall (callsRun keep t n).st ∧ ¬Returned t n
  progress : ∀ m, (histRun t m).pending = false → ∃ c, m ≤ c ∧ Called t c

/-- A fair run satisfies the function part. -/
public theorem SoftRun.function {keep : Bool} (r : SoftRun keep t) : FunctionB keep t where
  cutNeeds n h := by
    rw [called_eq] at h
    obtain ⟨-, hc, -⟩ := r.issue n h.1
    have := nextCall_cutoff (hc.symm.trans h.2)
    exact ⟨this.1, this.2.1⟩
  pass n h := by
    rw [called_eq] at h
    obtain ⟨-, hc, -⟩ := r.issue n h.1
    exact nextCall_wait (hc.symm.trans h.2)

/-! ### A pass has each driver function one time -/

/-- The history of the timing part against the ghost of the function part:
a call of this pass has returned, or it is the pending call. -/
public structure Inv (h : Hist) (st : St) : Prop where
  sensor : h.sensorRead = true →
    st.readSensor = true ∨ (h.pending = true ∧ h.fn = Fn.read_sensor)
  radar : h.radarRead = true →
    st.readRadar = true ∨ (h.pending = true ∧ h.fn = Fn.below_40m)
  cut : h.cut = true → st.cut = true

section Step
variable (keep : Bool) (g : St) (cd rt res : Bool) (cl fn : Fn)

theorem St.step_flags (h : ¬(cd = true ∧ cl = Fn.finish)) :
    (g.readSensor = true → (St.step keep g cd cl rt fn res).readSensor = true) ∧
      (g.readRadar = true → (St.step keep g cd cl rt fn res).readRadar = true) ∧
        (g.cut = true → (St.step keep g cd cl rt fn res).cut = true) := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases rt <;> cases cl <;> cases fn <;>
    simp_all [St.step, St.call, St.ret]

theorem St.step_ret_sensor (h₁ : rt = true) (h₂ : fn = Fn.read_sensor) :
    (St.step keep g cd cl rt fn res).readSensor = true := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases cl <;> simp_all [St.step, St.call, St.ret]

theorem St.step_ret_radar (h₁ : rt = true) (h₂ : fn = Fn.below_40m) :
    (St.step keep g cd cl rt fn res).readRadar = true := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases cd <;> cases cl <;> simp_all [St.step, St.call, St.ret]

theorem St.step_call_cut (h₁ : cd = true) (h₂ : cl = Fn.engine_cutoff) :
    (St.step keep g cd cl rt fn res).cut = true := by
  obtain ⟨seen, low, rs, rr, cut⟩ := g
  cases rt <;> cases fn <;> simp_all [St.step, St.call, St.ret]

end Step

theorem sensorRead_succ (t : Trace Sig) (n : Nat) : (histRun t (n + 1)).sensorRead =
    if (histRun t n).called (t n cbit) then
      (decide (t n call ≠ Fn.finish) &&
        ((histRun t n).sensorRead || decide (t n call = Fn.read_sensor)))
    else (histRun t n).sensorRead :=
  rfl

theorem radarRead_succ (t : Trace Sig) (n : Nat) : (histRun t (n + 1)).radarRead =
    if (histRun t n).called (t n cbit) then
      (decide (t n call ≠ Fn.finish) &&
        ((histRun t n).radarRead || decide (t n call = Fn.below_40m)))
    else (histRun t n).radarRead :=
  rfl

theorem cut_succ (t : Trace Sig) (n : Nat) : (histRun t (n + 1)).cut =
    if (histRun t n).called (t n cbit) then
      (decide (t n call ≠ Fn.finish) &&
        ((histRun t n).cut || decide (t n call = Fn.engine_cutoff)))
    else (histRun t n).cut :=
  rfl

/-- In a fair run, the relation `Inv` is true at each instant. -/
theorem SoftRun.inv {keep : Bool} (r : SoftRun keep t) :
    ∀ n, Inv (histRun t n) (callsRun keep t n).st := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun h => absurd h (by simp [histRun]), fun h => absurd h (by simp [histRun]),
      fun h => absurd h (by simp [histRun])⟩
  | succ n ih =>
    by_cases hc : Called t n
    · obtain ⟨hp, -, hr⟩ := r.issue n hc
      obtain ⟨hp', hf'⟩ := pending_of_called hc
      have hc' : (histRun t n).called (t n cbit) = true := hc
      have hr' : (histRun t n).returned (t n rbit) = false := by
        simpa [Returned] using hr
      have not_pending : ∀ {f : Fn}, ¬((histRun t n).pending = true ∧ (histRun t n).fn = f) :=
        fun h => by rw [hp] at h; exact Bool.noConfusion h.1
      have flags : t n call ≠ Fn.finish → _ :=
        fun hw => St.step_flags keep (callsRun keep t n).st true false (t n result)
          (t n call) (histRun t (n + 1)).fn (fun h => hw h.2)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [sensorRead_succ, hc'] at h
        simp only [ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h.2 with h₂ | h₂
        · rw [st_succ, hc', hr']
          exact Or.inl ((flags h.1).1 ((ih.sensor h₂).resolve_right not_pending))
        · exact Or.inr ⟨hp', by rw [hf', h₂]⟩
      · rw [radarRead_succ, hc'] at h
        simp only [ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h.2 with h₂ | h₂
        · rw [st_succ, hc', hr']
          exact Or.inl ((flags h.1).2.1 ((ih.radar h₂).resolve_right not_pending))
        · exact Or.inr ⟨hp', by rw [hf', h₂]⟩
      · rw [cut_succ, hc'] at h
        simp only [ite_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        rw [st_succ, hc', hr']
        rcases h.2 with h₂ | h₂
        · exact (flags h.1).2.2 (ih.cut h₂)
        · exact St.step_call_cut _ _ _ _ _ _ _ rfl h₂
    · have hc' : (histRun t n).called (t n cbit) = false := by simpa [Called] using hc
      have flags := St.step_flags keep (callsRun keep t n).st false
        ((histRun t n).returned (t n rbit)) (t n result) (t n call) (histRun t (n + 1)).fn (by simp)
      have hfn := fn_of_not_called hc
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [sensorRead_succ, hc'] at h
        rw [st_succ, hc']
        rcases ih.sensor h with h₁ | ⟨h₁, h₂⟩
        · exact Or.inl (flags.1 h₁)
        · by_cases hr : Returned t n
          · exact Or.inl (St.step_ret_sensor _ _ _ _ _ _ _ hr (by rw [hfn, h₂]))
          · refine Or.inr ⟨?_, by rw [hfn, h₂]⟩
            by_contra hn
            rw [Bool.not_eq_true] at hn
            rcases (ended_of_pending h₁ hn).2 with ⟨h₃, -⟩ | ⟨-, h₃⟩
            · exact hr h₃
            · rw [h₂] at h₃
              exact Fn.noConfusion h₃
      · rw [radarRead_succ, hc'] at h
        rw [st_succ, hc']
        rcases ih.radar h with h₁ | ⟨h₁, h₂⟩
        · exact Or.inl (flags.2.1 h₁)
        · by_cases hr : Returned t n
          · exact Or.inl (St.step_ret_radar _ _ _ _ _ _ _ hr (by rw [hfn, h₂]))
          · refine Or.inr ⟨?_, by rw [hfn, h₂]⟩
            by_contra hn
            rw [Bool.not_eq_true] at hn
            rcases (ended_of_pending h₁ hn).2 with ⟨h₃, -⟩ | ⟨-, h₃⟩
            · exact hr h₃
            · rw [h₂] at h₃
              exact Fn.noConfusion h₃
      · rw [cut_succ, hc'] at h
        rw [st_succ, hc']
        exact flags.2.2 (ih.cut h)

/-- With `Inv` and no pending call, the next call of the pass is not a
second call of its function. -/
theorem short_of_inv {h : Hist} {st : St} (I : Inv h st) (hp : h.pending = false) :
    h.repeats (nextCall st) = false := by
  have not_pending : ∀ {f : Fn}, ¬(h.pending = true ∧ h.fn = f) :=
    fun h' => by rw [hp] at h'; exact Bool.noConfusion h'.1
  by_contra hne
  rw [Bool.not_eq_false] at hne
  cases hn : nextCall st with
  | finish => rw [hn] at hne; exact Bool.noConfusion hne
  | read_sensor =>
    rw [hn] at hne
    have := (I.sensor hne).resolve_right not_pending
    rw [nextCall_sensor hn] at this
    exact Bool.noConfusion this
  | below_40m =>
    rw [hn] at hne
    have := (I.radar hne).resolve_right not_pending
    rw [nextCall_radar hn] at this
    exact Bool.noConfusion this
  | engine_cutoff =>
    rw [hn] at hne
    have := I.cut hne
    rw [(nextCall_cutoff hn).2.2] at this
    exact Bool.noConfusion this

/-! ### Each pass ends -/

/-- The number of the driver functions that the pass has not used. -/
@[expose] public def mu (st : St) : Nat :=
  (if st.readSensor then 0 else 1) + (if st.readRadar then 0 else 1) + (if st.cut then 0 else 1)

theorem mu_le {a b : St} (h₁ : a.readSensor = true → b.readSensor = true)
    (h₂ : a.readRadar = true → b.readRadar = true) (h₃ : a.cut = true → b.cut = true) :
    mu b ≤ mu a := by
  obtain ⟨_, _, x, y, z⟩ := a
  obtain ⟨_, _, x', y', z'⟩ := b
  revert h₁ h₂ h₃
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;> simp [mu]

theorem mu_lt {a b : St} (h₁ : a.readSensor = true → b.readSensor = true)
    (h₂ : a.readRadar = true → b.readRadar = true) (h₃ : a.cut = true → b.cut = true)
    (strict : (a.readSensor = false ∧ b.readSensor = true) ∨
      (a.readRadar = false ∧ b.readRadar = true) ∨ (a.cut = false ∧ b.cut = true)) :
    mu b < mu a := by
  obtain ⟨_, _, x, y, z⟩ := a
  obtain ⟨_, _, x', y', z'⟩ := b
  revert h₁ h₂ h₃ strict
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;> simp [mu]

/-- With no return of an entry function, the pass keeps what it has used. -/
theorem flags_stay (keep : Bool) {a b : Nat} (hab : a ≤ b)
    (no : ∀ j, a ≤ j → j < b → ¬Waits t j) :
    ((callsRun keep t a).st.readSensor = true → (callsRun keep t b).st.readSensor = true) ∧
      ((callsRun keep t a).st.readRadar = true → (callsRun keep t b).st.readRadar = true) ∧
        ((callsRun keep t a).st.cut = true → (callsRun keep t b).st.cut = true) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨id, id, id⟩
  | succ b hb ih =>
    obtain ⟨i₁, i₂, i₃⟩ := ih fun j h₁ h₂ => no j h₁ (by omega)
    have f := St.step_flags keep (callsRun keep t b).st ((histRun t b).called (t b cbit))
      ((histRun t b).returned (t b rbit)) (t b result) (t b call) (histRun t (b + 1)).fn
      (no b hb (Nat.lt_succ_self b))
    rw [st_succ]
    exact ⟨fun h => f.1 (i₁ h), fun h => f.2.1 (i₂ h), fun h => f.2.2 (i₃ h)⟩

/-- A pending call that the drivers answer returns, if each call returns. No
call is before the return. -/
theorem SoftRun.settle {keep : Bool} (r : SoftRun keep t) (rp : ReplyW t) {a : Nat}
    (hb : (histRun t a).busy = true) :
    ∃ x, a ≤ x ∧ (∀ j, a ≤ j → j ≤ x → ¬Called t j) ∧ Returned t x ∧
      (histRun t x).fn = (histRun t a).fn ∧ (histRun t (x + 1)).pending = false := by
  obtain ⟨k, hk⟩ := rp a
  obtain ⟨x, hx₁, -, -, hx₃, hall⟩ :=
    rise_after (fun j => !(histRun t j).busy) a k (by simp [hb]) (by simp [hk])
  have busy_on : ∀ j, a ≤ j → j ≤ x → (histRun t j).busy = true := fun j h₁ h₂ => by
    simpa using hall j h₁ h₂
  have no_call : ∀ j, a ≤ j → j ≤ x → ¬Called t j := fun j h₁ h₂ hc => by
    have := (r.issue j hc).1
    rw [((Hist.busy_iff _).mp (busy_on j h₁ h₂)).1] at this
    exact Bool.noConfusion this
  have fnx : (histRun t x).fn = (histRun t a).fn :=
    fn_stable hx₁ fun j h₁ h₂ => no_call j h₁ (by omega)
  obtain ⟨px, fx⟩ := (Hist.busy_iff _).mp (busy_on x hx₁ (le_refl x))
  have ncx := no_call x hx₁ (le_refl x)
  have np : (histRun t (x + 1)).pending = false := by
    by_contra hpp
    rw [Bool.not_eq_false] at hpp
    have : (histRun t (x + 1)).busy = true :=
      (Hist.busy_iff _).mpr ⟨hpp, by rw [fn_of_not_called ncx]; exact fx⟩
    simp [this] at hx₃
  refine ⟨x, hx₁, no_call, ?_, fnx, np⟩
  rcases (ended_of_pending px np).2 with ⟨h, -⟩ | ⟨-, h⟩
  · exact h
  · exact absurd h fx

/-- From an instant with no pending call, the software comes to the return
of the entry function, if each call returns. The induction is on the number of the
driver functions that the pass has not used. -/
theorem SoftRun.reach {keep : Bool} (r : SoftRun keep t) (rp : ReplyW t) : ∀ d m,
    (histRun t m).pending = false → mu (callsRun keep t m).st ≤ d →
      ∃ k, (histRun t (m + k)).waiting = true := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hp hd
    obtain ⟨c', hc', hcalled'⟩ := r.progress m hp
    obtain ⟨c, hmc, -, hcalled, hfirst⟩ :=
      first_true (fun j => (histRun t j).called (t j cbit)) m (c' - m)
        (by rw [show m + (c' - m) = c' by omega]; exact hcalled')
    have hcalled : Called t c := hcalled
    have no : ∀ j, m ≤ j → j < c → ¬Waits t j := fun j h₁ h₂ h => by
      have h₃ : (histRun t j).called (t j cbit) = false := hfirst j h₁ h₂
      have h₄ : (histRun t j).called (t j cbit) = true := h.1
      rw [h₃] at h₄
      exact Bool.noConfusion h₄
    obtain ⟨f₁, f₂, f₃⟩ := flags_stay keep hmc no
    obtain ⟨-, hcall, -⟩ := r.issue c hcalled
    obtain ⟨hp₁, hf₁⟩ := pending_of_called hcalled
    by_cases hw : nextCall (callsRun keep t c).st = Fn.finish
    · exact at_ (P := fun j => (histRun t j).waiting = true) (show m ≤ c + 1 by omega)
        ((Hist.waiting_iff _).mpr ⟨hp₁, by rw [hf₁, hcall, hw]⟩)
    · have hne : t c call ≠ Fn.finish := by rw [hcall]; exact hw
      have busy : (histRun t (c + 1)).busy = true :=
        (Hist.busy_iff _).mpr ⟨hp₁, by rw [hf₁]; exact hne⟩
      obtain ⟨x, hx, nocall, ret, fnx, np⟩ := r.settle rp busy
      have fn_x : (histRun t (x + 1)).fn = nextCall (callsRun keep t c).st := by
        rw [fn_of_not_called (nocall x hx (le_refl x)), fnx, hf₁, hcall]
      -- From the call to the return, the pass keeps what it has used.
      have no' : ∀ j, c ≤ j → j < x + 1 → ¬Waits t j := fun j h₁ h₂ h => by
        rcases Nat.eq_or_lt_of_le h₁ with rfl | h₃
        · exact hne h.2
        · exact nocall j h₃ (by omega) h.1
      obtain ⟨g₁, g₂, g₃⟩ := flags_stay keep (show c ≤ x + 1 by omega) no'
      have stx := st_succ keep t x
      have strict : mu (callsRun keep t (x + 1)).st < mu (callsRun keep t c).st := by
        refine mu_lt g₁ g₂ g₃ ?_
        cases hn : nextCall (callsRun keep t c).st with
        | finish => exact absurd hn hw
        | read_sensor =>
          refine Or.inl ⟨nextCall_sensor hn, ?_⟩
          rw [stx]
          exact St.step_ret_sensor _ _ _ _ _ _ _ ret (by rw [fn_x, hn])
        | below_40m =>
          refine Or.inr (Or.inl ⟨nextCall_radar hn, ?_⟩)
          rw [stx]
          exact St.step_ret_radar _ _ _ _ _ _ _ ret (by rw [fn_x, hn])
        | engine_cutoff =>
          refine Or.inr (Or.inr ⟨(nextCall_cutoff hn).2.2, ?_⟩)
          have h₁ : (callsRun keep t (c + 1)).st.cut = true := by
            rw [st_succ]
            exact St.step_call_cut _ _ _ _ _ _ _ hcalled (by rw [hcall, hn])
          exact (flags_stay keep (show c + 1 ≤ x + 1 by omega)
            fun j a b h => nocall j a (by omega) h.1).2.2 h₁
      have le : mu (callsRun keep t c).st ≤ mu (callsRun keep t m).st := mu_le f₁ f₂ f₃
      obtain ⟨k, hk⟩ := ih _ (by omega) (x + 1) np (le_refl _)
      exact at_ (P := fun j => (histRun t j).waiting = true) (show m ≤ x + 1 + k by omega) hk

/-- A fair run satisfies the specification of the timing part and
`Function.pass_short`, if each call returns. -/
theorem SoftRun.timing {keep : Bool} (r : SoftRun keep t) (rp : ReplyW t) : TimingS t where
  legal n h := (r.issue n h).1
  short n h := by
    obtain ⟨hp, hc, -⟩ := r.issue n h
    rw [hc]
    exact short_of_inv (r.inv n) hp
  recur n := by
    cases hp : (histRun t n).pending
    · exact r.reach rp _ n hp (le_refl _)
    · by_cases hf : (histRun t n).fn = Fn.finish
      · exact ⟨0, (Hist.waiting_iff _).mpr ⟨hp, hf⟩⟩
      · obtain ⟨x, hx, -, -, -, np⟩ := r.settle rp ((Hist.busy_iff _).mpr ⟨hp, hf⟩)
        obtain ⟨k, hk⟩ := r.reach rp _ (x + 1) np (le_refl _)
        exact at_ (P := fun j => (histRun t j).waiting = true) (show n ≤ x + 1 + k by omega) hk

/-- A fair run has at most one call of each driver function in a pass. -/
public theorem SoftRun.short {keep : Bool} (r : SoftRun keep t) : PassShort t :=
  (passShort_iff t).mpr fun n h => by
    obtain ⟨hp, hc, -⟩ := r.issue n h
    rw [hc]
    exact short_of_inv (r.inv n) hp

/-- A fair run satisfies the specification of the timing part, if each call
returns. -/
public theorem SoftRun.timingP {keep : Bool} (r : SoftRun keep t) (rp : ReplyW t) : TimingP t :=
  ((timingS_iff_parts t).mp (r.timing rp)).1

/-! ### The program -/

/-- The state after a call of the function `f`. -/
@[expose] public def softMove (f : Fn) (s : State Sig) : State Sig := fun p =>
  match p with
  | call => f
  | cbit => !(s cbit)
  | p => s p

theorem softMove_congr {f : Fn} {s s' : State Sig} (hb : s cbit = s' cbit) {p : Phen}
    (hp : s p = s' p) : softMove f s p = softMove f s' p := by
  unfold softMove
  split
  · rfl
  · rw [hb]
  · exact hp

/-- What the software reads. -/
@[expose] public def softSees : List Phen := [call, cbit, result, rbit, period]

/-- The flight software, as a program of a player that sees the channel and
the period. When no call is pending, it issues the next call of the pass. -/
@[expose] public noncomputable def softProgram (keep : Bool) (X : Game.Player Sig Bool) (ha : true ∈ X.agents)
    (sees : ∀ p ∈ softSees, p ∈ X.sees) : Game.Program X (Hist × Calls) where
  agent := true
  agent_mem := ha
  init := ({}, {})
  next := fun g s => (g.1.next (s call) (s cbit) (s rbit) (s period),
    g.2.next keep (s call) (s cbit) (s result) (s rbit))
  move := fun g s =>
    if (g.1.next (s call) (s cbit) (s rbit) (s period)).pending = true then none
    else some (softMove (nextCall (g.2.next keep (s call) (s cbit) (s result) (s rbit)).st) s)
  next_sees := fun g s s' h => by
    rw [h call (sees _ (by decide)), h cbit (sees _ (by decide)), h rbit (sees _ (by decide)),
      h period (sees _ (by decide)), h result (sees _ (by decide))]
  move_sees := fun g s s' h => by
    have key : ∀ (c : Bool) (f : Fn),
        X.SameMove ((if c = true then none else some (softMove f s)).map fun m => (true, m))
          ((if c = true then none else some (softMove f s')).map fun m => (true, m)) := by
      intro c f
      cases c
      · exact ⟨rfl, fun p hp =>
          softMove_congr (h cbit (sees _ (by decide))) (h p (X.controls_sees hp))⟩
      · trivial
    simp only [h call (sees _ (by decide)), h cbit (sees _ (by decide)),
      h rbit (sees _ (by decide)), h period (sees _ (by decide)), h result (sees _ (by decide))]
    exact key _ _

section
variable {keep : Bool} {X : Game.Player Sig Bool} {ha : true ∈ X.agents}
  {sees : ∀ p ∈ softSees, p ∈ X.sees}

theorem soft_ghost (t : Trace Sig) (n : Nat) :
    (softProgram keep X ha sees).ghost t n = (histRun t n, callsRun keep t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (softProgram keep X ha sees).next _ _ = _
    rw [ih]
    rfl

theorem soft_move (t : Trace Sig) (n : Nat) :
    (softProgram keep X ha sees).move ((softProgram keep X ha sees).ghost t n) (t n) =
      if (histRun t (n + 1)).pending = true then none
      else some (softMove (nextCall (callsRun keep t (n + 1)).st) (t n)) := by
  rw [soft_ghost]
  rfl

/-- A fair run of the program is a fair run of the software. -/
public theorem softRun_of_run (hc : call ∈ X.controls) (hb : cbit ∈ X.controls)
    (hr : rbit ∉ X.controls) (run : (softProgram keep X ha sees).RunFrom 0 t own) :
    SoftRun keep t where
  issue n h := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => exact absurd h (not_called_zero t)
      | succ n => exact ⟨n, rfl⟩
    have hcb := (called_iff t n).mp h
    have own_n : own n := by
      by_contra ho
      exact hcb (run.other n (Nat.zero_le n) ho cbit hb)
    obtain ⟨s, hs, hstep⟩ := run.step n (Nat.zero_le n) own_n
    rw [soft_move] at hs
    by_cases hp : (histRun t (n + 1)).pending = true
    · simp only [hp, ite_true] at hs
      exact absurd hs nofun
    · simp only [hp] at hs
      obtain rfl := Option.some.inj hs
      refine ⟨by simpa using hp, ?_, ?_⟩
      · rw [hstep, X.merge_of_mem hc]
        rfl
      · have : t (n + 1) rbit = t n rbit := by
          rw [hstep, X.merge_of_not_mem hr]
        exact fun h => (returned_iff t n).mp h this
  progress m hp := by
    obtain ⟨m', hm', h⟩ := run.fair m
    rcases h with ho | hn
    · obtain ⟨s, hs, hstep⟩ := run.step m' (Nat.zero_le _) ho
      rw [soft_move] at hs
      by_cases hp' : (histRun t (m' + 1)).pending = true
      · simp only [hp', ite_true] at hs
        exact absurd hs nofun
      · simp only [hp'] at hs
        obtain rfl := Option.some.inj hs
        refine ⟨m' + 1, by omega, (called_iff t m').mpr ?_⟩
        rw [hstep, X.merge_of_mem hb]
        show (!(t m' cbit)) ≠ t m' cbit
        cases t m' cbit <;> decide
    · rw [soft_move] at hn
      have hp' : (histRun t (m' + 1)).pending = true := by
        by_contra h
        simp only [h, ite_false] at hn
        exact absurd hn nofun
      obtain ⟨c, h₁, -, h₃⟩ := called_between (show m ≤ m' + 1 by omega) hp hp'
      exact ⟨c, h₁, h₃⟩

end

/-! ## The drivers, the clock and the engines -/

/-- The values that the drivers, the clock and the engines control. -/
public structure Out where
  cutoff : Bool
  result : Bool
  rbit : Bool
  period : Bool

/-- The answer to the pending call. `h` is the history with the present
state. The other arguments are the present values of `sensor`, `low`,
`cutoff`, `result`, `rbit` and `period`.

- `finish` (no entry function is open): the period ends, and the platform
  calls `step`.
- `read_sensor`, `below_40m`: the call returns the value.
- `engine_cutoff`: the engines shut down. In a later step, the call
  returns. -/
@[expose] public def serveOut (h : Hist) (sn lw ct rs rb pd : Bool) : Option Out :=
  if h.pending = true then
    match h.fn with
    | .finish => some ⟨ct, rs, rb, !pd⟩
    | .read_sensor => some ⟨ct, sn, !rb, pd⟩
    | .below_40m => some ⟨ct, lw, !rb, pd⟩
    | .engine_cutoff => if ct = true then some ⟨ct, rs, !rb, pd⟩ else some ⟨true, rs, rb, pd⟩
  else none

section
variable {h : Hist} {sn lw ct rs rb pd : Bool} {o : Out}

theorem serveOut_none : serveOut h sn lw ct rs rb pd = none ↔ h.pending = false := by
  obtain ⟨_, _, _, _, pending, fn, _, _, _, _⟩ := h
  cases pending <;> cases fn <;> cases ct <;> simp [serveOut]

theorem serveOut_spec (he : serveOut h sn lw ct rs rb pd = some o) :
    (o.rbit ≠ rb → h.busy = true ∧ (h.fn = Fn.read_sensor → o.result = sn) ∧
        (h.fn = Fn.below_40m → o.result = lw) ∧ (h.fn = Fn.engine_cutoff → o.cutoff = true)) ∧
      (ct = false → o.cutoff = true → h.pending = true ∧ h.fn = Fn.engine_cutoff) ∧
      (o.period ≠ pd → h.waiting = true) ∧ (ct = true → o.cutoff = true) := by
  obtain ⟨_, _, _, _, pending, fn, _, _, _, _⟩ := h
  obtain ⟨oc, ors, orb, opd⟩ := o
  cases pending <;> cases fn <;> cases ct <;> cases rb <;> cases pd <;>
    simp_all [serveOut, Hist.busy, Hist.waiting]

theorem serveOut_waiting (hw : h.waiting = true) (he : serveOut h sn lw ct rs rb pd = some o) :
    o.period ≠ pd ∧ o.rbit = rb := by
  obtain ⟨_, _, _, _, pending, fn, _, _, _, _⟩ := h
  obtain ⟨oc, ors, orb, opd⟩ := o
  cases pending <;> cases fn <;> cases ct <;> cases rb <;> cases pd <;>
    simp_all [serveOut, Hist.waiting]

theorem serveOut_busy (hb : h.busy = true) (he : serveOut h sn lw ct rs rb pd = some o) :
    o.rbit ≠ rb ∨ (ct = false ∧ o.cutoff = true ∧ o.rbit = rb) := by
  obtain ⟨_, _, _, _, pending, fn, _, _, _, _⟩ := h
  obtain ⟨oc, ors, orb, opd⟩ := o
  cases pending <;> cases fn <;> cases ct <;> cases rb <;> cases pd <;>
    simp_all [serveOut, Hist.busy]

end

/-- What a fair run of the drivers, the clock and the engines satisfies from
the instant `k`, with no word about a game. At each own step they answer the
pending call, and the software does not move. At each other step, their
phenomena do not change. -/
public structure Served (k : Nat) (u : Trace Sig) (own : Nat → Prop) : Prop where
  step : ∀ m, k ≤ m → own m →
    ∃ o, serveOut (histRun u (m + 1)) (u m sensor) (u m low) (u m cutoff) (u m result)
        (u m rbit) (u m period) = some o ∧
      u (m + 1) cutoff = o.cutoff ∧ u (m + 1) result = o.result ∧ u (m + 1) rbit = o.rbit ∧
      u (m + 1) period = o.period ∧ u (m + 1) cbit = u m cbit ∧
      u (m + 1) sensor = u m sensor ∧ u (m + 1) low = u m low
  other : ∀ m, k ≤ m → ¬own m →
    u (m + 1) cutoff = u m cutoff ∧ u (m + 1) rbit = u m rbit ∧ u (m + 1) period = u m period
  fair : ∀ n, ∃ m, n ≤ m ∧ (own m ∨ (histRun u (m + 1)).pending = false)

/-- `Drivers`, at one instant. -/
@[expose] public def DriversAt (u : Trace Sig) (n : Nat) : Prop :=
  Returned u n → (histRun u n).busy = true ∧
    ((histRun u n).fn = Fn.read_sensor → u n result = u n sensor) ∧
    ((histRun u n).fn = Fn.below_40m → u n result = u n low) ∧
    ((histRun u n).fn = Fn.engine_cutoff → u n cutoff = true)

/-- `Engine`, at one instant. -/
@[expose] public def EngineAt (u : Trace Sig) (n : Nat) : Prop :=
  (histRun u n).started = true ∧ cutRun u n = false ∧ u n cutoff = true →
    (histRun u n).pending = true ∧ (histRun u n).fn = Fn.engine_cutoff

/-- `Schedule.pass_fits`, at one instant. -/
@[expose] public def InPassAt (u : Trace Sig) (n : Nat) : Prop :=
  Ticked u n → (histRun u n).waiting = true ∨ (histRun u n).long = true

public theorem driversW_iff : DriversW u ↔ ∀ n, DriversAt u n :=
  ⟨fun d n hr => ⟨d.legal n hr, fun hf => d.sensor n ⟨hr, hf⟩, fun hf => d.low n ⟨hr, hf⟩,
      fun hf => d.cutoff n ⟨hr, hf⟩⟩,
    fun h => ⟨fun n hr => (h n hr).1, fun n hr => (h n hr.1).2.1 hr.2,
      fun n hr => (h n hr.1).2.2.1 hr.2, fun n hr => (h n hr.1).2.2.2 hr.2⟩⟩

public theorem driversAt_zero (u : Trace Sig) : DriversAt u 0 :=
  fun h => absurd h (by simp [Returned, histRun, Hist.returned])

public theorem engineAt_zero (u : Trace Sig) : EngineAt u 0 :=
  fun h => absurd h.1 (by simp [histRun])

public theorem inPassAt_zero (u : Trace Sig) : InPassAt u 0 :=
  fun h => absurd h (by simp [Ticked, histRun, Hist.ticked])

namespace Served

variable (sv : Served k u own)
include sv

theorem driversAt {m : Nat} (hm : k ≤ m) : DriversAt u (m + 1) := by
  intro hr
  have hrb := (returned_iff u m).mp hr
  by_cases ho : own m
  · obtain ⟨o, he, e₁, e₂, e₃, -, -, e₆, e₇⟩ := sv.step m hm ho
    obtain ⟨hb, hs, hl, hc⟩ := (serveOut_spec he).1 (by rw [← e₃]; exact hrb)
    exact ⟨hb, fun hf => by rw [e₂, e₆]; exact hs hf, fun hf => by rw [e₂, e₇]; exact hl hf,
      fun hf => by rw [e₁]; exact hc hf⟩
  · exact absurd (sv.other m hm ho).2.1 hrb

theorem engineAt {m : Nat} (hm : k ≤ m) : EngineAt u (m + 1) := by
  rintro ⟨-, h₁, h₂⟩
  have h₁ : u m cutoff = false := h₁
  by_cases ho : own m
  · obtain ⟨o, he, e₁, -⟩ := sv.step m hm ho
    exact (serveOut_spec he).2.1 h₁ (by rw [← e₁]; exact h₂)
  · rw [(sv.other m hm ho).1, h₁] at h₂
    exact Bool.noConfusion h₂

theorem inPassAt {m : Nat} (hm : k ≤ m) : InPassAt u (m + 1) := by
  intro ht
  have hpd := (ticked_iff u m).mp ht
  by_cases ho : own m
  · obtain ⟨o, he, -, -, -, e₄, -⟩ := sv.step m hm ho
    exact Or.inl ((serveOut_spec he).2.2.1 (by rw [← e₄]; exact hpd))
  · exact absurd (sv.other m hm ho).2.2 hpd

/-- The statements about the drivers, if they are true to the instant `k`. -/
public theorem drivers (pre : ∀ n, n ≤ k → DriversAt u n) : DriversW u :=
  driversW_iff.mpr fun n => by
    by_cases h : n ≤ k
    · exact pre n h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact sv.driversAt (by omega)

/-- The statement about the engines, if it is true to the instant `k`. -/
public theorem engine (pre : ∀ n, n ≤ k → EngineAt u n) : EngineW u := fun n => by
  by_cases h : n ≤ k
  · exact pre n h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact sv.engineAt (by omega)

/-- `Schedule.pass_fits`, if it is true to the instant `k`. -/
public theorem inPass (pre : ∀ n, n ≤ k → InPassAt u n) : ∀ n, InPassAt u n := fun n => by
  by_cases h : n ≤ k
  · exact pre n h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact sv.inPassAt (by omega)

/-- `Clock.clock_runs`: the clock answers the time with no open entry function. -/
public theorem runs (n : Nat) : ∃ j, (histRun u (n + j)).waiting = false := by
  obtain ⟨m, hm, h⟩ := sv.fair (max n k)
  have hnm : n ≤ m := le_trans (le_max_left n k) hm
  have hkm : k ≤ m := le_trans (le_max_right n k) hm
  rcases h with ho | hp
  · cases hw : (histRun u (m + 1)).waiting
    · exact at_ (P := fun j => (histRun u j).waiting = false) (show n ≤ m + 1 by omega) hw
    · obtain ⟨o, he, -, -, -, e₄, e₅, -⟩ := sv.step m hkm ho
      have tick : Ticked u (m + 1) :=
        (ticked_iff u m).mpr (by rw [e₄]; exact (serveOut_waiting hw he).1)
      have nc : ¬Called u (m + 1) := fun hc => (called_iff u m).mp hc e₅
      have np := not_pending_of_ticked tick ((Hist.waiting_iff _).mp hw).2 nc
      exact at_ (P := fun j => (histRun u j).waiting = false) (show n ≤ m + 2 by omega)
        (by simp [Hist.waiting, np])
  · exact at_ (P := fun j => (histRun u j).waiting = false) (show n ≤ m + 1 by omega)
      (by simp [Hist.waiting, hp])

theorem cutoff_stays {m : Nat} (hm : k ≤ m) (h : u m cutoff = true) :
    ∀ j, m ≤ j → u j cutoff = true := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    by_cases ho : own j
    · obtain ⟨o, he, e₁, -⟩ := sv.step j (by omega) ho
      rw [e₁]
      exact (serveOut_spec he).2.2.2 ih
    · rw [(sv.other j (by omega) ho).1]
      exact ih

/-- One own step with a pending call that the drivers answer: the call
returns, or the engines shut down. -/
theorem step_reply {m : Nat} (hm : k ≤ m) (ho : own m) (hb : (histRun u (m + 1)).busy = true) :
    (histRun u (m + 2)).busy = false ∨ (u m cutoff = false ∧ u (m + 1) cutoff = true) := by
  obtain ⟨o, he, e₁, -, e₃, -, e₅, -⟩ := sv.step m hm ho
  rcases serveOut_busy hb he with hrb | ⟨hct, hco, -⟩
  · have ret : Returned u (m + 1) := (returned_iff u m).mpr (by rw [e₃]; exact hrb)
    have nc : ¬Called u (m + 1) := fun hc => (called_iff u m).mp hc e₅
    have np := not_pending_of_returned ret ((Hist.busy_iff _).mp hb).2 nc
    exact Or.inl (by simp [Hist.busy, np])
  · exact Or.inr ⟨hct, by rw [e₁]; exact hco⟩

/-- `Reply.drivers_return`: the drivers answer a pending call. For
`engine_cutoff` they need two own steps. -/
public theorem reply (n : Nat) : ∃ j, (histRun u (n + j)).busy = false := by
  obtain ⟨m₁, hm₁, f₁⟩ := sv.fair (max n k)
  have hnm : n ≤ m₁ := le_trans (le_max_left n k) hm₁
  have hkm : k ≤ m₁ := le_trans (le_max_right n k) hm₁
  have not_busy : ∀ {x : Nat}, (histRun u x).pending = false → (histRun u x).busy = false :=
    fun h => by simp [Hist.busy, h]
  rcases f₁ with ho | hp
  · cases hb : (histRun u (m₁ + 1)).busy
    · exact at_ (P := fun j => (histRun u j).busy = false) (show n ≤ m₁ + 1 by omega) hb
    · rcases sv.step_reply hkm ho hb with h | ⟨-, hc⟩
      · exact at_ (P := fun j => (histRun u j).busy = false) (show n ≤ m₁ + 2 by omega) h
      · obtain ⟨m₂, hm₂, f₂⟩ := sv.fair (m₁ + 1)
        have ct : u m₂ cutoff = true := sv.cutoff_stays (show k ≤ m₁ + 1 by omega) hc m₂ hm₂
        rcases f₂ with ho₂ | hp₂
        · cases hb₂ : (histRun u (m₂ + 1)).busy
          · exact at_ (P := fun j => (histRun u j).busy = false) (show n ≤ m₂ + 1 by omega) hb₂
          · rcases sv.step_reply (by omega) ho₂ hb₂ with h | ⟨hf, -⟩
            · exact at_ (P := fun j => (histRun u j).busy = false) (show n ≤ m₂ + 2 by omega) h
            · rw [ct] at hf
              exact Bool.noConfusion hf
        · exact at_ (P := fun j => (histRun u j).busy = false) (show n ≤ m₂ + 1 by omega)
            (not_busy hp₂)
  · exact at_ (P := fun j => (histRun u j).busy = false) (show n ≤ m₁ + 1 by omega)
      (not_busy hp)

end Served

/-! ### The program -/

/-- The state after an answer. -/
@[expose] public def serveMove (o : Out) (s : State Sig) : State Sig := fun p =>
  match p with
  | cutoff => o.cutoff
  | result => o.result
  | rbit => o.rbit
  | period => o.period
  | p => s p

theorem serveMove_congr {o : Out} {s s' : State Sig} {p : Phen} (hp : s p = s' p) :
    serveMove o s p = serveMove o s' p := by
  unfold serveMove
  split <;> first | rfl | exact hp

/-- What the drivers, the clock and the engines read. -/
@[expose] public def serveSees : List Phen := [call, cbit, rbit, period, sensor, low, cutoff, result]

/-- The drivers, the clock and the engines, as a program of a player that
sees the channel, the period, `sensor`, `low` and `cutoff`. -/
@[expose] public noncomputable def serveProgram (X : Game.Player Sig Bool) (a : Bool) (ha : a ∈ X.agents)
    (sees : ∀ p ∈ serveSees, p ∈ X.sees) : Game.Program X Hist where
  agent := a
  agent_mem := ha
  init := {}
  next := fun g s => g.next (s call) (s cbit) (s rbit) (s period)
  move := fun g s =>
    (serveOut (g.next (s call) (s cbit) (s rbit) (s period)) (s sensor) (s low) (s cutoff)
      (s result) (s rbit) (s period)).map fun o => serveMove o s
  next_sees := fun g s s' h => by
    rw [h call (sees _ (by decide)), h cbit (sees _ (by decide)), h rbit (sees _ (by decide)),
      h period (sees _ (by decide))]
  move_sees := fun g s s' h => by
    have key : ∀ O : Option Out,
        X.SameMove ((O.map fun o => serveMove o s).map fun m => (a, m))
          ((O.map fun o => serveMove o s').map fun m => (a, m)) := by
      intro O
      cases O with
      | none => trivial
      | some o => exact ⟨rfl, fun p hp => serveMove_congr (h p (X.controls_sees hp))⟩
    simp only [h call (sees _ (by decide)), h cbit (sees _ (by decide)),
      h rbit (sees _ (by decide)), h period (sees _ (by decide)), h sensor (sees _ (by decide)),
      h low (sees _ (by decide)), h cutoff (sees _ (by decide)), h result (sees _ (by decide))]
    exact key _

theorem merge_same {X : Game.Player Sig Bool} {last s : State Sig} {p : Phen}
    (h : s p = last p) : X.merge last s p = last p := by
  unfold Game.Player.merge
  split
  · exact h
  · rfl

section
variable {X : Game.Player Sig Bool} {a : Bool} {ha : a ∈ X.agents}
  {sees : ∀ p ∈ serveSees, p ∈ X.sees}

theorem serve_ghost (u : Trace Sig) (n : Nat) :
    (serveProgram X a ha sees).ghost u n = histRun u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (serveProgram X a ha sees).next _ _ = _
    rw [ih]
    rfl

theorem serve_move (u : Trace Sig) (n : Nat) :
    (serveProgram X a ha sees).move ((serveProgram X a ha sees).ghost u n) (u n) =
      (serveOut (histRun u (n + 1)) (u n sensor) (u n low) (u n cutoff) (u n result) (u n rbit)
        (u n period)).map fun o => serveMove o (u n) := by
  rw [serve_ghost]
  rfl

/-- A phenomenon that an answer does not change, and that the player
controls, does not change from the instant `k`. -/
public theorem serve_keeps (run : (serveProgram X a ha sees).RunFrom k u own) {p : Phen}
    (keeps : ∀ (o : Out) (s : State Sig), serveMove o s p = s p) (hp : p ∈ X.controls) :
    ∀ n, k ≤ n → u (n + 1) p = u n p := by
  intro n hn
  by_cases ho : own n
  · obtain ⟨s, hs, hstep⟩ := run.step n hn ho
    rw [serve_move] at hs
    cases he : serveOut (histRun u (n + 1)) (u n sensor) (u n low) (u n cutoff) (u n result)
        (u n rbit) (u n period) with
    | none => rw [he] at hs; exact absurd hs nofun
    | some o =>
      rw [he] at hs
      obtain rfl := Option.some.inj hs
      rw [hstep]
      exact merge_same (keeps o (u n))
  · exact run.other n hn ho p hp

/-- A fair run of the program is a fair run of the drivers, the clock and the
engines. -/
public theorem served_of_run (hc : cutoff ∈ X.controls) (hres : result ∈ X.controls)
    (hrb : rbit ∈ X.controls) (hpd : period ∈ X.controls)
    (run : (serveProgram X a ha sees).RunFrom k u own) : Served k u own where
  step m hm ho := by
    obtain ⟨s, hs, hstep⟩ := run.step m hm ho
    rw [serve_move] at hs
    cases he : serveOut (histRun u (m + 1)) (u m sensor) (u m low) (u m cutoff) (u m result)
        (u m rbit) (u m period) with
    | none => rw [he] at hs; exact absurd hs nofun
    | some o =>
      rw [he] at hs
      obtain rfl := Option.some.inj hs
      refine ⟨o, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hstep, X.merge_of_mem hc]; rfl
      · rw [hstep, X.merge_of_mem hres]; rfl
      · rw [hstep, X.merge_of_mem hrb]; rfl
      · rw [hstep, X.merge_of_mem hpd]; rfl
      · rw [hstep]; exact merge_same rfl
      · rw [hstep]; exact merge_same rfl
      · rw [hstep]; exact merge_same rfl
  other m hm ho :=
    ⟨run.other m hm ho cutoff hc, run.other m hm ho rbit hrb, run.other m hm ho period hpd⟩
  fair n := by
    obtain ⟨m, hm, h⟩ := run.fair n
    refine ⟨m, hm, h.imp id fun hn => ?_⟩
    rw [serve_move] at hn
    cases he : serveOut (histRun u (m + 1)) (u m sensor) (u m low) (u m cutoff) (u m result)
        (u m rbit) (u m period) with
    | none => exact serveOut_none.mp he
    | some o => rw [he] at hn; exact absurd hn nofun

end

end LanderSteps.Architecture
