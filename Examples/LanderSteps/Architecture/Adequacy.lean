module

public import Examples.LanderSteps.Architecture.Common

/-!
# lander with steps: the adequacy claims of the architecture level

A reviewer does not need to read this file.

- `timing_design`: `Schedule.pass_fits` gives that no entry function is open
  at each tick.
- `filter_design`, `latch_design`: the domain knowledge and the two designed
  behaviors give the design.
- `join_adequate`: obligation 1 of the join.
- `timing_adequate`, `functionMachine_adequate`: the adequacy claims of the
  leaves.
- `naive_join_adequate`, `latchMachine_adequate`: the same for the naive
  development.
-/

open DarkCorners Instant

namespace LanderSteps.Architecture

variable {t : Trace Sig}

/-- **No entry function is open at each tick.** `Schedule.pass_fits`
says it, and the specification of the timing part gives the two other
facts. -/
public theorem timing_design (c : ClockW t) (s : TimingP t) : TimingB t where
  legal := s.legal
  waits := c.inPass
  recur := s.recur

/-! ## Where a value of the ghost comes from -/

section Step
variable (design : Design) (g : SoftwareMemory) (cd rt res : Bool) (cl fn : SoftwareAction)

theorem SoftwareMemory.step_seen (h : (SoftwareMemory.step Filtering.design g cd cl rt fn res).sawContact = true) :
    (rt = true ∧ fn = SoftwareAction.call .read_sensor ∧ res = true) ∨
      (g.sawContact = true ∧ ¬(cd = true ∧ cl = SoftwareAction.endPass)) := by
  decide +revert +kernel

theorem SoftwareMemory.step_low (h : (SoftwareMemory.step Filtering.design g cd cl rt fn res).sawLow = true) :
    (rt = true ∧ fn = SoftwareAction.call .below_40m ∧ res = true) ∨
      (g.sawLow = true ∧ ¬(cd = true ∧ cl = SoftwareAction.endPass)) := by
  decide +revert +kernel

theorem SoftwareMemory.step_cut (h : (SoftwareMemory.step design g cd cl rt fn res).cutThisPass = true) :
    (cd = true ∧ cl = SoftwareAction.call .engine_cutoff) ∨
      (g.cutThisPass = true ∧ ¬(cd = true ∧ cl = SoftwareAction.endPass)) := by
  cases cd <;> cases rt <;> rcases cl with _ | (_ | _ | _) <;> rcases fn with _ | (_ | _ | _) <;>
    simp_all [SoftwareMemory.step, SoftwareMemory.afterCall, SoftwareMemory.afterReturn]

theorem SoftwareMemory.step_readSensor (h : (SoftwareMemory.step design g cd cl rt fn res).readSensor = true) :
    (rt = true ∧ fn = SoftwareAction.call .read_sensor) ∨
      (g.readSensor = true ∧ ¬(cd = true ∧ cl = SoftwareAction.endPass)) := by
  cases cd <;> cases rt <;> rcases cl with _ | (_ | _ | _) <;> rcases fn with _ | (_ | _ | _) <;>
    simp_all [SoftwareMemory.step, SoftwareMemory.afterCall, SoftwareMemory.afterReturn]

theorem SoftwareMemory.step_readRadar (h : (SoftwareMemory.step design g cd cl rt fn res).readRadar = true) :
    (rt = true ∧ fn = SoftwareAction.call .below_40m ∧ (SoftwareMemory.step design g cd cl rt fn res).sawLow = res) ∨
      (g.readRadar = true ∧ ¬(cd = true ∧ cl = SoftwareAction.endPass) ∧
        (SoftwareMemory.step design g cd cl rt fn res).sawLow = g.sawLow) := by
  cases cd <;> cases rt <;> rcases cl with _ | (_ | _ | _) <;> rcases fn with _ | (_ | _ | _) <;>
    simp_all [SoftwareMemory.step, SoftwareMemory.afterCall, SoftwareMemory.afterReturn]

theorem SoftwareMemory.step_seen_of_return (h₁ : rt = true) (h₂ : fn = SoftwareAction.call .read_sensor) (h₃ : res = true) :
    (SoftwareMemory.step design g cd cl rt fn res).sawContact = true := by
  cases cd <;> cases rt <;> rcases cl with _ | (_ | _ | _) <;> rcases fn with _ | (_ | _ | _) <;>
    simp_all [SoftwareMemory.step, SoftwareMemory.afterCall, SoftwareMemory.afterReturn]

theorem SoftwareMemory.step_seen_keeps (h₁ : g.sawContact = true) (h₂ : ¬(cd = true ∧ cl = SoftwareAction.endPass)) :
    (SoftwareMemory.step design g cd cl rt fn res).sawContact = true := by
  cases cd <;> cases rt <;> rcases cl with _ | (_ | _ | _) <;> rcases fn with _ | (_ | _ | _) <;>
    simp_all [SoftwareMemory.step, SoftwareMemory.afterCall, SoftwareMemory.afterReturn]

/-- For the latching design, `sawContact` is kept from one pass to the next. -/
theorem SoftwareMemory.step_seen_kept (h : (SoftwareMemory.step Latching.design g cd cl rt fn res).sawContact = true) :
    (rt = true ∧ fn = SoftwareAction.call .read_sensor ∧ res = true) ∨ g.sawContact = true := by
  decide +revert +kernel

/-- For the latching design, `sawLow` is kept from one pass to the next. -/
theorem SoftwareMemory.step_low_kept (h : (SoftwareMemory.step Latching.design g cd cl rt fn res).sawLow = true) :
    (rt = true ∧ fn = SoftwareAction.call .below_40m ∧ res = true) ∨ g.sawLow = true := by
  decide +revert +kernel

end Step

/-- For the filtering design, `sawContact` comes from a return of `read_sensor`
with the value true, in the same pass. -/
theorem seen_source (n : Nat) (h : (callsRun Filtering.design t n).memory.sawContact = true) :
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .read_sensor ∧ t r result = true ∧
      ∀ j, r < j → j < n → ¬Waits t j := by
  rcases since (flag := fun n => (callsRun Filtering.design t n).memory.sawContact = true)
    (ev := fun r => Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .read_sensor ∧ t r result = true)
    (wait := Waits t) (fun n h => by rw [st_succ] at h; exact SoftwareMemory.step_seen _ _ _ _ _ _ h) n h
    with ⟨r, hr, ⟨a, b, c⟩, no⟩ | ⟨z, -⟩
  · exact ⟨r, hr, a, b, c, no⟩
  · exact absurd z (by simp [callsRun])

/-- For the filtering design, `sawLow` comes from a return of `below_40m` with
the value true, in the same pass. -/
theorem low_source (n : Nat) (h : (callsRun Filtering.design t n).memory.sawLow = true) :
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .below_40m ∧ t r result = true ∧
      ∀ j, r < j → j < n → ¬Waits t j := by
  rcases since (flag := fun n => (callsRun Filtering.design t n).memory.sawLow = true)
    (ev := fun r => Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .below_40m ∧ t r result = true)
    (wait := Waits t) (fun n h => by rw [st_succ] at h; exact SoftwareMemory.step_low _ _ _ _ _ _ h) n h
    with ⟨r, hr, ⟨a, b, c⟩, no⟩ | ⟨z, -⟩
  · exact ⟨r, hr, a, b, c, no⟩
  · exact absurd z (by simp [callsRun])

/-- For the latching design, `sawContact` comes from a return of `read_sensor` with
the value true, in this pass or in an earlier one. -/
theorem seen_ever (n : Nat) (h : (callsRun Latching.design t n).memory.sawContact = true) :
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .read_sensor ∧ t r result = true := by
  rcases since (flag := fun n => (callsRun Latching.design t n).memory.sawContact = true)
    (ev := fun r => Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .read_sensor ∧ t r result = true)
    (wait := fun _ => False)
    (fun n h => by rw [st_succ] at h; exact (SoftwareMemory.step_seen_kept _ _ _ _ _ _ h).imp id (⟨·, id⟩)) n h
    with ⟨r, hr, ⟨a, b, c⟩, -⟩ | ⟨z, -⟩
  · exact ⟨r, hr, a, b, c⟩
  · exact absurd z (by simp [callsRun])

/-- For the latching design, `sawLow` comes from a return of `below_40m` with
the value true, in this pass or in an earlier one. -/
theorem low_ever (n : Nat) (h : (callsRun Latching.design t n).memory.sawLow = true) :
    ∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .below_40m ∧ t r result = true := by
  rcases since (flag := fun n => (callsRun Latching.design t n).memory.sawLow = true)
    (ev := fun r => Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .below_40m ∧ t r result = true)
    (wait := fun _ => False)
    (fun n h => by rw [st_succ] at h; exact (SoftwareMemory.step_low_kept _ _ _ _ _ _ h).imp id (⟨·, id⟩)) n h
    with ⟨r, hr, ⟨a, b, c⟩, -⟩ | ⟨z, -⟩
  · exact ⟨r, hr, a, b, c⟩
  · exact absurd z (by simp [callsRun])

/-- `cutThisPass` comes from a call of `engine_cutoff` in the same pass. -/
theorem cut_source (design : Design) (n : Nat) (h : (callsRun design t n).memory.cutThisPass = true) :
    ∃ c, c < n ∧ Called t c ∧ t c call = SoftwareAction.call .engine_cutoff ∧ ∀ j, c < j → j < n → ¬Waits t j := by
  rcases since (flag := fun n => (callsRun design t n).memory.cutThisPass = true)
    (ev := fun c => Called t c ∧ t c call = SoftwareAction.call .engine_cutoff) (wait := Waits t)
    (fun n h => by rw [st_succ] at h; exact SoftwareMemory.step_cut _ _ _ _ _ _ _ h) n h
    with ⟨c, hc, ⟨a, b⟩, no⟩ | ⟨z, -⟩
  · exact ⟨c, hc, a, b, no⟩
  · exact absurd z (by simp [callsRun])

/-- `readSensor` comes from a return of `read_sensor` in the same pass, or
no pass has started. -/
theorem readSensor_source (design : Design) (n : Nat) (h : (callsRun design t n).memory.readSensor = true) :
    (∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .read_sensor ∧
      ∀ j, r < j → j < n → ¬Waits t j) ∨ ∀ j, j < n → ¬Waits t j :=
  (since (flag := fun n => (callsRun design t n).memory.readSensor = true)
    (ev := fun r => Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .read_sensor) (wait := Waits t)
    (fun n h => by rw [st_succ] at h; exact SoftwareMemory.step_readSensor _ _ _ _ _ _ _ h) n h).imp
    (fun ⟨r, hr, ⟨a, b⟩, no⟩ => ⟨r, hr, a, b, no⟩) (·.2)

/-- `readRadar` comes from a return of `below_40m` in the same pass, and
`sawLow` is the value of the last one. Or no pass has started. -/
theorem readRadar_source (design : Design) : ∀ n, (callsRun design t n).memory.readRadar = true →
    (∃ r, r < n ∧ Returned t r ∧ (histRun t (r + 1)).lastAction = SoftwareAction.call .below_40m ∧
      (callsRun design t n).memory.sawLow = t r result ∧ ∀ j, r < j → j < n → ¬Waits t j) ∨
        ∀ j, j < n → ¬Waits t j := by
  intro n
  induction n with
  | zero => grind
  | succ n ih =>
    intro h
    rw [st_succ] at h ⊢
    have := SoftwareMemory.step_readRadar _ _ _ _ _ _ _ h
    grind [Waits, Called, Returned]

/-- After a return of `read_sensor` with the value true, `sawContact` is true to
the end of the pass. -/
theorem seen_of_return (design : Design) {r : Nat} (hr : Returned t r)
    (hf : (histRun t (r + 1)).lastAction = SoftwareAction.call .read_sensor) (hv : t r result = true) :
    ∀ n, r < n → (∀ j, r < j → j < n → ¬Waits t j) → (callsRun design t n).memory.sawContact = true := by
  intro n hn
  induction n, hn using Nat.le_induction <;>
    grind [st_succ, SoftwareMemory.step_seen_of_return, SoftwareMemory.step_seen_keeps, Waits, Called, Returned]

/-! ## The two parts give the design -/

theorem not_both (d : DriversW t) (b : TimingB t) {n : Nat} (hc : Called t n)
    (hr : Returned t n) : False := by
  grind [cases DriversW, cases TimingB, TimingHistory.busy_iff, Called, Returned]

/-- After each instant, the software returns from an entry function. -/
theorem waits_after (c : ClockW t) (b : TimingB t) (n : Nat) : ∃ e, n ≤ e ∧ Waits t e := by
  obtain ⟨k₁, h₁⟩ := c.runs n
  obtain ⟨k₂, h₂⟩ := b.recur (n + k₁)
  obtain ⟨e, he, -, h₃, h₄, -⟩ := rise_after (fun j => (histRun t j).waiting) (n + k₁) k₂ h₁ h₂
  exact ⟨e, by omega, by
    grind [TimingHistory.waiting_iff, Waits, pending_of_called, fn_of_not_called, Called, pending_succ]⟩

/-- The period does not change between a return of the drivers and the next
return of an entry function. -/
theorem period_const (d : DriversW t) (b : TimingB t) {r e : Nat} (hr : Returned t r)
    (no : ∀ j, r < j → j < e → ¬Waits t j) :
    ∀ j, r ≤ j → j ≤ e → t j period = t r period := by
  intro j h₁
  induction j, h₁ using Nat.le_induction with
  | base => grind
  | succ j hj ih =>
    intro h₂
    by_contra tick
    rw [← ih (by omega)] at tick
    have hw := (TimingHistory.waiting_iff _).mp (b.waits (j + 1) ((ticked_iff t j).mpr tick))
    obtain ⟨c, hc, hcalled, hfn, hno⟩ := called_of_pending (j + 1) hw.1
    have := @fn_stable t (c + 1) r
    have := d.legal r hr
    grind [Waits, TimingHistory.busy_iff, pending_of_called, not_both]

/-- With the lander on the surface, the engines are shut down at that instant
or later, for each of the two designs. A full pass after this instant reads
the two values, so it has a call of `engine_cutoff`, and the call returns. -/
theorem cuts_after_landing (design : Design) (w : Surface (system t)) (d : DriversW t) (c : ClockW t)
    (r : ReplyW t) (f : FunctionB design t) (b : TimingB t) {n : Nat}
    (land : t n landed = true) : ∃ k, t (n + k) cutoff = true := by
  have landed_stays : ∀ a n, a ≤ n → t a landed = true → t n landed = true := fun a n h ha =>
    stays (f := fun n => t n landed) w.stays h ha
  have fn_at : ∀ {x : Nat} {g : SoftwareAction}, Returned t x → (histRun t (x + 1)).lastAction = g →
      (histRun t x).lastAction = g := fun ret h => by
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
  have seen : (callsRun design t e₂).memory.sawContact = true := by
    rcases readSensor_source design e₂ rs with ⟨x, hx, ret, fn, no⟩ | no
    · refine seen_of_return design ret fn ?_ e₂ hx no
      rw [d.sensor x ⟨ret, fn_at ret fn⟩]
      exact sensor_on x (by have := after no; omega)
    · exact absurd w₁ (no e₁ (by omega))
  have low : (callsRun design t e₂).memory.sawLow = true := by
    rcases readRadar_source design e₂ rr with ⟨x, hx, ret, fn, val, no⟩ | no
    · rw [val, d.low x ⟨ret, fn_at ret fn⟩]
      exact low_on x (by have := after no; omega)
    · exact absurd w₁ (no e₁ (by omega))
  obtain ⟨c₀, hc₀, called, hfn, no⟩ := cut_source design e₂ (cut ⟨seen, low⟩)
  have hc₁ := after no
  obtain ⟨hp, hf⟩ := pending_of_called called
  have busy₀ : (histRun t (c₀ + 1)).busy = true :=
    (TimingHistory.busy_iff _).mpr ⟨hp, by rw [hf, hfn]; decide⟩
  obtain ⟨k, hk⟩ := r (c₀ + 1)
  obtain ⟨x, hx₁, -, -, hx₃, hall⟩ :=
    rise_after (fun j => !(histRun t j).busy) (c₀ + 1) k (by simp [busy₀]) (by simp [hk])
  have busy_on : ∀ j, c₀ + 1 ≤ j → j ≤ x → (histRun t j).busy = true := fun j a b' => by
    simpa using hall j a b'
  have no_call : ∀ j, c₀ + 1 ≤ j → j ≤ x → ¬Called t j := fun j a b' hc => by
    grind [cases TimingB, TimingHistory.busy_iff, Called]
  have fnx : (histRun t x).lastAction = SoftwareAction.call .engine_cutoff := by
    rw [fn_stable hx₁ fun j a b' => no_call j a (by omega), hf, hfn]
  obtain ⟨px, fx⟩ := (TimingHistory.busy_iff _).mp (busy_on x hx₁ (le_refl x))
  have ncx := no_call x hx₁ (le_refl x)
  have ret : Returned t x := by
    have np : (histRun t (x + 1)).pending = false := by
      by_contra hpp
      rw [Bool.not_eq_false] at hpp
      have : (histRun t (x + 1)).busy = true :=
        (TimingHistory.busy_iff _).mpr ⟨hpp, by rw [fn_of_not_called ncx]; exact fx⟩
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
    (r : ReplyW t) (f : FunctionB Filtering.design t) (b : TimingB t) :
    FilterDesign (system t) := by
  have landed_stays : ∀ a n, a ≤ n → t a landed = true → t n landed = true := fun a n h ha =>
    stays (f := fun n => t n landed) w.reviewed.surface.stays h ha
  have low_stays : ∀ a n, a ≤ n → t a low = true → t n low = true := fun a n h ha =>
    stays (f := fun n => t n low) w.reviewed.surface.lowStays h ha
  have fn_at : ∀ {x : Nat} {g : SoftwareAction}, Returned t x → (histRun t (x + 1)).lastAction = g →
      (histRun t x).lastAction = g := fun ret h => by
    rw [← fn_of_not_called fun h => not_both d b h ret]
    exact h
  refine ⟨fun n hc => ?_, fun n hn => ?_⟩
  · -- The first step where the engines are shut down is in a call of
    -- `engine_cutoff`. The call needs `sawContact` and `sawLow`: two returns in its pass.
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
    exact cuts_after_landing Filtering.design w.reviewed.surface d c r f b land

/-- **Obligation 1 of the join, for the latching design.** With the naive
domain knowledge, the designed behavior of the function part of the latching
design and the designed behavior of the timing part give the latching
design. -/
public theorem latch_design (w : NaiveW (system t)) (d : DriversW t) (e : EngineW t) (c : ClockW t)
    (r : ReplyW t) (f : FunctionB Latching.design t) (b : TimingB t) :
    LatchDesign (system t) := by
  have fn_at : ∀ {x : Nat} {g : SoftwareAction}, Returned t x → (histRun t (x + 1)).lastAction = g →
      (histRun t x).lastAction = g := fun ret h => by
    rw [← fn_of_not_called fun h => not_both d b h ret]
    exact h
  -- The first step where the engines are shut down is in a call of
  -- `engine_cutoff`. The call needs `sawContact` and `sawLow`: two returns before it.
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
  · exact cuts_after_landing Latching.design w.surface d c r f b (w.onlyContact n hn.1)

/-! ## The obligations -/

/-- **Obligation 1 of the join.** The proof uses `World.slow_descent`, the
statements about the drivers, the clock and the engines, and the two designed
behaviors. `Schedule.pass_fits` gives that no entry
function is open at each tick (`timing_design`). -/
public theorem join_adequate :
    (Problem.designed "software" parts).Adequate (B := Trace Sig) software :=
  adequate_of_holds fun m h => by
    obtain ⟨hW, hB⟩ := (holds_union _ _ _ _).mp h
    have hB' := (holds_biUnion m ctx.stmts fun j => (parts j).R).mp hB
    obtain ⟨w, d, e, c, r⟩ := (software_iff m).mp hW
    have f := (filter_iff m).mp (hB' 0)
    have tm : TimingP m.behavior := (timingP_iff m).mp (hB' 1)
    exact (design_iff m).mpr (filter_design w d e c r f (timing_design c tm))

/-- The timing part at this level: its specification is its designed
behavior. -/
public theorem timing_adequate : timing.solution.Adequate (B := Trace Sig) timing :=
  adequate_of_holds fun _ h => ((holds_union _ _ _ _).mp h).2

/-! ### The machine problem

The rule `narrow` goes from the function part to the machine problem, with
no domain removed. The specification of the machine problem is the machine
statement. Its adequacy claim is that the machine implements the
specification (`machineB_iff`). -/

/-- **The machine implements the specification**, at this level: the
machine statement gives the statements of the function part. -/
public theorem functionMachine_adequate : functionMachine.solution.Adequate (B := Trace Sig) functionMachine :=
  adequate_of_holds fun m h =>
    (filter_iff m).mpr ((machineB_iff Filtering.design _).mp ((filterMachine_iff m).mp ((holds_union _ _ _ _).mp h).2))

/-! ### The naive development -/

/-- **Obligation 1 of the join, for the latching design.** With the naive
domain knowledge, the two designed behaviors give the latching design. -/
public theorem naive_join_adequate :
    (Problem.designed "software" Naive.parts).Adequate (B := Trace Sig) Naive.software :=
  adequate_of_holds fun m h => by
    obtain ⟨hW, hB⟩ := (holds_union _ _ _ _).mp h
    have hB' := (holds_biUnion m ctx.stmts fun j => (Naive.parts j).R).mp hB
    obtain ⟨w, d, e, c, r⟩ := (naive_software_iff m).mp hW
    have f := (latch_iff m).mp (hB' 0)
    have tm : TimingP m.behavior := (timingP_iff m).mp (hB' 1)
    exact (latchDesign_iff m).mpr (latch_design w d e c r f (timing_design c tm))

/-! ### The machine problem of the latching design

The rule `narrow` goes from the function part to the machine problem, with
no domain removed. The specification of the machine problem is the machine
statement. Its adequacy claim is that the machine implements the
specification (`machineB_iff`). -/

/-- **The machine implements the specification**, at this level: the
machine statement gives the statements of the function part. -/
public theorem latchMachine_adequate : Naive.functionMachine.solution.Adequate (B := Trace Sig) Naive.functionMachine :=
  adequate_of_holds fun m h =>
    (latch_iff m).mpr ((machineB_iff Latching.design _).mp ((latchMachine_iff m).mp ((holds_union _ _ _ _).mp h).2))

end LanderSteps.Architecture
