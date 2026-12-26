import Examples.Lander.Proofs
import Examples.LanderCalls.Model

/-!
# lander with calls: the proofs of the system level

The designs are adequate, and the descent control cannot make the domain
knowledge false. A reviewer does not need to read this file.

The statements have a meaning in ordinary Lean. `W` and `R` have the
structures of the first example (`Lander.NaiveWorld`, `Lander.ReviewedWorld`,
`Lander.Requirements`). The designs have new ones (`LatchDesign`,
`FilterDesign`).
-/

open DarkCorners

namespace LanderCalls

open Lander (Sig landed deploying low sensor cutoff Surface NaiveWorld ReviewedWorld Requirements
  noInformal)

abbrev M := Structure Sig (Trace Sig)

local macro "unfold_system" : tactic => `(tactic|
  unfold_ltl [Naive.endToEnd, Reviewed.endToEnd, Naive.design, Reviewed.design,
    holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, Landing.stmt, Mission.stmt, Design.stmt,
    staysLanded, lowStays, cutsLater,
    Lander.contactReads, Lander.landedIsLow, Lander.readsOnlyOnContact, Lander.spuriousAtDeploy,
    Lander.deploysHigh, Lander.noEarlyCutoff, Lander.cutoffAfterLanding, Lander.cutsOnlyLow,
    Lander.waitsForReading, Lander.cutsOnlyOnReading] at *)

/-! ## The statements in ordinary Lean -/

/-- The latching design: the engines are shut down only below 40 m and not
before a report of the sensor, and a report below 40 m gives a shutdown at
that moment or later. -/
structure LatchDesign (t : Trace Sig) : Prop where
  onlyLow : ∀ n, t n cutoff = true → t n low = true
  waits : ∀ n, (∀ k ≤ n, ¬t k sensor = true) → t n cutoff = false
  later : ∀ n, t n sensor = true ∧ t n low = true → ∃ k, t (n + k) cutoff = true

/-- The filtering design: the engines are shut down only below 40 m and with
a report of the sensor, and a report below 40 m gives a shutdown at that
moment or later. -/
structure FilterDesign (t : Trace Sig) : Prop where
  only : ∀ n, t n cutoff = true → t n low = true ∧ t n sensor = true
  later : ∀ n, t n sensor = true ∧ t n low = true → ∃ k, t (n + k) cutoff = true

/-- The statements about the lander that the two `W` share. -/
theorem surface_iff (t : Trace Sig) :
    Surface t ↔ (∀ n, t n landed = true → t n sensor = true) ∧
      (∀ n, t n landed = true → t n low = true) ∧
      (∀ n, t n landed = true → ∀ k, t (n + k) landed = true) ∧
      (∀ n, t n low = true → ∀ k, t (n + k) low = true) :=
  ⟨fun ⟨c, l, s, ls⟩ => ⟨c, l, (stays_iff (t · landed)).mp s, (stays_iff (t · low)).mp ls⟩,
    fun ⟨c, l, s, ls⟩ => ⟨c, l, (stays_iff (t · landed)).mpr s, (stays_iff (t · low)).mpr ls⟩⟩

section
variable (m : M)

theorem naiveW_iff : Holds m ctx.stmts Naive.endToEnd.W ↔ NaiveWorld m.behavior := by
  unfold_system
  exact ⟨fun ⟨c, l, s, ls, o⟩ => ⟨(surface_iff _).mpr ⟨c, l, s, ls⟩, o⟩,
    fun ⟨w, o⟩ => by obtain ⟨c, l, s, ls⟩ := (surface_iff _).mp w; exact ⟨c, l, s, ls, o⟩⟩

theorem reviewedW_iff : Holds m ctx.stmts Reviewed.endToEnd.W ↔ ReviewedWorld m.behavior := by
  unfold_system
  exact ⟨fun ⟨c, l, s, ls, sp, h⟩ => ⟨(surface_iff _).mpr ⟨c, l, s, ls⟩, sp, h⟩,
    fun ⟨w, sp, h⟩ => by obtain ⟨c, l, s, ls⟩ := (surface_iff _).mp w; exact ⟨c, l, s, ls, sp, h⟩⟩

theorem latchDesign_iff : Holds m ctx.stmts Naive.design.S ↔ LatchDesign m.behavior := by
  unfold_system
  exact ⟨fun ⟨a, o, w⟩ => ⟨a, o, w⟩, fun ⟨a, o, w⟩ => ⟨a, o, w⟩⟩

theorem filterDesign_iff : Holds m ctx.stmts Reviewed.design.S ↔ FilterDesign m.behavior := by
  unfold_system
  exact ⟨fun ⟨a, o⟩ => ⟨a, o⟩, fun ⟨a, o⟩ => ⟨a, o⟩⟩

theorem mission_iff :
    Holds m ctx.stmts {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing} ↔
      Requirements m.behavior := by
  unfold_system
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx} {S : Solution ctx.K}
    (h : ∀ m : M, Holds m ctx.stmts (P.W ∪ S.S) → Holds m ctx.stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

/-! ## What the designs give -/

/-- With the naive `W`, the latching design gives the requirements. -/
theorem latchDesign_naive {t : Trace Sig} (w : NaiveWorld t) (d : LatchDesign t) :
    Requirements t where
  noEarly n hc := by
    by_contra hl
    have : ∀ k ≤ n, ¬t k sensor = true := fun k hk hs =>
      hl (w.surface.landed_of_le (w.onlyContact k hs) hk)
    rw [d.waits n this] at hc
    exact Bool.false_ne_true hc
  after n hl := d.later n ⟨w.surface.contact n hl, w.surface.low n hl⟩

/-- With the reviewed `W`, the filtering design gives the requirements. -/
theorem filterDesign_reviewed {t : Trace Sig} (w : ReviewedWorld t) (d : FilterDesign t) :
    Requirements t where
  noEarly n hc := by
    obtain ⟨hlow, hs⟩ := d.only n hc
    by_contra hl
    have := w.high n (w.spurious n ⟨hs, by simpa using hl⟩)
    rw [hlow] at this
    exact Bool.noConfusion this
  after n hl := d.later n ⟨w.surface.contact n hl, w.surface.low n hl⟩

theorem naive_design_adequate : Naive.design.Adequate (B := Trace Sig) Naive.endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr (latchDesign_naive ((naiveW_iff m).mp h.1) ((latchDesign_iff m).mp h.2))

theorem reviewed_design_adequate : Reviewed.design.Adequate (B := Trace Sig) Reviewed.endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr
      (filterDesign_reviewed ((reviewedW_iff m).mp h.1) ((filterDesign_iff m).mp h.2))

/-! ## The environment can follow the machine -/

/-- If `W` reads only phenomena that the environment controls, the machine
cannot make `W` false. The hidden phenomena are those of `b`, and the
others are those of the machine's behavior. -/
theorem envFeasible_of_scope (P : Problem ctx) {S : Solution ctx.K}
    (i : Interpretation Sig (Trace Sig))
    (b : Trace Sig)
    (hscope : ∀ k ∈ P.W, ∀ p ∈ (Scope.scope (ctx.stmts k) : PhenSet Sig),
      P.phenomenonClass p ∈ envControls)
    (hW : Holds (⟨i, b⟩ : M) ctx.stmts P.W) : S.EnvFeasibleAt P i b := by
  intro b' hag _
  let b'' : Trace Sig := fun n p => if P.phenomenonClass p = .eh then b n p else b' n p
  refine ⟨b'', ?_, ?_⟩
  · intro n p hp
    have : P.phenomenonClass p ≠ .eh := (Finset.mem_filter.mp hp).2
    simp [b'', this]
  · intro k hk
    refine (Formula.depends i (ctx.stmts k).statement b b'' ?_).mp (hW k hk)
    intro n p hp
    have hc := hscope k hk p hp
    by_cases he : P.phenomenonClass p = .eh
    · simp [b'', he]
    · have hev : P.phenomenonClass p = .ev := by
        simp only [envControls, Finset.mem_insert, Finset.mem_singleton] at hc
        tauto
      simp only [b'', he, ite_false]
      exact hag n p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩)

/-- The descent control cannot make the domain knowledge false: the lander
does not read the engines. -/
theorem naive_design_envFeasible (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : M) ctx.stmts Naive.endToEnd.W) :
    Naive.design.EnvFeasibleAt Naive.endToEnd i b :=
  envFeasible_of_scope _ i b (by decide) hW

theorem reviewed_design_envFeasible (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : M) ctx.stmts Reviewed.endToEnd.W) :
    Reviewed.design.EnvFeasibleAt Reviewed.endToEnd i b :=
  envFeasible_of_scope _ i b (by decide) hW

end LanderCalls
