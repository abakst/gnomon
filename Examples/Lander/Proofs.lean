module

public import Examples.Lander.Model

/-!
# lander: the proofs of the system level

The proofs about the problem of the system level: the design is adequate (or
not), and the machine cannot make the domain knowledge false. A reviewer does
not need to read this file.

The statements have a meaning in ordinary Lean (`Surface`, `NaiveWorld`,
`ReviewedWorld`, `Latching`, `Filtering`, `Requirements`). A theorem
`…_iff` proves that each set of statements means its structure.
-/

open DarkCorners

namespace Lander

public abbrev M := Structure Sig (Trace Sig)

local macro "unfold_lander" : tactic => `(tactic|
  unfold_ltl [Naive.endToEnd, Reviewed.endToEnd,
    holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    Table.sum, Landing.stmt, Mission.stmt, Latch.stmt, Filter.stmt, Observation.stmt,
    contactReads, landedIsLow, staysLanded, lowStays, readsOnlyOnContact, spuriousAtDeploy, deploysHigh,
    noEarlyCutoff, cutoffAfterLanding] at *)

/-! ## The statements in ordinary Lean -/

/-- The statements about the lander that the two `W` share. -/
public structure Surface (t : Trace Sig) : Prop where
  contact : ∀ n, t n landed = true → t n sensor = true
  low : ∀ n, t n landed = true → t n Lander.low = true
  stays : ∀ n, t n landed = true → t (n + 1) landed = true
  lowStays : ∀ n, t n Lander.low = true → t (n + 1) Lander.low = true

public structure NaiveWorld (t : Trace Sig) : Prop where
  surface : Surface t
  onlyContact : ∀ n, t n sensor = true → t n landed = true

public structure ReviewedWorld (t : Trace Sig) : Prop where
  surface : Surface t
  spurious : ∀ n, t n sensor = true ∧ t n landed = false → t n deploying = true
  high : ∀ n, t n deploying = true → t n low = false

/-- The latching design, for the values of the sensor, of the radar, and of
an output, at each instant. -/
public structure Latching (sensor low out : Nat → Bool) : Prop where
  after : ∀ n, sensor n = true → ∀ k, low (n + k) = true → out (n + k) = true
  onlyLow : ∀ n, out n = true → low n = true
  waits : ∀ n, (∀ k ≤ n, ¬sensor k = true) → out n = false

/-- The filtering design, for the values of the sensor, of the radar, and of
an output, at each instant. -/
public structure Filtering (sensor low out : Nat → Bool) : Prop where
  on : ∀ n, low n = true ∧ sensor n = true → out n = true
  only : ∀ n, out n = true → low n = true ∧ sensor n = true

/-- In `t`, the engines are shut down as the latching design says. -/
public abbrev LatchingIn (t : Trace Sig) : Prop :=
  Latching (t · sensor) (t · low) (t · cutoff)

/-- In `t`, the engines are shut down as the filtering design says. -/
public abbrev FilteringIn (t : Trace Sig) : Prop :=
  Filtering (t · sensor) (t · low) (t · cutoff)

public structure Requirements (t : Trace Sig) : Prop where
  noEarly : ∀ n, t n cutoff = true → t n landed = true
  after : ∀ n, t n landed = true → ∃ k, t (n + k) cutoff = true

section
variable (m : M)

public theorem naiveW_iff : Holds m ctx.stmts Naive.endToEnd.W ↔ NaiveWorld m.behavior := by
  unfold_lander
  exact ⟨fun ⟨c, l, s, ls, o⟩ => ⟨⟨c, l, s, ls⟩, o⟩, fun ⟨⟨c, l, s, ls⟩, o⟩ => ⟨c, l, s, ls, o⟩⟩

public theorem reviewedW_iff : Holds m ctx.stmts Reviewed.endToEnd.W ↔ ReviewedWorld m.behavior := by
  unfold_lander
  exact ⟨fun ⟨c, l, s, ls, sp, h⟩ => ⟨⟨c, l, s, ls⟩, sp, h⟩, fun ⟨⟨c, l, s, ls⟩, sp, h⟩ => ⟨c, l, s, ls, sp, h⟩⟩

public theorem latch_iff :
    Holds m ctx.stmts {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading} ↔
      LatchingIn m.behavior := by
  unfold_lander
  exact ⟨fun ⟨a, o, w⟩ => ⟨a, o, w⟩, fun ⟨a, o, w⟩ => ⟨a, o, w⟩⟩

public theorem filter_iff :
    Holds m ctx.stmts {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading} ↔
      FilteringIn m.behavior := by
  unfold_lander
  exact ⟨fun ⟨a, o⟩ => ⟨a, o⟩, fun ⟨a, o⟩ => ⟨a, o⟩⟩

public theorem mission_iff :
    Holds m ctx.stmts {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing} ↔
      Requirements m.behavior := by
  unfold_lander
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
public theorem adequate_of_holds {P : Problem ctx} {S : Solution ctx.K}
    (h : ∀ m : M, Holds m ctx.stmts (P.W ∪ S.S) → Holds m ctx.stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

/-! ## What the designs give -/

/-- A lander on the surface stays there. -/
theorem Surface.landed_of_le {t : Trace Sig} (w : Surface t) {k n : Nat}
    (hk : t k landed = true) (h : k ≤ n) : t n landed = true := by
  induction h with
  | refl => exact hk
  | step _ ih => exact w.stays _ ih

/-- In the latching design, a shutdown has a report of the sensor at that
instant or before. -/
public theorem Latching.seen {sensor low out : Nat → Bool} (s : Latching sensor low out) {n : Nat}
    (h : out n = true) : ∃ k ≤ n, sensor k = true := by
  by_contra hne
  push Not at hne
  have := s.waits n hne
  simp_all

/-- **The design that flew is correct, if the sensor reports contact only at
contact.** -/
theorem latching_naive {t : Trace Sig} (w : NaiveWorld t) (s : LatchingIn t) :
    Requirements t where
  noEarly n h := by
    obtain ⟨k, hk, hs⟩ := s.seen h
    exact w.surface.landed_of_le (w.onlyContact k hs) hk
  after n h := ⟨0, s.after n (w.surface.contact n h) 0 (w.surface.low n h)⟩

/-- The filtering design is correct with the reviewed `W`. A report below
40 m is a report at contact. -/
theorem filtering_reviewed {t : Trace Sig} (w : ReviewedWorld t) (s : FilteringIn t) :
    Requirements t where
  noEarly n h := by
    obtain ⟨hl, hs⟩ := s.only n h
    rcases Bool.eq_false_or_eq_true (t n landed) with hland | hland
    · exact hland
    · have := w.high n (w.spurious n ⟨hs, hland⟩)
      simp_all
  after n h := ⟨0, s.on n ⟨w.surface.low n h, w.surface.contact n h⟩⟩

/-- The filtering design is also correct with the naive `W`. -/
public theorem filtering_naive {t : Trace Sig} (w : NaiveWorld t) (s : FilteringIn t) :
    Requirements t where
  noEarly n h := w.onlyContact n (s.only n h).2
  after n h := ⟨0, s.on n ⟨w.surface.low n h, w.surface.contact n h⟩⟩

/-! ## Behaviors -/

/-- The interpretation of the informal statements in which each one is
true. -/
@[expose] public def noInformal {S : Signature} : Interpretation S (Trace S) :=
  fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-- A descent with no false report. The radar has sensed 40 m from
instant 1. The lander is on the surface from instant 3, and the engines stop
then. -/
@[expose] public def calm : Trace Sig := fun n p =>
  match p with
  | landed => decide (3 ≤ n)
  | deploying => false
  | low => decide (1 ≤ n)
  | sensor => decide (3 ≤ n)
  | cutoff => decide (3 ≤ n)

/-- A descent with the false report of the legs at instant 0, above 40 m.
The filtering design ignores it. -/
@[expose] public def descent : Trace Sig := fun n p =>
  match p with
  | landed => decide (3 ≤ n)
  | deploying => decide (n = 0)
  | low => decide (1 ≤ n)
  | sensor => decide (n = 0 ∨ 3 ≤ n)
  | cutoff => decide (3 ≤ n)

/-- **The loss.** The same descent, with the latching design. The false
report at instant 0 is kept. At instant 1 the radar has sensed 40 m, and
the engines stop. The lander is not on the surface. -/
@[expose] public def loss : Trace Sig := fun n p =>
  match p with
  | landed => decide (3 ≤ n)
  | deploying => decide (n = 0)
  | low => decide (1 ≤ n)
  | sensor => decide (n = 0 ∨ 3 ≤ n)
  | cutoff => decide (1 ≤ n)

/-- The lander is on the surface, and the engines never stop. -/
@[expose] public def hover : Trace Sig := fun _ p =>
  match p with
  | landed => true
  | deploying => false
  | low => true
  | sensor => true
  | cutoff => false

theorem surface_calm : Surface calm :=
  ⟨by intro n; simp [calm], by intro n; simp [calm]; omega, by intro n; simp [calm]; omega,
    by intro n; simp [calm]⟩

public theorem naive_calm : NaiveWorld calm :=
  ⟨surface_calm, by intro n; simp [calm]⟩

theorem surface_descent : Surface descent :=
  ⟨by intro n; simp [descent]; omega, by intro n; simp [descent]; omega,
    by intro n; simp [descent]; omega, by intro n; simp [descent]⟩

public theorem reviewed_descent : ReviewedWorld descent :=
  ⟨surface_descent, by intro n; simp [descent]; omega, by intro n; simp [descent]⟩

public theorem reviewed_loss : ReviewedWorld loss :=
  ⟨⟨by intro n; simp [loss]; omega, by intro n; simp [loss]; omega, by intro n; simp [loss]; omega,
      by intro n; simp [loss]⟩,
    by intro n; simp [loss]; omega, by intro n; simp [loss]⟩

public theorem latching_loss : LatchingIn loss :=
  ⟨by intro n _ k; simp [loss], by intro n; simp [loss],
    by intro n h; exact absurd (by simp [loss]) (h 0 (Nat.zero_le n))⟩

/-- In `loss`, the engines stop at instant 1, and the lander is not on the
surface. -/
public theorem loss_early : ¬ Requirements loss := fun r => by
  have := r.noEarly 1 (by simp [loss])
  simp [loss] at this

public theorem naive_hover : NaiveWorld hover :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

public theorem reviewed_hover : ReviewedWorld hover :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, by intro n; simp [hover], fun _ h => by
    simp [hover] at h⟩

public theorem hover_not_requirements : ¬ Requirements hover := fun r => by
  obtain ⟨k, hk⟩ := r.after 0 rfl
  simp [hover] at hk

/-- `W` alone does not give `R`: in `hover` the lander is on the surface and
the engines run. -/
public theorem Naive.endToEnd_nonVacuous : Naive.endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩, (naiveW_iff _).mpr naive_hover,
    fun h => hover_not_requirements ((mission_iff _).mp h)⟩

/-- The same, after the review. -/
public theorem Reviewed.endToEnd_nonVacuous : Reviewed.endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩, (reviewedW_iff _).mpr reviewed_hover,
    fun h => hover_not_requirements ((mission_iff _).mp h)⟩

public theorem hover_not_latching : ¬ LatchingIn hover := fun s => by
  have := s.after 0 rfl 0 rfl
  simp [hover] at this

public theorem hover_not_filtering : ¬ FilteringIn hover := fun s => by
  have := s.on 0 ⟨rfl, rfl⟩
  simp [hover] at this

/-- The calm satisfies the latching design. -/
public theorem latching_calm : LatchingIn calm :=
  ⟨by intro n; simp [calm]; omega, by intro n; simp [calm]; omega,
    by intro n h; have := h n le_rfl; simp [calm] at this ⊢; omega⟩

/-- The descent satisfies the filtering design. -/
public theorem filtering_descent : FilteringIn descent :=
  ⟨by intro n; simp [descent]; omega, by intro n; simp [descent]; omega⟩

/-! ## The four candidates -/

public theorem naive_design_adequate : Naive.design.Adequate (B := Trace Sig) Naive.endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr (latching_naive ((naiveW_iff m).mp h.1) ((latch_iff m).mp h.2))

public theorem reviewed_design_adequate : Reviewed.design.Adequate (B := Trace Sig) Reviewed.endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr
      (filtering_reviewed ((reviewedW_iff m).mp h.1) ((filter_iff m).mp h.2))

/-! ## The environment can follow the machine -/

/-- A truth value of a statement depends only on the phenomena in its
scope. -/
theorem formula_agree (i : Interpretation Sig (Trace Sig))
    (φ : Formula (Statement Sig (Ltl Sig))) (b b' : Trace Sig)
    (h : Trace.agree (Scope.scope φ) b b') :
    satisfies_formula (⟨i, b⟩ : M) φ ↔ satisfies_formula (⟨i, b'⟩ : M) φ :=
  Formula.depends i φ b b' h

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
    refine (formula_agree i (ctx.stmts k).statement b b'' ?_).mp (hW k hk)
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
does not read the engines. That the descent control can satisfy the design
has no proof here: the development gets it from the level below. -/
public theorem naive_design_envFeasible (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : M) ctx.stmts Naive.endToEnd.W) :
    Naive.design.EnvFeasibleAt Naive.endToEnd i b :=
  envFeasible_of_scope _ i b (by decide) hW

public theorem reviewed_design_envFeasible (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hW : Holds (⟨i, b⟩ : M) ctx.stmts Reviewed.endToEnd.W) :
    Reviewed.design.EnvFeasibleAt Reviewed.endToEnd i b :=
  envFeasible_of_scope _ i b (by decide) hW

/-! ## The test of the legs -/

/-- The meaning of the test of the legs. -/
public theorem test_iff (m : M) : Holds m ctx.stmts {↑Observation.deploy_test} ↔
    ∃ n, m.behavior n deploying = true ∧ m.behavior n sensor = true ∧
      m.behavior n landed = false := by
  unfold_lander

end Lander
