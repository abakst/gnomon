import Examples.Lander.Model

/-!
# lander: the proofs

The proofs of the claims of each problem: adequate (or not), not vacuous, and
realizable. The proofs that each problem is consistent are not obligations of
a development: they are facts about the model. A reviewer does not need to
read this file.

The statements have a meaning in ordinary Lean (`Surface`, `NaiveWorld`,
`ReviewedWorld`, `Latching`, `Filtering`, `Valve`, `Requirements`). A theorem
`…_iff` proves that each set of statements means its structure.
-/

open DarkCorners

namespace Lander

abbrev M := Structure Sig (Trace Sig)

local macro "unfold_lander" : tactic => `(tactic|
  unfold_ltl [Naive.lander, Reviewed.lander,
    holds_union, holds_insert, holds_singleton, and_assoc,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    stmts, Table.sum, Landing.stmt, Mission.stmt, Latch.stmt, Filter.stmt, Engine.stmt,
    Observation.stmt, Tool.stmt, Contract.stmt, stmt,
    latchAfterReading, latchOnlyLow, latchWaitsForReading, filterCommand,
    contactReads, landedIsLow, staysLanded, lowStays, readsOnlyOnContact, spuriousAtDeploy, deploysHigh,
    noEarlyCutoff, cutoffAfterLanding, cutsAfterReading, cutsOnlyLow, waitsForReading,
    cutsOnReading, cutsOnlyOnReading, valve, deployTest] at *)

/-! ## The statements in ordinary Lean -/

/-- The statements about the lander that the two `W` share. -/
structure Surface (t : Trace Sig) : Prop where
  contact : ∀ n, t n landed = true → t n sensor = true
  low : ∀ n, t n landed = true → t n Lander.low = true
  stays : ∀ n, t n landed = true → t (n + 1) landed = true
  lowStays : ∀ n, t n Lander.low = true → t (n + 1) Lander.low = true

structure NaiveWorld (t : Trace Sig) : Prop where
  surface : Surface t
  onlyContact : ∀ n, t n sensor = true → t n landed = true

structure ReviewedWorld (t : Trace Sig) : Prop where
  surface : Surface t
  spurious : ∀ n, t n sensor = true ∧ t n landed = false → t n deploying = true
  high : ∀ n, t n deploying = true → t n low = false

/-- The latching design, for the output `o` (`cutoff` or `cmd`). -/
structure Latching (t : Trace Sig) (o : Phen) : Prop where
  after : ∀ n, t n sensor = true → ∀ k, t (n + k) low = true → t (n + k) o = true
  onlyLow : ∀ n, t n o = true → t n low = true
  waits : ∀ n, (∀ k ≤ n, ¬t k sensor = true) → t n o = false

/-- The filtering design, for the output `o` (`cutoff` or `cmd`). -/
structure Filtering (t : Trace Sig) (o : Phen) : Prop where
  on : ∀ n, t n low = true ∧ t n sensor = true → t n o = true
  only : ∀ n, t n o = true → t n low = true ∧ t n sensor = true

def Valve (t : Trace Sig) : Prop :=
  ∀ n, t n cutoff = true ↔ t n cmd = true

structure Requirements (t : Trace Sig) : Prop where
  noEarly : ∀ n, t n cutoff = true → t n landed = true
  after : ∀ n, t n landed = true → ∃ k, t (n + k) cutoff = true

section
variable (m : M)

theorem naiveW_iff : Holds m stmts Naive.lander ↔ NaiveWorld m.behavior := by
  unfold_lander
  exact ⟨fun ⟨c, l, s, ls, o⟩ => ⟨⟨c, l, s, ls⟩, o⟩, fun ⟨⟨c, l, s, ls⟩, o⟩ => ⟨c, l, s, ls, o⟩⟩

theorem reviewedW_iff : Holds m stmts Reviewed.lander ↔ ReviewedWorld m.behavior := by
  unfold_lander
  exact ⟨fun ⟨c, l, s, ls, sp, h⟩ => ⟨⟨c, l, s, ls⟩, sp, h⟩, fun ⟨⟨c, l, s, ls⟩, sp, h⟩ => ⟨c, l, s, ls, sp, h⟩⟩

theorem latch_iff :
    Holds m stmts {↑Latch.cuts_after_reading, ↑Latch.cuts_only_low, ↑Latch.waits_for_reading} ↔
      Latching m.behavior cutoff := by
  unfold_lander
  exact ⟨fun ⟨a, o, w⟩ => ⟨a, o, w⟩, fun ⟨a, o, w⟩ => ⟨a, o, w⟩⟩

theorem filter_iff :
    Holds m stmts {↑Filter.cuts_on_reading, ↑Filter.cuts_only_on_reading} ↔
      Filtering m.behavior cutoff := by
  unfold_lander
  exact ⟨fun ⟨a, o⟩ => ⟨a, o⟩, fun ⟨a, o⟩ => ⟨a, o⟩⟩

theorem valve_iff : Holds m stmts {↑Engine.valve} ↔ Valve m.behavior := by
  unfold_lander
  exact Iff.rfl

theorem mission_iff :
    Holds m stmts {↑Mission.no_early_cutoff, ↑Mission.cutoff_after_landing} ↔
      Requirements m.behavior := by
  unfold_lander
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx stmts} {S : Solution K}
    (h : ∀ m : M, Holds m stmts (P.W ∪ S.S) → Holds m stmts P.R) :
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
theorem Latching.seen {t : Trace Sig} {o : Phen} (s : Latching t o) {n : Nat}
    (h : t n o = true) : ∃ k ≤ n, t k sensor = true := by
  by_contra hne
  push Not at hne
  have := s.waits n hne
  simp_all

/-- **The design that flew is correct, if the sensor reports contact only at
contact.** -/
theorem latching_naive {t : Trace Sig} (w : NaiveWorld t) (s : Latching t cutoff) :
    Requirements t where
  noEarly n h := by
    obtain ⟨k, hk, hs⟩ := s.seen h
    exact w.surface.landed_of_le (w.onlyContact k hs) hk
  after n h := ⟨0, s.after n (w.surface.contact n h) 0 (w.surface.low n h)⟩

/-- The filtering design is correct with the reviewed `W`. A report below
40 m is a report at contact. -/
theorem filtering_reviewed {t : Trace Sig} (w : ReviewedWorld t) (s : Filtering t cutoff) :
    Requirements t where
  noEarly n h := by
    obtain ⟨hl, hs⟩ := s.only n h
    rcases Bool.eq_false_or_eq_true (t n landed) with hland | hland
    · exact hland
    · have := w.high n (w.spurious n ⟨hs, hland⟩)
      simp_all
  after n h := ⟨0, s.on n ⟨w.surface.low n h, w.surface.contact n h⟩⟩

/-- The filtering design is also correct with the naive `W`. -/
theorem filtering_naive {t : Trace Sig} (w : NaiveWorld t) (s : Filtering t cutoff) :
    Requirements t where
  noEarly n h := w.onlyContact n (s.only n h).2
  after n h := ⟨0, s.on n ⟨w.surface.low n h, w.surface.contact n h⟩⟩

/-- Through the valve, the commands of the latching design are its
shutdowns. -/
theorem Latching.through_valve {t : Trace Sig} (v : Valve t) (s : Latching t cmd) :
    Latching t cutoff where
  after n h k hl := (v (n + k)).mpr (s.after n h k hl)
  onlyLow n h := s.onlyLow n ((v n).mp h)
  waits n h := by
    have := s.waits n h
    rw [Bool.eq_false_iff]
    intro hc
    have := (v n).mp hc
    simp_all

/-- Through the valve, the commands of the filtering design are its
shutdowns. -/
theorem Filtering.through_valve {t : Trace Sig} (v : Valve t) (s : Filtering t cmd) :
    Filtering t cutoff where
  on n h := (v n).mpr (s.on n h)
  only n h := s.only n ((v n).mp h)

/-! ## Behaviors -/

/-- The interpretation of the informal statements in which each one is
true. -/
def noInformal : Interpretation Sig (Trace Sig) :=
  fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-- A descent with no false report. The radar has sensed 40 m from
instant 1. The lander is on the surface from instant 3, and the engines stop
then. -/
def calm : Trace Sig := fun n p =>
  match p with
  | landed => decide (3 ≤ n)
  | deploying => false
  | low => decide (1 ≤ n)
  | sensor => decide (3 ≤ n)
  | cutoff => decide (3 ≤ n)
  | cmd => decide (3 ≤ n)
  | indicated => decide (3 ≤ n)

/-- A descent with the false report of the legs at instant 0, above 40 m.
The filtering design ignores it. -/
def descent : Trace Sig := fun n p =>
  match p with
  | landed => decide (3 ≤ n)
  | deploying => decide (n = 0)
  | low => decide (1 ≤ n)
  | sensor => decide (n = 0 ∨ 3 ≤ n)
  | cutoff => decide (3 ≤ n)
  | cmd => decide (3 ≤ n)
  | indicated => true

/-- **The loss.** The same descent, with the latching design. The false
report at instant 0 is kept. At instant 1 the radar has sensed 40 m, and
the engines stop. The lander is not on the surface. -/
def loss : Trace Sig := fun n p =>
  match p with
  | landed => decide (3 ≤ n)
  | deploying => decide (n = 0)
  | low => decide (1 ≤ n)
  | sensor => decide (n = 0 ∨ 3 ≤ n)
  | cutoff => decide (1 ≤ n)
  | cmd => decide (1 ≤ n)
  | indicated => true

/-- The lander is on the surface, and the engines never stop. -/
def hover : Trace Sig := fun _ p =>
  match p with
  | landed => true
  | deploying => false
  | low => true
  | sensor => true
  | cutoff => false
  | cmd => false
  | indicated => true

theorem surface_calm : Surface calm :=
  ⟨by intro n; simp [calm], by intro n; simp [calm]; omega, by intro n; simp [calm]; omega,
    by intro n; simp [calm]⟩

theorem naive_calm : NaiveWorld calm :=
  ⟨surface_calm, by intro n; simp [calm]⟩

theorem surface_descent : Surface descent :=
  ⟨by intro n; simp [descent]; omega, by intro n; simp [descent]; omega,
    by intro n; simp [descent]; omega, by intro n; simp [descent]⟩

theorem reviewed_descent : ReviewedWorld descent :=
  ⟨surface_descent, by intro n; simp [descent]; omega, by intro n; simp [descent]⟩

theorem reviewed_loss : ReviewedWorld loss :=
  ⟨⟨by intro n; simp [loss]; omega, by intro n; simp [loss]; omega, by intro n; simp [loss]; omega,
      by intro n; simp [loss]⟩,
    by intro n; simp [loss]; omega, by intro n; simp [loss]⟩

theorem latching_loss : Latching loss cutoff :=
  ⟨by intro n _ k; simp [loss], by intro n; simp [loss],
    by intro n h; exact absurd (by simp [loss]) (h 0 (Nat.zero_le n))⟩

/-- In `loss`, the engines stop at instant 1, and the lander is not on the
surface. -/
theorem loss_early : ¬ Requirements loss := fun r => by
  have := r.noEarly 1 (by simp [loss])
  simp [loss] at this

theorem naive_hover : NaiveWorld hover :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem reviewed_hover : ReviewedWorld hover :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, by intro n; simp [hover], fun _ h => by
    simp [hover] at h⟩

theorem hover_not_requirements : ¬ Requirements hover := fun r => by
  obtain ⟨k, hk⟩ := r.after 0 rfl
  simp [hover] at hk

theorem hover_not_latching (o : Phen) (ho : o = cutoff ∨ o = cmd) : ¬ Latching hover o := by
  rcases ho with rfl | rfl <;> exact fun s => by
    have := s.after 0 rfl 0 rfl
    simp [hover] at this

theorem hover_not_filtering (o : Phen) (ho : o = cutoff ∨ o = cmd) : ¬ Filtering hover o := by
  rcases ho with rfl | rfl <;> exact fun s => by
    have := s.on 0 ⟨rfl, rfl⟩
    simp [hover] at this

theorem valve_calm : Valve calm := fun _ => Iff.rfl
theorem valve_descent : Valve descent := fun _ => Iff.rfl
theorem valve_hover : Valve hover := fun _ => Iff.rfl

/-! ## The four candidates -/

theorem naive_system_adequate : Naive.system.solution.Adequate (B := Trace Sig) Naive.system :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr (latching_naive ((naiveW_iff m).mp h.1) ((latch_iff m).mp h.2))

theorem reviewed_system_adequate : Reviewed.system.solution.Adequate (B := Trace Sig) Reviewed.system :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr
      (filtering_reviewed ((reviewedW_iff m).mp h.1) ((filter_iff m).mp h.2))

theorem filter_naive_adequate : Candidate.filterNaive.solution.Adequate (B := Trace Sig) Candidate.filterNaive :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr (filtering_naive ((naiveW_iff m).mp h.1) ((filter_iff m).mp h.2))

/-- **The design that flew is not adequate with the reviewed `W`.** `loss`
satisfies `W` and `S`, and the engines stop above the surface. -/
theorem latch_reviewed_not_adequate : ¬ Candidate.latchReviewed.solution.Adequate (B := Trace Sig) Candidate.latchReviewed := by
  intro h
  have hR : Holds (⟨noInformal, loss⟩ : M) stmts Candidate.latchReviewed.R := fun r hr =>
    h noInformal r hr loss ((holds_union _ _ _ _).mpr
      ⟨(reviewedW_iff _).mpr reviewed_loss, (latch_iff _).mpr latching_loss⟩)
  exact loss_early ((mission_iff _).mp hR)

/-! ## Not vacuous -/

theorem latching_calm (o : Phen) (ho : o = cutoff ∨ o = cmd) : Latching calm o := by
  rcases ho with rfl | rfl <;>
  exact ⟨by intro n; simp [calm]; omega, by intro n; simp [calm]; omega,
    by intro n h; have := h n le_rfl; simp [calm] at this ⊢; omega⟩

theorem filtering_descent (o : Phen) (ho : o = cutoff ∨ o = cmd) : Filtering descent o := by
  rcases ho with rfl | rfl <;>
  exact ⟨by intro n; simp [descent]; omega, by intro n; simp [descent]; omega⟩

/-- In the calm, `W` and `S` are true together. -/
theorem naive_system_consistent (i : Interpretation Sig (Trace Sig)) :
    Naive.system.solution.ConsistentAt Naive.system i :=
  ⟨calm, (holds_union _ _ _ _).mpr
    ⟨(naiveW_iff _).mpr naive_calm, (latch_iff _).mpr (latching_calm _ (.inl rfl))⟩⟩

/-- In the descent, `W` and `S` are true together. -/
theorem reviewed_system_consistent (i : Interpretation Sig (Trace Sig)) :
    Reviewed.system.solution.ConsistentAt Reviewed.system i :=
  ⟨descent, (holds_union _ _ _ _).mpr
    ⟨(reviewedW_iff _).mpr reviewed_descent, (filter_iff _).mpr (filtering_descent _ (.inl rfl))⟩⟩

/-- `W` alone does not give `R`: in `hover` the engines never stop. -/
theorem naive_system_nonVacuous : Naive.system.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩, (naiveW_iff _).mpr naive_hover,
    fun h => hover_not_requirements ((mission_iff _).mp h)⟩

theorem reviewed_system_nonVacuous : Reviewed.system.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩, (reviewedW_iff _).mpr reviewed_hover,
    fun h => hover_not_requirements ((mission_iff _).mp h)⟩

/-! ## What the contracts compute

In `spec.gh`, the command of `latch.c` at instant `n` is
`low_at(n) && seen_upto(n)`, and the command of `filter.c` is
`low_at(n) && sensor_at(n)`. These theorems say that a command of that form
gives the design. The proofs for the software level use them. -/

/-- The sensor has reported contact at instant `n` or before. In
`spec.gh` it is `seen_upto(n)`. -/
def seenBy (t : Trace Sig) (n : Nat) : Bool :=
  (List.range (n + 1)).any fun k => t k sensor

theorem seenBy_iff (t : Trace Sig) (n : Nat) :
    seenBy t n = true ↔ ∃ k ≤ n, t k sensor = true := by
  simp [seenBy, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]

/-- The postcondition of `step` in `latch.c` gives the latching design. -/
theorem latching_of_eq {t : Trace Sig} {o : Phen}
    (h : ∀ n, t n o = (t n low && seenBy t n)) : Latching t o where
  after n hs k hl := by
    rw [h, hl, Bool.true_and, seenBy_iff]
    exact ⟨n, Nat.le_add_right n k, hs⟩
  onlyLow n ho := by
    rw [h, Bool.and_eq_true] at ho
    exact ho.1
  waits n hw := by
    rw [h]
    have : seenBy t n = false := by
      rw [Bool.eq_false_iff]
      intro hs
      obtain ⟨k, hk, hs⟩ := (seenBy_iff t n).mp hs
      exact hw k hk hs
    rw [this, Bool.and_false]

/-- The postcondition of `step` in `filter.c` gives the filtering design. -/
theorem filtering_of_eq {t : Trace Sig} {o : Phen}
    (h : ∀ n, t n o = (t n low && t n sensor)) : Filtering t o where
  on n hs := by rw [h, hs.1, hs.2]; rfl
  only n ho := by rw [h, Bool.and_eq_true] at ho; exact ho

/-! ## Realizability -/

/-- `t` with the values of the phenomenon `p` replaced by `f`. -/
def setPhen (t : Trace Sig) (p : Phen) (f : Nat → Bool) : Trace Sig :=
  fun n q => if q = p then f n else t n q

@[simp] theorem setPhen_same (t : Trace Sig) (p : Phen) (f : Nat → Bool) (n : Nat) :
    setPhen t p f n p = f n := by
  simp [setPhen]

@[simp] theorem setPhen_other (t : Trace Sig) (p q : Phen) (f : Nat → Bool) (n : Nat)
    (h : q ≠ p) : setPhen t p f n q = t n q := by
  simp [setPhen, h]

/-- A truth value of a statement depends only on the phenomena in its
scope. -/
theorem formula_agree (i : Interpretation Sig (Trace Sig))
    (φ : Formula (Statement Sig (Ltl Sig))) (b b' : Trace Sig)
    (h : Trace.agree (Scope.scope φ) b b') :
    satisfies_formula (⟨i, b⟩ : M) φ ↔ satisfies_formula (⟨i, b'⟩ : M) φ := by
  induction φ with
  | atom a =>
    cases a with
    | informal inf => exact (i inf).property b b' h
    | formal f => exact Ltl.depends f b b' h
  | tt => exact Iff.rfl
  | not p ih => exact not_congr (ih h)
  | implies p q ihp ihq =>
    exact imp_congr (ihp (Trace.agree_mono Finset.subset_union_left h))
      (ihq (Trace.agree_mono Finset.subset_union_right h))
  | and p q ihp ihq =>
    exact and_congr (ihp (Trace.agree_mono Finset.subset_union_left h))
      (ihq (Trace.agree_mono Finset.subset_union_right h))
  | or p q ihp ihq =>
    exact or_congr (ihp (Trace.agree_mono Finset.subset_union_left h))
      (ihq (Trace.agree_mono Finset.subset_union_right h))

/-- If `W` reads only phenomena that the environment controls, the machine
cannot make `W` false. The hidden phenomena are those of `b`, and the
others are those of the machine's behavior. -/
theorem envFeasible_of_scope (P : Problem ctx stmts) {S : Solution K}
    (i : Interpretation Sig (Trace Sig))
    (b : Trace Sig)
    (hscope : ∀ k ∈ P.W, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig),
      P.phenomenonClass p ∈ envControls)
    (hW : Holds (⟨i, b⟩ : M) stmts P.W) : S.EnvFeasibleAt P i b := by
  intro b' hag _
  let b'' : Trace Sig := fun n p => if P.phenomenonClass p = .eh then b n p else b' n p
  refine ⟨b'', ?_, ?_⟩
  · intro n p hp
    have : P.phenomenonClass p ≠ .eh := (Finset.mem_filter.mp hp).2
    simp [b'', this]
  · intro k hk
    refine (formula_agree i (stmts k).statement b b'' ?_).mp (hW k hk)
    intro n p hp
    have hc := hscope k hk p hp
    by_cases he : P.phenomenonClass p = .eh
    · simp [b'', he]
    · have hev : P.phenomenonClass p = .ev := by
        simp only [envControls, Finset.mem_insert, Finset.mem_singleton] at hc
        tauto
      simp only [b'', he, ite_false]
      exact hag n p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩)

/-- What the latching design outputs at instant `n`. -/
def latchOut (t : Trace Sig) (n : Nat) : Bool := t n low && seenBy t n

/-- What the filtering design outputs at instant `n`. -/
def filterOut (t : Trace Sig) (n : Nat) : Bool := t n low && t n sensor

theorem latching_put (t : Trace Sig) (o : Phen) (hl : o ≠ low) (hs : o ≠ sensor) :
    Latching (setPhen t o (latchOut t)) o :=
  latching_of_eq fun n => by
    simp only [setPhen_same, latchOut, setPhen_other _ _ _ _ _ (Ne.symm hl), seenBy,
      setPhen_other _ _ _ _ _ (Ne.symm hs)]

theorem filtering_put (t : Trace Sig) (o : Phen) (hl : o ≠ low) (hs : o ≠ sensor) :
    Filtering (setPhen t o (filterOut t)) o :=
  filtering_of_eq fun n => by
    simp only [setPhen_same, filterOut, setPhen_other _ _ _ _ _ (Ne.symm hl),
      setPhen_other _ _ _ _ _ (Ne.symm hs)]

/-- `put` on a phenomenon that the environment does not control keeps what
the machine sees of the environment. -/
theorem agree_put (P : Problem ctx stmts) (t : Trace Sig) (o : Phen) (f : Nat → Bool)
    (ho : P.phenomenonClass o ≠ .ev) :
    Behavior.agree P.envVisible t (setPhen t o f) := by
  intro n p hp
  have : p ≠ o := fun e => ho (e ▸ (Finset.mem_filter.mp hp).2)
  simp [this]

/-- The valve can follow each command of the software. -/
theorem software_envFeasible (P : Problem ctx stmts) {S : Solution K} (hW : P.W = {↑Engine.valve})
    (hc : P.phenomenonClass cutoff = .eh) (i : Interpretation Sig (Trace Sig))
    (b : Trace Sig) : S.EnvFeasibleAt P i b := by
  intro b' _ _
  refine ⟨setPhen b' cutoff (fun n => b' n cmd), ?_, ?_⟩
  · intro n p hp
    have : p ≠ cutoff := fun e => (Finset.mem_filter.mp hp).2 (e ▸ hc)
    simp [this]
  · rw [hW]
    exact (valve_iff _).mpr fun n => by
      simp [setPhen_other _ _ _ _ _ (show cmd ≠ cutoff by decide)]

/-- With the valve: the machine cannot make the domain knowledge false. `W₀` reads only what the environment controls, and it
does not read the engines. The hidden phenomena are those of `b`, and the
valve follows each command. -/
theorem lander_envFeasible (P : Problem ctx stmts) {S : Solution K} (W₀ : Finset K)
    (hW : P.W = W₀ ∪ {↑Engine.valve})
    (hc : P.phenomenonClass cutoff = .eh) (hcmd : P.phenomenonClass cmd ≠ .eh)
    (hscope : ∀ k ∈ W₀, ∀ p ∈ (Scope.scope (stmts k) : PhenSet Sig),
      P.phenomenonClass p ∈ envControls ∧ p ≠ cutoff)
    (i : Interpretation Sig (Trace Sig)) (b : Trace Sig)
    (hb : Holds (⟨i, b⟩ : M) stmts W₀) : S.EnvFeasibleAt P i b := by
  intro b' hag _
  let b₀ : Trace Sig := fun n p => if P.phenomenonClass p = .eh then b n p else b' n p
  refine ⟨setPhen b₀ cutoff (fun n => b' n cmd), ?_, ?_⟩
  · intro n p hp
    have hne : P.phenomenonClass p ≠ .eh := (Finset.mem_filter.mp hp).2
    have : p ≠ cutoff := fun e => hne (e ▸ hc)
    simp [setPhen, this, b₀, hne]
  · rw [hW, holds_union]
    refine ⟨?_, (valve_iff _).mpr fun n => by simp [setPhen, b₀, hcmd]⟩
    intro k hk
    refine (formula_agree i (stmts k).statement b _ ?_).mp (hb k hk)
    intro n p hp
    obtain ⟨hc', hne⟩ := hscope k hk p hp
    by_cases he : P.phenomenonClass p = .eh
    · simp [setPhen, hne, b₀, he]
    · have hev : P.phenomenonClass p = .ev := by
        simp only [envControls, Finset.mem_insert, Finset.mem_singleton] at hc'
        tauto
      have := hag n p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev⟩)
      simp [setPhen, hne, b₀, he, this]

/-! ## The test of the legs -/

/-- The test of the legs falsifies the naive `W`. -/
theorem deploy_test_refutes_naive (m : M) (obs : Holds m stmts {↑Observation.deploy_test}) :
    ¬ Holds m stmts Naive.lander := by
  intro h
  have w := (naiveW_iff m).mp h
  unfold_lander
  obtain ⟨n, _, hs, hl⟩ := obs
  have := w.onlyContact n hs
  simp_all

/-- The reviewed `W` permits the test of the legs. -/
theorem deploy_test_fits_reviewed :
    Holds (⟨noInformal, descent⟩ : M) stmts (Reviewed.lander ∪ {↑Observation.deploy_test}) := by
  rw [holds_union]
  refine ⟨(reviewedW_iff _).mpr reviewed_descent, ?_⟩
  unfold_lander
  exact ⟨0, by simp [descent]⟩

/-! ## The software

The specification of `software` is the contract of `step`. These theorems
say that the contract, through the valve, gives the specification of
`system`, and that a machine can satisfy the contract. -/

/-- The contract of `latch.c`: the latching design, for the command. -/
abbrev LatchContract (t : Trace Sig) : Prop := Latching t cmd

def FilterContract (t : Trace Sig) : Prop :=
  ∀ n, t n cmd = true ↔ (t n low = true ∧ t n sensor = true)

theorem latchContract_iff (m : M) :
    Holds m stmts {↑Contract.latch_after_reading, ↑Contract.latch_only_low,
        ↑Contract.latch_waits_for_reading} ↔
      LatchContract m.behavior := by
  unfold_lander
  exact ⟨fun ⟨a, o, w⟩ => ⟨a, o, w⟩, fun ⟨a, o, w⟩ => ⟨a, o, w⟩⟩

theorem filterContract_iff (m : M) :
    Holds m stmts {↑Contract.filter_cmd} ↔ FilterContract m.behavior := by
  unfold_lander
  exact Iff.rfl

theorem seenBy_zero (t : Trace Sig) : seenBy t 0 = t 0 sensor := by
  simp [seenBy]

theorem seenBy_succ (t : Trace Sig) (n : Nat) :
    seenBy t (n + 1) = (t (n + 1) sensor || seenBy t n) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, seenBy_iff, seenBy_iff]
  constructor
  · rintro ⟨k, hk, hs⟩
    rcases Nat.lt_or_eq_of_le hk with h | h
    · exact .inr ⟨k, by omega, hs⟩
    · exact .inl (h ▸ hs)
  · rintro (h | ⟨k, hk, hs⟩)
    · exact ⟨n + 1, le_rfl, h⟩
    · exact ⟨k, by omega, hs⟩

/-- The latching design gives the line of `spec.gh`: the output at instant
`n` is `low_at(n) && seen_upto(n)`. `latching_of_eq` is the other
direction. -/
theorem Latching.eq {t : Trace Sig} {o : Phen} (c : Latching t o) (n : Nat) :
    t n o = (t n low && seenBy t n) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, seenBy_iff]
  constructor
  · intro ho
    refine ⟨c.onlyLow n ho, ?_⟩
    by_contra hs
    have := c.waits n fun k hk hk' => hs ⟨k, hk, hk'⟩
    rw [ho] at this
    exact Bool.noConfusion this
  · rintro ⟨hl, k, hk, hs⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact c.after k hs d hl

/-- The contract of `latch.c` gives the latching design. -/
theorem LatchContract.latching {t : Trace Sig} (c : LatchContract t) : Latching t Lander.cmd :=
  c

/-- The contract of `filter.c` gives the filtering design. -/
theorem FilterContract.filtering {t : Trace Sig} (c : FilterContract t) : Filtering t cmd :=
  filtering_of_eq fun n => by
    rw [Bool.eq_iff_iff, c n, Bool.and_eq_true]

theorem latchContract_calm : LatchContract calm :=
  latching_calm _ (.inr rfl)

theorem filterContract_descent : FilterContract descent := by
  intro n
  simp [descent]
  omega

theorem naive_software_adequate : Naive.software.solution.Adequate (B := Trace Sig) Naive.software :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (latch_iff m).mpr
      (((latchContract_iff m).mp h.2).latching.through_valve ((valve_iff m).mp h.1))

theorem reviewed_software_adequate : Reviewed.software.solution.Adequate (B := Trace Sig) Reviewed.software :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (filter_iff m).mpr
      (((filterContract_iff m).mp h.2).filtering.through_valve ((valve_iff m).mp h.1))

/-- The calm satisfies the valve and the contract. -/
theorem naive_software_calm (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, calm⟩ : M) stmts (Naive.software.W ∪ Naive.software.solution.S) :=
  (holds_union _ _ _ _).mpr
    ⟨(valve_iff _).mpr valve_calm, (latchContract_iff _).mpr latchContract_calm⟩

/-- The descent satisfies the valve and the contract. -/
theorem reviewed_software_descent (i : Interpretation Sig (Trace Sig)) :
    Holds (⟨i, descent⟩ : M) stmts (Reviewed.software.W ∪ Reviewed.software.solution.S) :=
  (holds_union _ _ _ _).mpr
    ⟨(valve_iff _).mpr valve_descent, (filterContract_iff _).mpr filterContract_descent⟩

theorem naive_software_consistent (i : Interpretation Sig (Trace Sig)) :
    Naive.software.solution.ConsistentAt Naive.software i :=
  ⟨calm, naive_software_calm i⟩

theorem reviewed_software_consistent (i : Interpretation Sig (Trace Sig)) :
    Reviewed.software.solution.ConsistentAt Reviewed.software i :=
  ⟨descent, reviewed_software_descent i⟩

theorem naive_software_nonVacuous : Naive.software.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩, (valve_iff _).mpr valve_hover,
    fun h => hover_not_latching _ (.inl rfl) ((latch_iff _).mp h)⟩

theorem reviewed_software_nonVacuous : Reviewed.software.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩, (valve_iff _).mpr valve_hover,
    fun h => hover_not_filtering _ (.inl rfl) ((filter_iff _).mp h)⟩

/-- A machine that satisfies the contract of `latch.c`: the command is
`latch_cmd`. -/
theorem latchContract_put (t : Trace Sig) :
    LatchContract (setPhen t cmd (latchOut t)) :=
  latching_put t cmd (by decide) (by decide)

theorem filterContract_put (t : Trace Sig) :
    FilterContract (setPhen t cmd (filterOut t)) := by
  intro n
  simp [setPhen, filterOut]

theorem naive_software_realizable (i : Interpretation Sig (Trace Sig)) :
    Naive.software.solution.RealizableAt Naive.software i := fun b _ =>
  ⟨⟨_, agree_put _ b cmd _ (by decide),
      (latchContract_iff _).mpr (latchContract_put b)⟩,
    software_envFeasible _ rfl rfl i b⟩

theorem reviewed_software_realizable (i : Interpretation Sig (Trace Sig)) :
    Reviewed.software.solution.RealizableAt Reviewed.software i := fun b _ =>
  ⟨⟨_, agree_put _ b cmd _ (by decide),
      (filterContract_iff _).mpr (filterContract_put b)⟩,
    software_envFeasible _ rfl rfl i b⟩

/-! ## The problems with the contracts -/

/-- The contract is adequate for `Naive.endToEnd`: with the valve it gives the
design, and the design with the lander gives the requirements. -/
theorem naive_adequate :
    Naive.software.solution.Adequate (B := Trace Sig) Naive.endToEnd := by
  intro i r hr b h
  rw [holds_union] at h
  exact naive_system_adequate i r hr b ((holds_union _ _ _ _).mpr
    ⟨h.1.mono (by decide), fun k hk => naive_software_adequate i k hk b
      ((holds_union _ _ _ _).mpr ⟨h.1.mono (by decide), h.2⟩)⟩)

theorem reviewed_adequate :
    Reviewed.software.solution.Adequate (B := Trace Sig) Reviewed.endToEnd := by
  intro i r hr b h
  rw [holds_union] at h
  exact reviewed_system_adequate i r hr b ((holds_union _ _ _ _).mpr
    ⟨h.1.mono (by decide), fun k hk => reviewed_software_adequate i k hk b
      ((holds_union _ _ _ _).mpr ⟨h.1.mono (by decide), h.2⟩)⟩)

/-- `W` alone does not give `R`: in `hover` the engines never stop. -/
theorem naive_nonVacuous : Naive.endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩,
    Holds.mono (by decide : Naive.endToEnd.W ⊆ Naive.lander ∪ {↑Engine.valve})
      ((holds_union _ _ _ _).mpr ⟨(naiveW_iff _).mpr naive_hover, (valve_iff _).mpr valve_hover⟩),
    fun h => hover_not_requirements ((mission_iff _).mp h)⟩

theorem reviewed_nonVacuous : Reviewed.endToEnd.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, hover⟩,
    Holds.mono (by decide : Reviewed.endToEnd.W ⊆ Reviewed.lander ∪ {↑Engine.valve})
      ((holds_union _ _ _ _).mpr
        ⟨(reviewedW_iff _).mpr reviewed_hover, (valve_iff _).mpr valve_hover⟩),
    fun h => hover_not_requirements ((mission_iff _).mp h)⟩

end Lander
