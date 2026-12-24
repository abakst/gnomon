import Examples.Lander.Architecture
import Examples.Lander.Proofs

/-!
# lander: the proofs of the architecture level

The proofs about the problem of the flight software in each development: the
contract of `step` is adequate, relatively consistent, and not vacuous. A reviewer does
not need to read this file.

A statement of the system level is true of a behavior of this level exactly
when it is true of the restriction of the behavior (`lifted_iff`). So the
proofs use the theorems of the system level, with no change.
-/

open DarkCorners

namespace Lander.Architecture

abbrev M := Structure Sig (Trace Sig)

local macro "unfold_architecture" : tactic => `(tactic|
  unfold_ltl [holds_insert, holds_singleton,
    KeyIn.lift_left, KeyIn.lift_right, KeyIn.lift_refl, Sum.elim_inl, Sum.elim_inr,
    stmts, Table.sum, Engine.stmt, Contract.stmt, Architecture.stmt,
    latchAfterReading, latchOnlyLow, latchWaitsForReading, filterCommand, Architecture.valve])

/-- The behavior of the system level that a behavior of this level gives. -/
abbrev system (t : Trace Sig) : Trace Lander.Sig :=
  Restrict.restrict diagramRefinement.hom t

/-! ## The statements in ordinary Lean -/

def Valve (t : Trace Sig) : Prop :=
  ∀ n, t n cutoff = true ↔ t n cmd = true

/-- The contract of `latch.c`: the latching design, for the command. -/
abbrev LatchContract (t : Trace Sig) : Prop :=
  Latching (t · sensor) (t · low) (t · cmd)

/-- The contract of `filter.c`. -/
def FilterContract (t : Trace Sig) : Prop :=
  ∀ n, t n cmd = true ↔ (t n low = true ∧ t n sensor = true)

section
variable (m : M)

/-- Statements of the system level are true in a behavior of this level
exactly when they are true in its restriction. -/
theorem lifted_iff (ks : Finset Lander.K) :
    Holds m stmts (ks.map refinement.key) ↔
      Holds (⟨m.interpretation.restrict diagramRefinement.hom, system m.behavior⟩ : Lander.M)
        Lander.stmts ks :=
  refinement.holds_lift (m.interpretation.restrict_along _) ks m.behavior

theorem valve_iff : Holds m stmts {↑Engine.valve} ↔ Valve m.behavior := by
  unfold_architecture
  exact Iff.rfl

theorem latchContract_iff :
    Holds m stmts {↑Contract.latch_after_reading, ↑Contract.latch_only_low,
        ↑Contract.latch_waits_for_reading} ↔
      LatchContract m.behavior := by
  unfold_architecture
  exact ⟨fun ⟨a, o, w⟩ => ⟨a, o, w⟩, fun ⟨a, o, w⟩ => ⟨a, o, w⟩⟩

theorem filterContract_iff :
    Holds m stmts {↑Contract.filter_cmd} ↔ FilterContract m.behavior := by
  unfold_architecture
  exact Iff.rfl

end

/-! ## Through the valve -/

/-- The engines are shut down in the cycles of the command. -/
theorem Valve.cutoff_eq {t : Trace Sig} (v : Valve t) : (t · cutoff) = (t · cmd) :=
  funext fun n => Bool.eq_iff_iff.mpr (v n)

/-- The contract of `filter.c` gives the filtering design. -/
theorem FilterContract.filtering {t : Trace Sig} (c : FilterContract t) :
    Filtering (t · sensor) (t · low) (t · cmd) :=
  ⟨fun n => (c n).mpr, fun n => (c n).mp⟩

/-- Through the valve, the contract of `latch.c` gives the latching design of
the system level. -/
theorem LatchContract.design {t : Trace Sig} (v : Valve t) (c : LatchContract t) :
    LatchingIn (system t) :=
  show Latching (t · sensor) (t · low) (t · cutoff) from v.cutoff_eq ▸ c

/-- Through the valve, the contract of `filter.c` gives the filtering design
of the system level. -/
theorem FilterContract.design {t : Trace Sig} (v : Valve t) (c : FilterContract t) :
    FilteringIn (system t) :=
  show Filtering (t · sensor) (t · low) (t · cutoff) from v.cutoff_eq ▸ c.filtering

/-! ## Behaviors -/

/-- A behavior of the system level, with the software and the engines inside
the descent control: the software commands each shutdown in its cycle. -/
def inside (t : Trace Lander.Sig) : Trace Sig := fun n p =>
  match p with
  | landed => t n Lander.landed
  | deploying => t n Lander.deploying
  | low => t n Lander.low
  | sensor => t n Lander.sensor
  | cutoff => t n Lander.cutoff
  | cmd => t n Lander.cutoff
  | indicated => t n Lander.cutoff

/-- The system level sees the same behavior again. -/
theorem system_inside (t : Trace Lander.Sig) : system (inside t) = t := by
  funext n p
  obtain ⟨d, q⟩ := p
  cases d <;> cases q <;> rfl

theorem valve_inside (t : Trace Lander.Sig) : Valve (inside t) := fun _ => Iff.rfl

theorem latchContract_calm : LatchContract (inside calm) := latching_calm

theorem filterContract_descent : FilterContract (inside descent) := fun n =>
  ⟨filtering_descent.only n, filtering_descent.on n⟩

/-! ## What the contracts compute

In `spec.gh`, the command of `latch.c` at instant `n` is
`low_at(n) && seen_upto(n)`, and the command of `filter.c` is
`low_at(n) && sensor_at(n)`. `latching_of_eq` and `Latching.eq` say that the
contract of `latch.c` and its line of `spec.gh` say the same. -/

/-- The sensor has reported contact at instant `n` or before. In
`spec.gh` it is `seen_upto(n)`. -/
def seenBy (sensor : Nat → Bool) (n : Nat) : Bool :=
  (List.range (n + 1)).any sensor

theorem seenBy_iff (sensor : Nat → Bool) (n : Nat) :
    seenBy sensor n = true ↔ ∃ k ≤ n, sensor k = true := by
  simp [seenBy, List.any_eq_true, List.mem_range, Nat.lt_succ_iff]

theorem seenBy_zero (sensor : Nat → Bool) : seenBy sensor 0 = sensor 0 := by
  simp [seenBy]

theorem seenBy_succ (sensor : Nat → Bool) (n : Nat) :
    seenBy sensor (n + 1) = (sensor (n + 1) || seenBy sensor n) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, seenBy_iff, seenBy_iff]
  constructor
  · rintro ⟨k, hk, hs⟩
    rcases Nat.lt_or_eq_of_le hk with h | h
    · exact .inr ⟨k, by omega, hs⟩
    · exact .inl (h ▸ hs)
  · rintro (h | ⟨k, hk, hs⟩)
    · exact ⟨n + 1, le_rfl, h⟩
    · exact ⟨k, by omega, hs⟩

/-- What `latch.c` outputs at instant `n`: `latch_cmd(n)`. -/
def latchOut (t : Trace Sig) (n : Nat) : Bool := t n low && seenBy (t · sensor) n

/-- What `filter.c` outputs at instant `n`: `filter_cmd(n)`. -/
def filterOut (t : Trace Sig) (n : Nat) : Bool := t n low && t n sensor

/-- The postcondition of `step` in `latch.c` gives the latching design. -/
theorem latching_of_eq {sensor low out : Nat → Bool}
    (h : ∀ n, out n = (low n && seenBy sensor n)) : Latching sensor low out where
  after n hs k hl := by
    rw [h, hl, Bool.true_and, seenBy_iff]
    exact ⟨n, Nat.le_add_right n k, hs⟩
  onlyLow n ho := by
    rw [h, Bool.and_eq_true] at ho
    exact ho.1
  waits n hw := by
    rw [h]
    have : seenBy sensor n = false := by
      rw [Bool.eq_false_iff]
      intro hs
      obtain ⟨k, hk, hs⟩ := (seenBy_iff sensor n).mp hs
      exact hw k hk hs
    rw [this, Bool.and_false]

/-- The latching design gives the line of `spec.gh`: the output at instant
`n` is `low_at(n) && seen_upto(n)`. `latching_of_eq` is the other
direction. -/
theorem _root_.Lander.Latching.eq {sensor low out : Nat → Bool} (c : Latching sensor low out)
    (n : Nat) : out n = (low n && seenBy sensor n) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, seenBy_iff]
  constructor
  · intro ho
    exact ⟨c.onlyLow n ho, c.seen ho⟩
  · rintro ⟨hl, k, hk, hs⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact c.after k hs d hl

/-! ## Relative consistency -/

/-- `t` with the values of the phenomenon `p` replaced by `f`. -/
def setPhen (t : Trace Sig) (p : Phen) (f : Nat → Bool) : Trace Sig :=
  fun n q => if q = p then f n else t n q

@[simp] theorem setPhen_same (t : Trace Sig) (p : Phen) (f : Nat → Bool) (n : Nat) :
    setPhen t p f n p = f n := by
  simp [setPhen]

@[simp] theorem setPhen_other (t : Trace Sig) (p q : Phen) (f : Nat → Bool) (n : Nat)
    (h : q ≠ p) : setPhen t p f n q = t n q := by
  simp [setPhen, h]

/-- A new value for a phenomenon that the environment does not control keeps
what the machine sees of the environment. -/
theorem agree_setPhen (P : Problem ctx) (t : Trace Sig) (o : Phen) (f : Nat → Bool)
    (ho : P.phenomenonClass o ≠ .ev) :
    Behavior.agree P.envVisible t (setPhen t o f) := by
  intro n p hp
  have : p ≠ o := fun e => ho (e ▸ (Finset.mem_filter.mp hp).2)
  simp [this]

/-- The engines that follow each command make the valve statement true. -/
theorem valve_setPhen (t : Trace Sig) : Valve (setPhen t cutoff fun n => t n cmd) := fun n => by
  simp [setPhen_other _ _ _ _ _ (show cmd ≠ cutoff by decide)]

/-- The valve can follow each command of the software. -/
theorem software_envFeasible (P : Problem ctx) {S : Solution K} (hW : P.W = {↑Engine.valve})
    (hc : P.phenomenonClass cutoff = .eh) (i : Interpretation Sig (Trace Sig))
    (b : Trace Sig) : S.EnvFeasibleAt P i b := by
  intro b' _ _
  refine ⟨setPhen b' cutoff (fun n => b' n cmd), ?_, ?_⟩
  · intro n p hp
    have : p ≠ cutoff := fun e => (Finset.mem_filter.mp hp).2 (e ▸ hc)
    simp [this]
  · rw [hW]
    exact (valve_iff _).mpr (valve_setPhen b')

/-- A machine that controls the engines can make the valve statement true:
the engines follow each command. This is the obligation of `refineNarrow`
about the part of the machine that moves to the environment. -/
theorem valve_specFeasible (P : Problem ctx) (name : String)
    (hc : P.phenomenonClass cutoff ≠ .ev) (i : Interpretation Sig (Trace Sig)) (b : Trace Sig) :
    (⟨name, {↑Engine.valve}⟩ : Solution K).SpecFeasibleAt P i b :=
  ⟨setPhen b cutoff (fun n => b n cmd), agree_setPhen P b cutoff _ hc,
    (valve_iff _).mpr (valve_setPhen b)⟩

/-- A machine that satisfies the contract of `latch.c`: the command is
`latch_cmd`. -/
theorem latchContract_setPhen (t : Trace Sig) :
    LatchContract (setPhen t cmd (latchOut t)) :=
  latching_of_eq fun n => by
    simp only [setPhen_same, latchOut, setPhen_other _ _ _ _ _ (show low ≠ cmd by decide),
      setPhen_other _ _ _ _ _ (show sensor ≠ cmd by decide)]

/-- A machine that satisfies the contract of `filter.c`: the command is
`filter_cmd`. -/
theorem filterContract_setPhen (t : Trace Sig) :
    FilterContract (setPhen t cmd (filterOut t)) := by
  intro n
  simp [setPhen, filterOut]

/-! ## The software in the two developments -/

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx} {S : Solution K}
    (h : ∀ m : M, Holds m stmts (P.W ∪ S.S) → Holds m stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

theorem naive_software_adequate :
    Naive.software.solution.Adequate (B := Trace Sig) Naive.software :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (lifted_iff m _).mpr ((latch_iff _).mpr
      (((latchContract_iff m).mp h.2).design ((valve_iff m).mp h.1)))

theorem reviewed_software_adequate :
    Reviewed.software.solution.Adequate (B := Trace Sig) Reviewed.software :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (lifted_iff m _).mpr ((filter_iff _).mpr
      (((filterContract_iff m).mp h.2).design ((valve_iff m).mp h.1)))

/-- The calm satisfies the valve and the contract. -/
theorem naive_software_consistent (i : Interpretation Sig (Trace Sig)) :
    Naive.software.solution.ConsistentAt Naive.software i :=
  ⟨inside calm, (holds_union _ _ _ _).mpr
    ⟨(valve_iff _).mpr (valve_inside _), (latchContract_iff _).mpr latchContract_calm⟩⟩

/-- The descent satisfies the valve and the contract. -/
theorem reviewed_software_consistent (i : Interpretation Sig (Trace Sig)) :
    Reviewed.software.solution.ConsistentAt Reviewed.software i :=
  ⟨inside descent, (holds_union _ _ _ _).mpr
    ⟨(valve_iff _).mpr (valve_inside _), (filterContract_iff _).mpr filterContract_descent⟩⟩

theorem naive_software_nonVacuous : Naive.software.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, inside hover⟩, (valve_iff _).mpr (valve_inside _), fun h =>
    hover_not_latching (system_inside hover ▸ (latch_iff _).mp ((lifted_iff _ _).mp h))⟩

theorem reviewed_software_nonVacuous : Reviewed.software.NonVacuous (B := Trace Sig) :=
  ⟨⟨noInformal, inside hover⟩, (valve_iff _).mpr (valve_inside _), fun h =>
    hover_not_filtering (system_inside hover ▸ (filter_iff _).mp ((lifted_iff _ _).mp h))⟩

theorem naive_software_relativelyConsistent (i : Interpretation Sig (Trace Sig)) :
    Naive.software.solution.RelativelyConsistentAt Naive.software i := fun b _ =>
  ⟨⟨_, agree_setPhen _ b cmd _ (by decide),
      (latchContract_iff _).mpr (latchContract_setPhen b)⟩,
    software_envFeasible _ rfl rfl i b⟩

theorem reviewed_software_relativelyConsistent (i : Interpretation Sig (Trace Sig)) :
    Reviewed.software.solution.RelativelyConsistentAt Reviewed.software i := fun b _ =>
  ⟨⟨_, agree_setPhen _ b cmd _ (by decide),
      (filterContract_iff _).mpr (filterContract_setPhen b)⟩,
    software_envFeasible _ rfl rfl i b⟩

/-! ## The models of the two levels -/

/-- The two contexts are different: this level has more domains. -/
theorem differ : Lander.ctx ≠ ctx := fun h =>
  absurd (congrArg (fun Γ : Context Ltl => Fintype.card Γ.diagram.Dom) h) (by decide)

/-- A model for each context, from a model of the system level: this level
has the software and the engines inside the descent control. -/
noncomputable def models (m : Lander.M) : ∀ Γ : Context Ltl, Γ.Model Trace :=
  refinement.models ⟨m.interpretation.extend diagramRefinement.hom, inside m.behavior⟩

theorem models_system (m : Lander.M) : models m Lander.ctx = m := by
  unfold models
  rw [refinement.models_upper]
  exact congrArg₂ Structure.mk
    (m.interpretation.restrict_extend _ diagramRefinement.phenomenon_inj) (system_inside _)

theorem models_architecture (m : Lander.M) :
    models m ctx = ⟨m.interpretation.extend diagramRefinement.hom, inside m.behavior⟩ :=
  refinement.models_lower differ _

/-- The models of the two contexts agree. -/
theorem models_agree (m : Lander.M) :
    Interpretation.Along diagramRefinement.hom (models m Lander.ctx).interpretation
        (models m ctx).interpretation ∧
      Restrict.restrict diagramRefinement.hom (models m ctx).behavior =
        (models m Lander.ctx).behavior :=
  refinement.models_agree differ _

/-- The platform statements are true in these models, if the interpretation
of the system level says nothing about them. -/
theorem platform_models (m : Lander.M)
    (silent : ∀ inf : _root_.Informal Lander.Sig,
      inf.name ∈ ["harness", "drivers", "latch_init", "c_semantics"] →
        ∀ b, (m.interpretation inf).val b) :
    Holds (models m ctx) stmts
      {↑Tool.harness, ↑Tool.drivers, ↑Tool.latch_init, ↑Tool.c_semantics} := by
  have below : ∀ inf : _root_.Informal Sig,
      inf.name ∈ ["harness", "drivers", "latch_init", "c_semantics"] →
        ∀ b, ((m.interpretation.extend diagramRefinement.hom) inf).val b := by
    intro inf name b
    unfold Interpretation.extend
    split
    · next h =>
      exact silent _ (by rw [← h.choose_spec] at name; exact name) _
    · trivial
  rw [models_architecture]
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> exact below _ (by simp) _

end Lander.Architecture
