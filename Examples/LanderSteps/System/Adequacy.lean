module

public import Examples.LanderSteps.System.Statements

/-!
# lander with steps: the design of the system level is adequate

A reviewer does not need to read this file.

- `design_adequate`: the filtering design is adequate.
- `Naive.design_adequate`: the latching design is adequate with the naive
  domain knowledge.
-/

open DarkCorners Instant

namespace LanderSteps

/-- A lander on the surface stays there. -/
theorem Surface.landed_of_le {t : Trace Sig} (w : Surface t) {k n : Nat}
    (hk : t k landed = true) (h : k ≤ n) : t n landed = true := by
  induction h with
  | refl => exact hk
  | step _ ih => exact w.stays _ ih

/-- **The design that flew gives the requirements, if the sensor reports
contact only at contact.** -/
theorem latchDesign_naive {t : Trace Sig} (w : NaiveW t) (d : LatchDesign t) :
    Requirements t where
  noEarly n hc := by
    by_contra hl
    have : ∀ k ≤ n, ¬t k sensor = true := fun k hk hs =>
      hl (w.surface.landed_of_le (w.onlyContact k hs) hk)
    rw [d.waits n this] at hc
    exact Bool.false_ne_true hc
  after n hl := d.later n ⟨w.surface.contact n hl, w.surface.low n hl⟩

/-- With the reviewed domain knowledge, the filtering design gives the
requirements. -/
theorem filterDesign_reviewed {t : Trace Sig} (w : ReviewedWorld t) (d : FilterDesign t) :
    Requirements t where
  noEarly n hc := by
    obtain ⟨hlow, hs⟩ := d.only n hc
    by_contra hl
    have := w.high n (w.spurious n ⟨hs, by simpa using hl⟩)
    rw [hlow] at this
    exact Bool.noConfusion this
  after n hl := d.later n ⟨w.surface.contact n hl, w.surface.low n hl⟩

/-- A problem is adequate if, in each behavior, `W` and `S` give all of `R`. -/
theorem adequate_of_holds {P : Problem ctx} {S : Solution ctx.K}
    (h : ∀ m : M, Holds m ctx.stmts (P.W ∪ S.S) → Holds m ctx.stmts P.R) :
    S.Adequate (B := Trace Sig) P :=
  fun i r hr b hm => h ⟨i, b⟩ hm r hr

/-- The filtering design is adequate. -/
public theorem design_adequate : design.Adequate (B := Trace Sig) endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (mission_iff m).mpr
      (filterDesign_reviewed ((world_iff m).mp h.1).reviewed ((design_iff m).mp h.2))

/-- The latching design is adequate with the naive domain knowledge. -/
public theorem Naive.design_adequate : Naive.design.Adequate (B := Trace Sig) Naive.endToEnd :=
  adequate_of_holds fun m h => by
    rw [holds_union] at h
    exact (naive_mission_iff m).mpr
      (latchDesign_naive ((naive_iff m).mp h.1) ((latchDesign_iff m).mp h.2))

end LanderSteps
