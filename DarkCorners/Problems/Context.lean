import DarkCorners.Core
import DarkCorners.Core.Syntax
import DarkCorners.Problems.Class
import Mathlib.Data.Fintype.Sigma

open DarkCorners

-- In a context diagram, an interface describes which phenomena are shared
-- between a set of domains.
structure Interface (Dom : Type) (domain : Table Dom Signature) where
  domains : Finset Dom
  phenomena : Finset (Σ d : Dom, (domain d).Phenomenon)
  inside : ∀ p ∈ phenomena, p.1 ∈ domains := by decide

-- A context diagram is a set of domains + their phenomena + a set of interfaces
-- describing how the domains are connected (via shared phenomena)
structure Context where
  Dom : Type
  domain : Table Dom Signature
  interfaces : List (Interface Dom domain)
  [dom_fin : Fintype Dom]
  [dom_deceq : DecidableEq Dom]
  [dom_keyname : KeyName Dom]

attribute [instance] Context.dom_fin Context.dom_deceq Context.dom_keyname

-- The phenomena of a context is the sum of each domain's phenomena
-- In the dependent pair, the first element is the owning domain
abbrev Context.Phenomenon (C : Context) : Type :=
  Σ d : C.Dom, (C.domain d).Phenomenon

-- The signature of a context
@[reducible]
def Context.signature (C : Context) : Signature where
  Phenomenon := C.Phenomenon
  phenomenonName := fun p => s!"{KeyName.name p.1}.{(C.domain p.1).phenomenonName p.2}"
  denotation := fun p => (C.domain p.1).denotation p.2
  designation := fun p => (C.domain p.1).designation p.2

-- The domain that controls a phenomenon: the first part of the pair.
def Context.controller (C : Context) (p : C.Phenomenon) : C.Dom :=
  p.1

-- The domains that observe a phenomenon: each domain of an interface that
-- lists the phenomenon, but not its controller.
def Context.observers (C : Context) (p : C.Phenomenon) : Finset C.Dom :=
  Finset.univ.filter fun d =>
    d ≠ C.controller p ∧ ∃ I ∈ C.interfaces, d ∈ I.domains ∧ p ∈ I.phenomena

-- The class of a phenomenon (environment vs. machine; visible vs. hidden)
def Context.classOf (C : Context) (machine : Finset C.Dom) (p : C.Phenomenon) : Class :=
  if C.controller p ∈ machine then
    -- 'sh' or 'sv'
    if ∃ d ∈ C.observers p, d ∉ machine then .sv else .sh
  else
    -- 'eh' or 'ev'
    if ∃ d ∈ C.observers p, d ∈ machine then .ev else .eh

-- A smaller machine in the same context. What the environment controls, it
-- still controls. What the environment reads, it still reads. The smaller
-- machine reads nothing new.
theorem Context.classOf_narrow (C : Context) {M M' : Finset C.Dom} (h : M' ⊆ M)
    (p : C.Phenomenon) :
    (C.classOf M p ∈ envControls -> C.classOf M' p ∈ envControls)
    ∧ (C.classOf M p ∈ envReads -> C.classOf M' p ∈ envReads)
    ∧ (C.classOf M' p ∈ machineReads -> C.classOf M p ∈ machineReads) := by
  unfold Context.classOf
  by_cases hc : C.controller p ∈ M <;> by_cases hc' : C.controller p ∈ M'
  · by_cases ho : ∃ d ∈ C.observers p, d ∉ M
    · have ho' : ∃ d ∈ C.observers p, d ∉ M' := by
        obtain ⟨d, hd, hdM⟩ := ho
        exact ⟨d, hd, fun hd' => hdM (h hd')⟩
      simp [hc, hc', ho, ho', envControls, envReads, machineReads]
    · by_cases ho' : ∃ d ∈ C.observers p, d ∉ M' <;>
        simp [hc, hc', ho, ho', envControls, envReads, machineReads]
  · by_cases ho : ∃ d ∈ C.observers p, d ∉ M <;>
      by_cases ho' : ∃ d ∈ C.observers p, d ∈ M' <;>
        simp [hc, hc', ho, ho', envControls, envReads, machineReads]
  · exact absurd (h hc') hc
  · by_cases ho' : ∃ d ∈ C.observers p, d ∈ M'
    · have ho : ∃ d ∈ C.observers p, d ∈ M := by
        obtain ⟨d, hd, hdM'⟩ := ho'
        exact ⟨d, hd, h hdM'⟩
      simp [hc, hc', ho, ho', envControls, envReads, machineReads]
    · by_cases ho : ∃ d ∈ C.observers p, d ∈ M <;>
        simp [hc, hc', ho, ho', envControls, envReads, machineReads]

/-- A refinement from C₁ to C₁, -/
structure Refinement (C₀ C₁ : Context) where
  parent : C₁.Dom -> C₀.Dom
  phenomenon : C₀.Phenomenon -> C₁.Phenomenon
  phenomenon_inj : Function.Injective phenomenon
  -- owner stays inside parent
  owner : ∀ p, parent (phenomenon p).1 = p.1
  -- if a domain of C₀ observes p, then some child of d in C₁ observes p
  shared : ∀ p d,
    d ≠ p.1 ->
    (d ∈ C₀.observers p ↔ ∃ d', parent d' = d ∧ d' ∈ C₁.observers (phenomenon p))
  -- for a C₁ phenomenon p, if d observes p then d is a parent of p.1
  fresh : ∀ p d,
    (p ∉ Finset.univ.image phenomenon) ->
    d ∈ C₁.observers p -> parent d = parent p.1

/-- The fiber -/
def Refinement.fiber (r : Refinement C₀ C₁) (M : Finset C₀.Dom) : Finset C₁.Dom :=
  Finset.univ.filter (r.parent · ∈ M)

theorem classOf_eq (r : Refinement C₀ C₁) (M : Finset C₀.Dom) (p : C₀.Phenomenon) :
  C₁.classOf (r.fiber M) (r.phenomenon p) = C₀.classOf M p := by
  have hmem : ∀ d', d' ∈ r.fiber M ↔ r.parent d' ∈ M := by
    simp [Refinement.fiber]
  -- an observer of p is never its controller
  have ne_owner : ∀ d ∈ C₀.observers p, d ≠ p.1 := fun d hd =>
    (Finset.mem_filter.mp hd).2.1
  -- for a property the controller lacks, the observers of p that have it are
  -- the parents of the observers of `r.phenomenon p` that have it
  have key : ∀ Q : C₀.Dom → Prop, ¬ Q p.1 →
      ((∃ d' ∈ C₁.observers (r.phenomenon p), Q (r.parent d'))
        ↔ ∃ d ∈ C₀.observers p, Q d) := by
    intro Q hQ
    constructor
    · rintro ⟨d', hd', hq⟩
      have hne : r.parent d' ≠ p.1 := fun h => hQ (h ▸ hq)
      exact ⟨_, (r.shared p _ hne).mpr ⟨d', rfl, hd'⟩, hq⟩
    · rintro ⟨d, hd, hq⟩
      obtain ⟨d', rfl, hd'⟩ := (r.shared p d (ne_owner d hd)).mp hd
      exact ⟨d', hd', hq⟩
  have hpar : r.parent (C₁.controller (r.phenomenon p)) = C₀.controller p :=
    r.owner p
  unfold Context.classOf
  simp only [hmem, hpar]
  by_cases h : C₀.controller p ∈ M
  · simp only [h, ↓reduceIte, key (· ∉ M) (by simpa [Context.controller] using h)]
  · simp only [h, ↓reduceIte, key (· ∈ M) (by simpa [Context.controller] using h)]

theorem classOf_fresh (r : Refinement C₀ C₁) (M : Finset C₀.Dom) (p : C₁.Phenomenon) (fresh : p ∉ Finset.univ.image r.phenomenon) :
  C₁.classOf (r.fiber M) p = .sh ∨ C₁.classOf (r.fiber M) p = .eh := by
  have hmem : ∀ d', d' ∈ r.fiber M ↔ r.parent d' ∈ M := by
    simp [Refinement.fiber]
  -- every observer of a fresh phenomenon has the same parent as its controller,
  -- so it lies in the fibre exactly when the controller does
  have hobs : ∀ d ∈ C₁.observers p, (d ∈ r.fiber M ↔ C₁.controller p ∈ r.fiber M) := by
    intro d hd
    simp only [hmem, r.fresh p d fresh hd, Context.controller]
  unfold Context.classOf
  by_cases h : C₁.controller p ∈ r.fiber M
  · left
    have ho : ¬ ∃ d ∈ C₁.observers p, d ∉ r.fiber M := by
      rintro ⟨d, hd, hdM⟩
      exact hdM ((hobs d hd).mpr h)
    simp only [h, ho, ↓reduceIte]
  · right
    have ho : ¬ ∃ d ∈ C₁.observers p, d ∈ r.fiber M := by
      rintro ⟨d, hd, hdM⟩
      exact h ((hobs d hd).mp hdM)
    simp only [h, ho, ↓reduceIte]
