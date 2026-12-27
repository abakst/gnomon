module

public import DarkCorners.Core
public import DarkCorners.Core.Syntax
public import DarkCorners.Problems.Class
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

open DarkCorners

-- In a context diagram, an interface describes which phenomena are shared
-- between a set of domains.
structure Interface (Dom : Type) (domain : Table Dom Signature) where
  domains : Finset Dom
  phenomena : Finset (Σ d : Dom, (domain d).Phenomenon)
  inside : ∀ p ∈ phenomena, p.1 ∈ domains := by decide

-- A context diagram is a set of domains + their phenomena + a set of interfaces
-- describing how the domains are connected (via shared phenomena)
structure ContextDiagram where
  Dom : Type
  domain : Table Dom Signature
  interfaces : List (Interface Dom domain)
  [dom_fin : Fintype Dom]
  [dom_deceq : DecidableEq Dom]
  [dom_keyname : KeyName Dom]

attribute [instance] ContextDiagram.dom_fin ContextDiagram.dom_deceq ContextDiagram.dom_keyname

-- The phenomena of a context is the sum of each domain's phenomena
-- In the dependent pair, the first element is the owning domain
abbrev ContextDiagram.Phenomenon (C : ContextDiagram) : Type :=
  Σ d : C.Dom, (C.domain d).Phenomenon

-- The signature of a context
@[reducible]
def ContextDiagram.signature (C : ContextDiagram) : Signature where
  Phenomenon := C.Phenomenon
  phenomenonName := fun p => s!"{KeyName.name p.1}.{(C.domain p.1).phenomenonName p.2}"
  denotation := fun p => (C.domain p.1).denotation p.2
  designation := fun p => (C.domain p.1).designation p.2

-- The domain that controls a phenomenon: the first part of the pair.
def ContextDiagram.controller (C : ContextDiagram) (p : C.Phenomenon) : C.Dom :=
  p.1

-- The domains that observe a phenomenon: each domain of an interface that
-- lists the phenomenon, but not its controller.
def ContextDiagram.observers (C : ContextDiagram) (p : C.Phenomenon) : Finset C.Dom :=
  Finset.univ.filter fun d =>
    d ≠ C.controller p ∧ ∃ I ∈ C.interfaces, d ∈ I.domains ∧ p ∈ I.phenomena

-- The class of a phenomenon (environment vs. machine; visible vs. hidden)
def ContextDiagram.classOf (C : ContextDiagram) (machine : Finset C.Dom) (p : C.Phenomenon) : Class :=
  if C.controller p ∈ machine then
    -- 'sh' or 'sv'
    if ∃ d ∈ C.observers p, d ∉ machine then .sv else .sh
  else
    -- 'eh' or 'ev'
    if ∃ d ∈ C.observers p, d ∈ machine then .ev else .eh

-- A smaller machine in the same context. What the environment controls, it
-- still controls. What the environment reads, it still reads. The smaller
-- machine reads nothing new.
theorem ContextDiagram.classOf_narrow (C : ContextDiagram) {M M' : Finset C.Dom} (h : M' ⊆ M)
    (p : C.Phenomenon) :
    (C.classOf M p ∈ envControls -> C.classOf M' p ∈ envControls)
    ∧ (C.classOf M p ∈ envReads -> C.classOf M' p ∈ envReads)
    ∧ (C.classOf M' p ∈ machineReads -> C.classOf M p ∈ machineReads) := by
  unfold ContextDiagram.classOf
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

/-- A refinement from C₀ to C₁, -/
structure ContextDiagram.Refinement (C₀ C₁ : ContextDiagram) where
  parent : C₁.Dom -> C₀.Dom
  hom : C₀.signature.Hom C₁.signature
  phenomenon_inj : Function.Injective hom.map
  -- owner stays inside parent
  owner : ∀ p, parent (hom.map p).1 = p.1
  -- if a domain of C₀ observes p, then some child of d in C₁ observes p
  shared : ∀ p d,
    d ≠ p.1 ->
    (d ∈ C₀.observers p ↔ ∃ d', parent d' = d ∧ d' ∈ C₁.observers (hom.map p))

/-- The fiber -/
def ContextDiagram.Refinement.fiber (r : ContextDiagram.Refinement C₀ C₁) (M : Finset C₀.Dom) : Finset C₁.Dom :=
  Finset.univ.filter (r.parent · ∈ M)

theorem classOf_eq (r : ContextDiagram.Refinement C₀ C₁) (M : Finset C₀.Dom) (p : C₀.Phenomenon) :
  C₁.classOf (r.fiber M) (r.hom.map p) = C₀.classOf M p := by
  have hmem : ∀ d', d' ∈ r.fiber M ↔ r.parent d' ∈ M := by
    simp [ContextDiagram.Refinement.fiber]
  -- an observer of p is never its controller
  have ne_owner : ∀ d ∈ C₀.observers p, d ≠ p.1 := fun d hd =>
    (Finset.mem_filter.mp hd).2.1
  -- for a property the controller lacks, the observers of p that have it are
  -- the parents of the observers of `r.hom.map p` that have it
  have key : ∀ Q : C₀.Dom → Prop, ¬ Q p.1 →
      ((∃ d' ∈ C₁.observers (r.hom.map p), Q (r.parent d'))
        ↔ ∃ d ∈ C₀.observers p, Q d) := by
    intro Q hQ
    constructor
    · rintro ⟨d', hd', hq⟩
      have hne : r.parent d' ≠ p.1 := fun h => hQ (h ▸ hq)
      exact ⟨_, (r.shared p _ hne).mpr ⟨d', rfl, hd'⟩, hq⟩
    · rintro ⟨d, hd, hq⟩
      obtain ⟨d', rfl, hd'⟩ := (r.shared p d (ne_owner d hd)).mp hd
      exact ⟨d', hd', hq⟩
  have hpar : r.parent (C₁.controller (r.hom.map p)) = C₀.controller p :=
    r.owner p
  unfold ContextDiagram.classOf
  simp only [hmem, hpar]
  by_cases h : C₀.controller p ∈ M
  · simp only [h, ↓reduceIte, key (· ∉ M) (by simpa [ContextDiagram.controller] using h)]
  · simp only [h, ↓reduceIte, key (· ∈ M) (by simpa [ContextDiagram.controller] using h)]
