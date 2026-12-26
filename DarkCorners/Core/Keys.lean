import Mathlib.Data.List.Basic
import Mathlib.Data.List.Lattice
import Mathlib.Logic.Embedding.Basic

/-!
# Lists of keys, used as sets

The library keeps statements in lists of keys: a person writes a list, and a
report shows it in the same order. A list is used as a set: only its elements
count. Lean has the set notation for lists: `∅`, `{a, b}`, `∪`, `∩`, `⊆`. The
notation `{a, b}` and the union keep a key one time.

This file has the lemmas about the elements, with the names that `Finset`
uses. `Keys.Same` says that two lists have the same elements.
-/

namespace Keys
variable {α β : Type*} [DecidableEq α] {a b : α} {s t u : List α}

/-- The union and the intersection of two lists use the decidable equality of
the type. Lean has these operations for each `BEq` of the type, and a type
can have more than one. With these instances, each `∪` of the library is the
same operation. -/
instance (priority := high) instUnion : Union (List α) := ⟨List.union⟩

@[inherit_doc instUnion]
instance (priority := high) instInter : Inter (List α) := ⟨List.inter⟩

omit [DecidableEq α] in
theorem mem_singleton : a ∈ ({b} : List α) ↔ a = b := List.mem_singleton

omit [DecidableEq α] in
theorem mem_singleton_self (a : α) : a ∈ ({a} : List α) := List.mem_singleton.mpr rfl

theorem mem_insert : a ∈ insert b s ↔ a = b ∨ a ∈ s := List.mem_insert_iff

theorem mem_union : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := List.mem_union_iff

theorem mem_union_left (t : List α) (h : a ∈ s) : a ∈ s ∪ t := mem_union.mpr (.inl h)

theorem mem_union_right (s : List α) (h : a ∈ t) : a ∈ s ∪ t := mem_union.mpr (.inr h)

theorem subset_union_left : s ⊆ s ∪ t := fun _ h => mem_union_left _ h

theorem subset_union_right : t ⊆ s ∪ t := fun _ h => mem_union_right _ h

theorem union_subset (h₁ : s ⊆ u) (h₂ : t ⊆ u) : s ∪ t ⊆ u :=
  fun _ h => (mem_union.mp h).elim (@h₁ _) (@h₂ _)

theorem union_subset_union (h₁ : s ⊆ u) {v : List α} (h₂ : t ⊆ v) : s ∪ t ⊆ u ∪ v :=
  union_subset (fun _ h => mem_union_left _ (h₁ h)) (fun _ h => mem_union_right _ (h₂ h))

theorem mem_inter : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := List.mem_inter_iff

/-- The elements of `s` that are not in `t`. -/
def sdiff (s t : List α) : List α := s.filter (· ∉ t)

theorem mem_sdiff : a ∈ sdiff s t ↔ a ∈ s ∧ a ∉ t := by
  simp [sdiff]

theorem sdiff_subset : sdiff s t ⊆ s := fun _ h => (mem_sdiff.mp h).1

omit [DecidableEq α] in
theorem mem_map {f : α ↪ β} {b : β} : b ∈ s.map f ↔ ∃ a ∈ s, f a = b := List.mem_map

omit [DecidableEq α] in
theorem mem_map_of_mem (f : α ↪ β) (h : a ∈ s) : f a ∈ s.map f := List.mem_map_of_mem h

omit [DecidableEq α] in
theorem mem_map' (f : α ↪ β) : f a ∈ s.map f ↔ a ∈ s :=
  ⟨fun h => let ⟨_, h', e⟩ := List.mem_map.mp h; f.injective e ▸ h', mem_map_of_mem f⟩

theorem map_insert [DecidableEq β] (f : α ↪ β) : (insert a s).map f = insert (f a) (s.map f) := by
  show (List.insert a s).map f = List.insert (f a) (s.map f)
  by_cases h : a ∈ s
  · rw [List.insert_of_mem h, List.insert_of_mem (mem_map_of_mem f h)]
  · rw [List.insert_of_not_mem h, List.insert_of_not_mem (fun h' => h ((mem_map' f).mp h'))]
    rfl

theorem map_union [DecidableEq β] (f : α ↪ β) : (s ∪ t).map f = s.map f ∪ t.map f := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.cons_union, List.map_cons, List.cons_union, ← ih]
    exact map_insert f

/-- The union of a list for each position. -/
def unionFin {n : Nat} (f : Fin n → List α) : List α :=
  (List.finRange n).foldr (fun j acc => f j ∪ acc) []

theorem mem_unionFin {n : Nat} {f : Fin n → List α} : a ∈ unionFin f ↔ ∃ j, a ∈ f j := by
  have : ∀ l : List (Fin n), a ∈ l.foldr (fun j acc => f j ∪ acc) [] ↔ ∃ j ∈ l, a ∈ f j := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih => simp [List.foldr, ih]
  simpa [unionFin] using this (List.finRange n)

/-- Two lists have the same elements. Lean can decide it. -/
def Same (s t : List α) : Prop := s ⊆ t ∧ t ⊆ s

instance : Decidable (Same s t) := inferInstanceAs (Decidable (_ ∧ _))

omit [DecidableEq α] in
theorem Same.mem (h : Same s t) : a ∈ s ↔ a ∈ t := ⟨@h.1 _, @h.2 _⟩

omit [DecidableEq α] in
theorem Same.refl (s : List α) : Same s s := ⟨List.Subset.refl _, List.Subset.refl _⟩

omit [DecidableEq α] in
theorem Same.of_eq (h : s = t) : Same s t := h ▸ Same.refl s

omit [DecidableEq α] in
theorem Same.symm (h : Same s t) : Same t s := ⟨h.2, h.1⟩

end Keys
