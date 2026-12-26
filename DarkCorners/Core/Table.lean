import DarkCorners.Core.Keys
import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/-!
# Tables

A table gives a value to each key. The key is the identity of the value: two
keys are equal or not, and Lean can decide it, also when Lean cannot decide
that two values are equal.

Tables are made in parts. Each part has its own type of keys, and it can be
in its own file. `t₁ ⊕ₜ t₂` joins two tables: its keys are the sum of the two
types of keys, so the keys of two parts cannot clash.

- `Table K α`: a table of `α` with keys in `K`. It is a function.
- `t₁ ⊕ₜ t₂` (`Table.sum`): the join.
- `KeyIn K₁ K₂`: the keys `K₁` are a part of the keys `K₂`. Lean finds the
  path in a sum, and a key of a part is used as a key of the whole with no
  more writing (a coercion).
- `Table.Sub t₁ t₂`: `t₁` is a part of `t₂`: a key of `t₁` has the same value
  in `t₂`.
- `KeyName K`: each key has a name, for reports.
- `KeyEq K`: Lean can decide if two keys are the same.

## Equality of the keys of a sum

Declare the instance one time, where the type of keys is defined:

    instance : DecidableEq K := KeyEq.dec

Do not use `inferInstance` there. `DecidableEq K` is a function type,
`(a b : K) → Decidable (a = b)`. The search for the instance of a sum solves
each part two times: one time as it is, and one time below the arguments
`a b`. The size of the answer is thus two times larger for each type of the
sum, and with seven types Lean stops the search
(`synthInstance.maxSize`). `KeyEq` is a class that is not a function type,
so each part is solved one time. The instance that it gives for a sum is the
standard one, `instDecidableEqSum`.

## Mathlib

Mathlib has the pieces, and no bundled table of this kind:

- `Sum.elim` is the join, and `Function.Embedding` (`K₁ ↪ K₂`, with `inl`,
  `inr`, `trans`) is the inclusion of keys. This module uses the two.
- `List.map` moves a list of keys along an embedding (`List.lift` here).
- `AList` and `Finmap` are maps with keys in one type, with a proof that no
  key is there two times. They fit tables that are joined with a check
  (`Nodup` of the keys), not tables that are joined with a sum.

The class `KeyIn` is new: Mathlib has no class that finds an inclusion into a
sum.
-/

namespace DarkCorners

universe u

/-- A table of `α` with keys in `K`. -/
abbrev Table (K : Type) (α : Type u) := K → α

/-- The join of two tables. A key is a key of the first or of the second. -/
abbrev Table.sum {K₁ K₂ : Type} {α : Type u} (t₁ : Table K₁ α) (t₂ : Table K₂ α) : Table (K₁ ⊕ K₂) α :=
  Sum.elim t₁ t₂

@[inherit_doc] infixr:30 " ⊕ₜ " => Table.sum

/-! ## Keys of a part -/

/-- The keys `K₁` are a part of the keys `K₂`. -/
class KeyIn (K₁ K₂ : Type) where
  emb : K₁ ↪ K₂

namespace KeyIn

/-- Each type of keys is a part of itself. -/
instance refl {K : Type} : KeyIn K K where
  emb := Function.Embedding.refl K

/-- A part of the left side of a sum is a part of the sum. -/
instance left {K₁ K₂ K₃ : Type} [KeyIn K₁ K₂] : KeyIn K₁ (K₂ ⊕ K₃) where
  emb := (emb (K₁ := K₁) (K₂ := K₂)).trans Function.Embedding.inl

/-- A part of the right side of a sum is a part of the sum. -/
instance right {K₁ K₂ K₃ : Type} [KeyIn K₁ K₃] : KeyIn K₁ (K₂ ⊕ K₃) where
  emb := (emb (K₁ := K₁) (K₂ := K₃)).trans Function.Embedding.inr

/-- A key of a part, as a key of the whole. -/
def lift {K₁ K₂ : Type} [KeyIn K₁ K₂] (k : K₁) : K₂ :=
  emb k

/-- Two keys of a part are the same key of the whole only if they are the
same key. -/
theorem lift_injective {K₁ K₂ : Type} [KeyIn K₁ K₂] :
    Function.Injective (lift : K₁ → K₂) :=
  (emb (K₁ := K₁) (K₂ := K₂)).injective

@[simp] theorem lift_refl {K : Type} (k : K) : (lift k : K) = k :=
  rfl

@[simp] theorem lift_left {K₁ K₂ K₃ : Type} [KeyIn K₁ K₂] (k : K₁) :
    (lift k : K₂ ⊕ K₃) = Sum.inl (lift k) :=
  rfl

@[simp] theorem lift_right {K₁ K₂ K₃ : Type} [KeyIn K₁ K₃] (k : K₁) :
    (lift k : K₂ ⊕ K₃) = Sum.inr (lift k) :=
  rfl

/-- A key of a part is used as a key of the whole. -/
instance {K₁ K₂ : Type} [KeyIn K₁ K₂] : CoeHTCT K₁ K₂ where
  coe := lift

end KeyIn

/-- A list of keys of a part, as a list of keys of the whole. -/
def _root_.List.lift {K₁ : Type} (K₂ : Type) [KeyIn K₁ K₂] (s : List K₁) : List K₂ :=
  s.map KeyIn.emb

@[simp] theorem _root_.List.mem_lift {K₁ K₂ : Type} [KeyIn K₁ K₂] (s : List K₁) (k : K₁) :
    (KeyIn.lift k : K₂) ∈ s.lift K₂ ↔ k ∈ s := by
  simp [List.lift, KeyIn.lift]

/-! ## Equality of keys -/

/-- Lean can decide if two keys are the same. The class has the same content
as `DecidableEq K`. It is not a function type, so the search for the instance
of a sum of many types stays small. -/
class KeyEq (K : Type) where
  dec : DecidableEq K

/-- A type with `DecidableEq`, such as an enumeration that derives it. -/
instance (priority := low) KeyEq.ofDecidableEq {K : Type} [DecidableEq K] : KeyEq K :=
  ⟨inferInstance⟩

/-- Two keys of a sum are the same if they are in the same part and are the
same there. -/
instance KeyEq.sum {K₁ K₂ : Type} [KeyEq K₁] [KeyEq K₂] : KeyEq (K₁ ⊕ K₂) :=
  ⟨@instDecidableEqSum _ _ KeyEq.dec KeyEq.dec⟩

/-- Lean decides the equality of the keys of a sum through `KeyEq`. Lean
tries this instance before the standard instance of a sum, because it is
later: the search through the standard instance does not end for a sum of
many types. An instance for one type of keys is later again, and comes
first. -/
instance KeyEq.decSum {K₁ K₂ : Type} [KeyEq K₁] [KeyEq K₂] :
    DecidableEq (K₁ ⊕ K₂) :=
  (KeyEq.sum (K₁ := K₁) (K₂ := K₂)).dec

/-- The instance for a sum is the standard one. -/
example {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] :
    (KeyEq.dec : DecidableEq (K₁ ⊕ K₂)) = instDecidableEqSum := rfl

/-! ## Names of keys -/

/-- A type of keys that have names. A report shows the name of a key. -/
class KeyName (K : Type) where
  name : K → String

/-- The name of a key of a sum is its name in its part. -/
instance {K₁ K₂ : Type} [KeyName K₁] [KeyName K₂] : KeyName (K₁ ⊕ K₂) where
  name := Sum.elim KeyName.name KeyName.name

/-- The name of a key is the name of its constructor. An enumeration that
derives `Repr` has this instance. The priority is low: an instance that a
person writes, and the instance of a sum, come first. -/
instance (priority := low) KeyName.ofRepr {K : Type} [Repr K] : KeyName K where
  name := fun k => ((reprStr k).splitOn ".").getLast?.getD ""

/-! ## Tables of a part -/

/-- `t₁` is a part of `t₂`: a key of `t₁` has the same value in `t₂`. -/
class Table.Sub {K₁ K₂ : Type} {α : Type u} [KeyIn K₁ K₂] (t₁ : Table K₁ α) (t₂ : Table K₂ α) : Prop where
  get : ∀ k : K₁, t₂ (KeyIn.lift k) = t₁ k

namespace Table.Sub

instance refl {K : Type} {α : Type u} (t : Table K α) : Table.Sub t t where
  get := fun _ => rfl

instance left {K₁ K₂ K₃ : Type} {α : Type u} [KeyIn K₁ K₂] (t₁ : Table K₁ α) (t₂ : Table K₂ α)
    (t₃ : Table K₃ α) [Table.Sub t₁ t₂] : Table.Sub t₁ (t₂ ⊕ₜ t₃) where
  get := fun k => Table.Sub.get (t₂ := t₂) k

instance right {K₁ K₂ K₃ : Type} {α : Type u} [KeyIn K₁ K₃] (t₁ : Table K₁ α) (t₂ : Table K₂ α)
    (t₃ : Table K₃ α) [Table.Sub t₁ t₃] : Table.Sub t₁ (t₂ ⊕ₜ t₃) where
  get := fun k => Table.Sub.get (t₂ := t₃) k

/-- The values of a list of keys of a part are the same in the whole. -/
theorem map_lift {K₁ K₂ : Type} {α : Type u} [KeyIn K₁ K₂] (t₁ : Table K₁ α) (t₂ : Table K₂ α)
    [Table.Sub t₁ t₂] (ks : List K₁) : (ks.map KeyIn.lift).map t₂ = ks.map t₁ := by
  simp [Function.comp_def, Table.Sub.get (t₁ := t₁) (t₂ := t₂)]

end Table.Sub

/-! ## Example -/

section Example

private inductive Fruit
  | apple
  | pear
  deriving DecidableEq

private inductive Tool
  | saw
  deriving DecidableEq

private inductive Metal
  | iron
  deriving DecidableEq

private def fruits : Table Fruit String
  | .apple => "an apple"
  | .pear => "a pear"

private def tools : Table Tool String
  | .saw => "a saw"

private def metals : Table Metal String
  | .iron => "iron"

/-- Three parts, with a sum in a sum on the left. -/
private abbrev all : Table ((Fruit ⊕ Tool) ⊕ Metal) String :=
  (fruits ⊕ₜ tools) ⊕ₜ metals

-- A key of a part is used as a key of the whole.
example : (Fruit ⊕ Tool) ⊕ Metal := Tool.saw

-- The value is the value of the part.
example : all Tool.saw = "a saw" := rfl
example : Table.Sub tools all := inferInstance
example : Table.Sub (fruits ⊕ₜ tools) all := inferInstance

-- Lean decides if two keys are equal, also keys of two parts.
example : ((Fruit.pear : (Fruit ⊕ Tool) ⊕ Metal) ≠ Tool.saw) := by decide

-- The union of two lists of keys has a key one time.
example : ({↑Fruit.pear, ↑Metal.iron} ∪ {↑Metal.iron} : List ((Fruit ⊕ Tool) ⊕ Metal)).length = 2 := by
  decide

end Example

end DarkCorners
