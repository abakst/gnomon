import DarkCorners.Core

abbrev Justification (X : Type) := X -> Type

/-- A trusted item of one of two types. -/
instance {B T₁ T₂ : Type} [Models B T₁] [Models B T₂] : Models B (T₁ ⊕ T₂) where
  satisfies := fun b t =>
    match t with
    | .inl t₁ => Models.satisfies b t₁
    | .inr t₂ => Models.satisfies b t₂

/-- `J x` is evidence for `x`. The evidence can trust items of the type `T`.
`sound` says: in each behavior that satisfies the trusted items, `x` is true.
Nobody proves the trusted items.

The trusted items are a set, so `T` has decidable equality: an item that two
pieces of evidence trust is there one time. -/
class Justifies {B X : Type} (T : Type) [DecidableEq T] [Models B X] [Models B T]
    (J : Justification X) where
  trusted : { x : X } -> J x -> Finset T
  sound : { x : X } -> (j : J x) ->
    ∀ b : B, (∀ t ∈ trusted j, Models.satisfies b t) -> Models.satisfies b x

/-- Evidence from one of two sources. The two sources trust items of the same
type. -/
instance {B X T : Type} [DecidableEq T] [Models B X] [Models B T] {J₁ J₂ : Justification X}
    [Justifies (B := B) T J₁] [Justifies (B := B) T J₂] :
    Justifies (B := B) T (fun x => J₁ x ⊕ J₂ x) where
  trusted := fun j =>
    match j with
    | .inl j₁ => Justifies.trusted (B := B) (T := T) j₁
    | .inr j₂ => Justifies.trusted (B := B) (T := T) j₂

  sound := fun j =>
    match j with
    | .inl j₁ => Justifies.sound (B := B) (T := T) j₁
    | .inr j₂ => Justifies.sound (B := B) (T := T) j₂

/-- Evidence from one of two sources that trust items of two types. The
evidence trusts items of the sum of the two types. -/
instance (priority := low) {B X T₁ T₂ : Type} [DecidableEq T₁] [DecidableEq T₂]
    [Models B X] [Models B T₁] [Models B T₂] {J₁ J₂ : Justification X}
    [Justifies (B := B) T₁ J₁] [Justifies (B := B) T₂ J₂] :
    Justifies (B := B) (T₁ ⊕ T₂) (fun x => J₁ x ⊕ J₂ x) where
  trusted := fun j =>
    match j with
    | .inl j₁ => (Justifies.trusted (B := B) (T := T₁) j₁).map Function.Embedding.inl
    | .inr j₂ => (Justifies.trusted (B := B) (T := T₂) j₂).map Function.Embedding.inr

  sound := fun j b trust =>
    match j with
    | .inl j₁ => Justifies.sound (B := B) (T := T₁) j₁ b fun t ht =>
        trust (.inl t) (Finset.mem_map_of_mem _ ht)
    | .inr j₂ => Justifies.sound (B := B) (T := T₂) j₂ b fun t ht =>
        trust (.inr t) (Finset.mem_map_of_mem _ ht)

/-! ## The trusted items as a list

A set has no order, so a program that Lean verifies cannot list it.
`JustifiesListed` gives the trusted items of a piece of evidence as a list,
with a proof that the list has the elements of the set. -/

/-- The trusted items of the evidence `J`, as a list. -/
class JustifiesListed {B X : Type} (T : Type) [DecidableEq T] [Models B X] [Models B T]
    (J : Justification X) [Justifies (B := B) T J] where
  list : { x : X } -> J x -> List T
  toFinset : ∀ { x : X } (j : J x), (list j).toFinset = Justifies.trusted (B := B) (T := T) j

instance {B X T : Type} [DecidableEq T] [Models B X] [Models B T] {J₁ J₂ : Justification X}
    [Justifies (B := B) T J₁] [Justifies (B := B) T J₂]
    [JustifiesListed (B := B) T J₁] [JustifiesListed (B := B) T J₂] :
    JustifiesListed (B := B) T (fun x => J₁ x ⊕ J₂ x) where
  list := fun j =>
    match j with
    | .inl j₁ => JustifiesListed.list (B := B) (T := T) j₁
    | .inr j₂ => JustifiesListed.list (B := B) (T := T) j₂
  toFinset := fun j =>
    match j with
    | .inl j₁ => JustifiesListed.toFinset (B := B) (T := T) j₁
    | .inr j₂ => JustifiesListed.toFinset (B := B) (T := T) j₂

instance (priority := low) {B X T₁ T₂ : Type} [DecidableEq T₁] [DecidableEq T₂]
    [Models B X] [Models B T₁] [Models B T₂] {J₁ J₂ : Justification X}
    [Justifies (B := B) T₁ J₁] [Justifies (B := B) T₂ J₂]
    [JustifiesListed (B := B) T₁ J₁] [JustifiesListed (B := B) T₂ J₂] :
    JustifiesListed (B := B) (T₁ ⊕ T₂) (fun x => J₁ x ⊕ J₂ x) where
  list := fun j =>
    match j with
    | .inl j₁ => (JustifiesListed.list (B := B) (T := T₁) j₁).map Sum.inl
    | .inr j₂ => (JustifiesListed.list (B := B) (T := T₂) j₂).map Sum.inr
  toFinset := fun j =>
    match j with
    | .inl j₁ => by
      have h := JustifiesListed.toFinset (B := B) (T := T₁) j₁
      show (List.map Sum.inl _).toFinset =
        (Justifies.trusted (B := B) (T := T₁) j₁).map Function.Embedding.inl
      rw [← h]
      ext t
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Function.Embedding.inl_apply]
    | .inr j₂ => by
      have h := JustifiesListed.toFinset (B := B) (T := T₂) j₂
      show (List.map Sum.inr _).toFinset =
        (Justifies.trusted (B := B) (T := T₂) j₂).map Function.Embedding.inr
      rw [← h]
      ext t
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Function.Embedding.inr_apply]
