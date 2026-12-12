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
