import DarkCorners.Core

abbrev Justification (X : Type) := X -> Type

/-- `J x` is evidence for `x`. The evidence can trust statements of the type
`T`. `sound` says: in each behavior that satisfies the trusted statements, `x`
is true. Nobody proves the trusted statements. -/
class Justifies {B X : Type} (T : Type) [Models B X] [Models B T] (J : Justification X) where
  trusted : { x : X } -> J x -> List T
  sound : { x : X } -> (j : J x) ->
    ∀ b : B, List.Forall (Models.satisfies b) (trusted j) -> Models.satisfies b x

/-- Evidence from one of two sources. The two sources trust statements of the
same type. -/
instance {B X T : Type} [Models B X] [Models B T] {J₁ J₂ : Justification X}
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
