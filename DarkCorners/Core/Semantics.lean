import DarkCorners.Core.Syntax

/-! # Semantics: behaviors, formalisms, structures, satisfaction and entailment. -/

class Behavior (Sig : Signature) (Bx : Type) where
  /-- There is a behavior. If not, each claim about all behaviors is true. -/
  nonempty : Nonempty Bx
  agree : PhenSet Sig -> Bx -> Bx -> Prop
  equiv : ∀ X, Equivalence (agree X)
  agree_mono : X ⊆ Y -> agree Y m m' -> agree X m m'
  /-- Two behaviors that agree on `X` and on `Y` agree on `X ∪ Y`. -/
  agree_union : agree X m m' -> agree Y m m' -> agree (X ∪ Y) m m'

def Depends Sig Bx [Behavior Sig Bx] (X : PhenSet Sig) (P : Bx -> Prop) :=
  ∀ b₁ b₂, Behavior.agree X b₁ b₂ -> (P b₁ <-> P b₂)

class Models (B : outParam Type) (A : Type) where
  satisfies : B -> A -> Prop

instance { A : Type } : Models A (A -> Prop) where
  satisfies := fun a p => p a

-- The interpretation of an informal statement is a set of behaviors that depend only on its scope
def Interpretation S B [Behavior S B] :=
  (i : Informal S) -> { p // Depends S B (i.scope) p }

def satisfies_formula [Models B A] (b : B) (f : Formula A):  Prop :=
  match f with
  | .tt => True
  | .atom a => Models.satisfies b a
  | .not f => ¬ satisfies_formula b f
  | .implies p q => satisfies_formula b p -> satisfies_formula b q
  | .and p q => satisfies_formula b p ∧ satisfies_formula b q
  | .or p q => satisfies_formula b p ∨ satisfies_formula b q

instance {B A : Type} [Models B A]: Models B (Formula A) where
  satisfies := satisfies_formula

structure Structure S B [Behavior S B] where
  interpretation : Interpretation S B
  behavior : B

instance {S : Signature} {B A : Type} [Scope S A] [Behavior S B] [Models B A] : Models (Structure S B) (Statement S A) where
  satisfies := fun struct stmt =>
    match stmt with
    | .informal i => (struct.interpretation i).val struct.behavior
    | .formal f => Models.satisfies struct.behavior f

class DependsOnScope (S : Signature) (B A : Type) [Behavior S B] [Models B A] [Scope S A] :
    Prop where
  depends : ∀ a : A, Depends S B (Scope.scope a) (fun b => Models.satisfies b a)

theorem Formula.depends {S : Signature} {B A : Type} [Scope S A] [Behavior S B] [Models B A]
    [DependsOnScope S B A] (i : Interpretation S B) (φ : Formula (Statement S A)) (b b' : B)
    (h : Behavior.agree (Scope.scope φ : PhenSet S) b b') :
    satisfies_formula (⟨i, b⟩ : Structure S B) φ ↔
      satisfies_formula (⟨i, b'⟩ : Structure S B) φ := by
  induction φ with
  | atom a =>
    cases a with
    | informal inf => exact (i inf).property b b' h
    | formal f => exact DependsOnScope.depends f b b' h
  | tt => exact Iff.rfl
  | not p ih => exact not_congr (ih h)
  | implies p q ihp ihq =>
    exact imp_congr (ihp (Behavior.agree_mono Finset.subset_union_left h))
      (ihq (Behavior.agree_mono Finset.subset_union_right h))
  | and p q ihp ihq =>
    exact and_congr (ihp (Behavior.agree_mono Finset.subset_union_left h))
      (ihq (Behavior.agree_mono Finset.subset_union_right h))
  | or p q ihp ihq =>
    exact or_congr (ihp (Behavior.agree_mono Finset.subset_union_left h))
      (ihq (Behavior.agree_mono Finset.subset_union_right h))

/-! ## Substitution of phenomena

A map `f : S.Hom S'` gives each phenomenon of `S` a phenomenon of `S'`.

- A behavior over `S'` gives a behavior over `S`: read each phenomenon at its
  image (`Restrict`).
- A statement over `S` gives a statement over `S'`: replace each phenomenon by
  its image (`Subst`).

The statement after substitution is true on a behavior exactly when the
statement before is true on the restricted behavior. -/

/-- Behaviors of the family `B` can be read along a map of phenomena. -/
class Restrict (B : Signature -> Type) [∀ S, Behavior S (B S)] where
  restrict : {S S' : Signature} -> S.Hom S' -> B S' -> B S
  /-- Two behaviors agree on the images of `X` exactly when their
  restrictions agree on `X`. -/
  agree : ∀ {S S' : Signature} (f : S.Hom S') (X : PhenSet S) (b b' : B S'),
    Behavior.agree (X.image f.map) b b' ↔ Behavior.agree X (restrict f b) (restrict f b')

/-- A behavior over `S` can be put into a behavior over `S'`, along an
injective map of phenomena. A base behavior over `S'` gives the values of the
phenomena that are not images. -/
class Extend (B : Signature -> Type) [∀ S, Behavior S (B S)] [Restrict B] where
  extend : {S S' : Signature} -> (f : S.Hom S') -> Function.Injective f.map ->
    B S -> B S' -> B S'
  /-- Its restriction is the given behavior. -/
  restrict_extend : ∀ {S S' : Signature} (f : S.Hom S') (hf : Function.Injective f.map)
    (b : B S) (base : B S'), Restrict.restrict f (extend f hf b base) = b
  /-- It agrees with the base outside the image. -/
  agree_base : ∀ {S S' : Signature} (f : S.Hom S') (hf : Function.Injective f.map)
    (b : B S) (base : B S'),
    Behavior.agree (Finset.univ \ Finset.univ.image f.map) (extend f hf b base) base

/-- The extension of `b` agrees with `c` on the images of `X` and outside the
image, if `b` agrees with the restriction of `c` on `X`, and the base agrees
with `c` outside the image. -/
theorem Extend.agree {B : Signature -> Type} [∀ S, Behavior S (B S)] [Restrict B] [Extend B]
    {S S' : Signature} (f : S.Hom S') (hf : Function.Injective f.map)
    {X : PhenSet S} {b : B S} {base c : B S'}
    (h : Behavior.agree X b (Restrict.restrict f c))
    (hbase : Behavior.agree (Finset.univ \ Finset.univ.image f.map) base c) :
    Behavior.agree (X.image f.map ∪ (Finset.univ \ Finset.univ.image f.map))
      (Extend.extend f hf b base) c := by
  apply Behavior.agree_union
  · rw [Restrict.agree, Extend.restrict_extend]
    exact h
  · exact (Behavior.equiv _).trans (Extend.agree_base f hf b base) hbase

/-- Statements of the family `A` permit substitution of phenomena. -/
class Subst (A : Signature -> Type) (B : outParam (Signature -> Type))
    [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (A S)] [∀ S, Scope S (A S)] where
  subst : {S S' : Signature} -> S.Hom S' -> A S -> A S'
  /-- The scope after substitution is the image of the scope. -/
  scope : ∀ {S S' : Signature} (f : S.Hom S') (a : A S),
    (Scope.scope (subst f a) : PhenSet S') = (Scope.scope a : PhenSet S).image f.map
  /-- Substitution keeps the meaning. -/
  satisfies : ∀ {S S' : Signature} (f : S.Hom S') (a : A S) (b : B S'),
    Models.satisfies b (subst f a) ↔ Models.satisfies (Restrict.restrict f b) a

section
variable {A B : Signature -> Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (A S)] [∀ S, Scope S (A S)] [Subst A B]
variable {S S' : Signature}

def Informal.subst (f : S.Hom S') (i : Informal S) : Informal S' :=
  ⟨i.name, i.designation, i.scope.image f.map⟩

def Statement.subst (f : S.Hom S') : Statement S (A S) -> Statement S' (A S')
  | .informal i => .informal (i.subst f)
  | .formal a => .formal (Subst.subst f a)

theorem Statement.subst_scope (f : S.Hom S') (s : Statement S (A S)) :
    (Scope.scope (s.subst f) : PhenSet S') = (Scope.scope s : PhenSet S).image f.map := by
  cases s with
  | informal i => rfl
  | formal a => exact Subst.scope f a

theorem Formula.subst_scope (f : S.Hom S') (φ : Formula (Statement S (A S))) :
    (Scope.scope (φ.map (Statement.subst f)) : PhenSet S')
      = (Scope.scope φ : PhenSet S).image f.map := by
  induction φ with
  | atom a => exact Statement.subst_scope f a
  | tt => rfl
  | not p ih => exact ih
  | implies p q ihp ihq | and p q ihp ihq | or p q ihp ihq =>
    change Formula.scope S' _ ∪ Formula.scope S' _ = (Formula.scope S p ∪ Formula.scope S q).image _
    rw [Finset.image_union]
    exact congrArg₂ _ ihp ihq

def Interpretation.Along (f : S.Hom S') (i : Interpretation S (B S))
    (i' : Interpretation S' (B S')) : Prop :=
  ∀ (inf : Informal S) (b : B S'), (i' (inf.subst f)).val b ↔ (i inf).val (Restrict.restrict f b)

theorem Formula.subst_satisfies (f : S.Hom S') {i : Interpretation S (B S)}
    {i' : Interpretation S' (B S')} (along : Interpretation.Along f i i')
    (φ : Formula (Statement S (A S))) (b : B S') :
    satisfies_formula (⟨i', b⟩ : Structure S' (B S')) (φ.map (Statement.subst f)) ↔
      satisfies_formula (⟨i, Restrict.restrict f b⟩ : Structure S (B S)) φ := by
  induction φ with
  | atom a =>
    cases a with
    | informal inf => exact along inf b
    | formal a => exact Subst.satisfies f a b
  | tt => exact Iff.rfl
  | not p ih => exact not_congr ih
  | implies p q ihp ihq => exact imp_congr ihp ihq
  | and p q ihp ihq => exact and_congr ihp ihq
  | or p q ihp ihq => exact or_congr ihp ihq


/-! ## Interpretations along a map of phenomena -/

/-- The upper interpretation that a lower interpretation gives. An informal
statement is true of `b` if some lower behavior satisfies its image and its
restriction agrees with `b` on the scope of the statement. -/
def Interpretation.restrict (f : S.Hom S') (i' : Interpretation S' (B S')) :
    Interpretation S (B S) :=
  fun inf =>
    ⟨fun b => ∃ b', Behavior.agree inf.scope (Restrict.restrict f b') b ∧ (i' (inf.subst f)).val b',
     fun _ _ h =>
      ⟨fun ⟨b', hb', hi⟩ => ⟨b', (Behavior.equiv _).trans hb' h, hi⟩,
       fun ⟨b', hb', hi⟩ => ⟨b', (Behavior.equiv _).trans hb' ((Behavior.equiv _).symm h), hi⟩⟩⟩

/-- The lower interpretation and the upper interpretation that it gives agree
along `f`. -/
theorem Interpretation.restrict_along (f : S.Hom S') (i' : Interpretation S' (B S')) :
    Interpretation.Along f (i'.restrict f) i' := by
  intro inf b
  constructor
  · intro h
    exact ⟨b, (Behavior.equiv _).refl _, h⟩
  · rintro ⟨b', hb', hi⟩
    exact ((i' (inf.subst f)).property b' b ((Restrict.agree f inf.scope b' b).mpr hb')).mp hi

/-- Two informal statements with the same image are the same, if `f` is
injective. -/
theorem Informal.subst_injective (f : S.Hom S') (hf : Function.Injective f.map) :
    Function.Injective (Informal.subst f) := by
  rintro ⟨n₁, d₁, s₁⟩ ⟨n₂, d₂, s₂⟩ h
  simp only [Informal.subst, Informal.mk.injEq] at h
  obtain ⟨rfl, rfl, h₃⟩ := h
  rw [Finset.image_injective hf h₃]

/-- The lower interpretation that an upper interpretation gives. The image of
an informal statement has the meaning of the statement, after restriction.
Each other informal statement is true. -/
noncomputable def Interpretation.extend (f : S.Hom S') (i : Interpretation S (B S)) :
    Interpretation S' (B S') :=
  open Classical in fun inf' =>
    if h : ∃ inf : Informal S, inf.subst f = inf' then
      ⟨fun b => (i h.choose).val (Restrict.restrict f b), fun b₁ b₂ hb => by
        rw [← h.choose_spec] at hb
        exact (i h.choose).property _ _ ((Restrict.agree f _ b₁ b₂).mp hb)⟩
    else ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-- An upper interpretation and the lower interpretation that it gives agree
along `f`, if `f` is injective. -/
theorem Interpretation.extend_along (f : S.Hom S') (hf : Function.Injective f.map)
    (i : Interpretation S (B S)) : Interpretation.Along f i (i.extend f) := by
  intro inf b
  have h : ∃ inf' : Informal S, inf'.subst f = inf.subst f := ⟨inf, rfl⟩
  have hc : h.choose = inf := Informal.subst_injective f hf h.choose_spec
  simp only [Interpretation.extend, dite_eq_left h]
  rw [hc]

/-- An upper interpretation comes back from the lower interpretation that it
gives, if `f` is injective. -/
theorem Interpretation.restrict_extend [Extend B] (f : S.Hom S') (hf : Function.Injective f.map)
    (i : Interpretation S (B S)) : (i.extend f).restrict f = i := by
  obtain ⟨base⟩ := Behavior.nonempty (Sig := S') (Bx := B S')
  funext inf
  apply Subtype.ext
  funext b
  have h₁ := (i.extend f).restrict_along f inf (Extend.extend f hf b base)
  have h₂ := i.extend_along f hf inf (Extend.extend f hf b base)
  rw [Extend.restrict_extend] at h₁ h₂
  exact propext (h₁.symm.trans h₂)

end

section variable {S : Signature} {A : Type} (B : Type) [Behavior S B] [Scope S A] [Models B A]

def Entails (ps : List A) (q : A): Prop :=
  ∀ (b : B), List.Forall (Models.satisfies b) ps -> Models.satisfies b q

/-- `ps ⊢[B] q`: the formulas `ps` entail `q` over behaviors of type `B`. -/
notation:25 ps:26 " ⊢[" B "] " q:26 => Entails B ps q

def Valid (a : A) := [] ⊢[B] a

/-- Cut: if `Γ₁` with `M` gives `r`, and `Γ₂` gives each formula of `M`, then
`Γ₁` with `Γ₂` gives `r`. -/
theorem Entails.cut {Γ₁ Γ₂ M : List A} {r : A}
    (h₁ : Γ₁ ++ M ⊢[B] r) (h₂ : ∀ m ∈ M, Γ₂ ⊢[B] m) : Γ₁ ++ Γ₂ ⊢[B] r := by
  intro m hm
  rw [List.forall_iff_forall_mem] at hm
  apply h₁ m
  rw [List.forall_iff_forall_mem]
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hm x (List.mem_append_left _ h)
  · exact h₂ x h m (List.forall_iff_forall_mem.mpr fun y hy => hm y (List.mem_append_right _ hy))
