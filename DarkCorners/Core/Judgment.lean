module

public import DarkCorners.Core.Semantics
public import Mathlib.Data.Set.Basic

/-!
# Judgments: claims about sets of behaviors

A statement is true or false of one behavior. A claim of a development is
about all behaviors, or about some behavior, or about what a player of a game
can do. It is true or false at an interpretation of the informal statements.
This file gives a second logic, for these claims. It has two levels above the
statements.

1. A **property** (`Property`) is a set of behaviors, as data:

   - `stmts ks`: the behaviors that satisfy each statement of `ks`;
   - `imp p q`, `and p q`;
   - `keeping X p`: the behaviors that agree on the phenomena `X` with some
     behavior of `p`. The other phenomena are hidden;
   - `op o p`: an operator of the behavior type, on `p`.

2. A **judgment** (`Judgment`) is a formula (`Formula`). An atom is a
   quantifier with a property (`Judgment.Atom`):

   - `all`: each behavior is in the property;
   - `some`: some behavior is in the property;
   - `other q`: a quantifier of the behavior type.

A quantifier is a named condition on a set of behaviors (`Quantifies`). An
operator is a named function on sets of behaviors (`Operates`). A behavior
type gives its own: the traces give the conditions of a game. With the type
`Empty`, a behavior type gives none.

A judgment is data: Lean can decide if two judgments are the same. The data
fix the meaning (`Judgment.holds`).

## Sources

- Hiding as an operation on specifications, and the condition that a
  translated sentence and the reduced model agree (`Property.sat_lift`,
  `Judgment.holds_lift`): J. Goguen and R. Burstall, "Institutions: abstract
  model theory for specification and programming", J. ACM 39(1), 1992;
  D. Sannella and A. Tarlecki, "Specifications in an arbitrary institution",
  Information and Computation 76, 1988. The lift of a hidden part needs a
  behavior of the fine signature from a behavior of the coarse one
  (`Extend`): this is amalgamation.
- A quantifier as a class of sets: A. Mostowski, "On a generalization of
  quantifiers", Fundamenta Mathematicae 44, 1957.
-/

@[expose] public section

/-! ## Sets of behaviors -/

section Sets
variable {Sig : Signature} {Bx : Type} [Behavior Sig Bx]

/-- The behaviors that agree on `X` with some behavior of `P`. -/
def Behavior.keeping (X : PhenSet Sig) (P : Set Bx) : Set Bx :=
  {b | ∃ b', Behavior.agree X b b' ∧ b' ∈ P}

/-- A larger set of behaviors gives a larger set. -/
theorem Behavior.keeping_mono (X : PhenSet Sig) {P Q : Set Bx} (h : P ⊆ Q) :
    Behavior.keeping X P ⊆ Behavior.keeping X Q :=
  fun _ ⟨b', hb', hP⟩ => ⟨b', hb', h hP⟩

/-- Each behavior of `P` is in the set. -/
theorem Behavior.subset_keeping (X : PhenSet Sig) (P : Set Bx) : P ⊆ Behavior.keeping X P :=
  fun b hb => ⟨b, (Behavior.equiv X).refl b, hb⟩

end Sets

/-! ## Operators and quantifiers of a behavior type -/

/-- The type `O` names operators on sets of behaviors of the type `Bx`. -/
class Operates (Bx : Type) (O : Type) where
  apply : O → Set Bx → Set Bx

/-- The type `Q` names conditions on sets of behaviors of the type `Bx`. -/
class Quantifies (Bx : Type) (Q : Type) where
  holds : Q → Set Bx → Prop

/-- No operator. -/
instance {Bx : Type} : Operates Bx Empty := ⟨nofun⟩

/-- No quantifier. -/
instance {Bx : Type} : Quantifies Bx Empty := ⟨nofun⟩

/-- A quantifier: `all`, `some`, or a quantifier of the behavior type. -/
inductive Quantifier (Q : Type) where
  /-- Each behavior is in the set. -/
  | all
  /-- Some behavior is in the set. -/
  | some
  /-- A quantifier of the behavior type. -/
  | other (q : Q)
  deriving DecidableEq

/-- The meaning of a quantifier. -/
def Quantifier.holds {Bx Q : Type} [Quantifies Bx Q] : Quantifier Q → Set Bx → Prop
  | .all, P => ∀ b, b ∈ P
  | .some, P => ∃ b, b ∈ P
  | .other q, P => Quantifies.holds q P

/-- A quantifier is monotone: if it is true of a set, it is true of each
larger set. `all` and `some` are monotone. A quantifier of a behavior type
can be monotone or not. -/
def Quantifier.Monotone {Q : Type} (Bx : Type) [Quantifies Bx Q] (q : Quantifier Q) : Prop :=
  ∀ P R : Set Bx, P ⊆ R → q.holds P → q.holds R

theorem Quantifier.all_monotone {Bx Q : Type} [Quantifies Bx Q] :
    (Quantifier.all : Quantifier Q).Monotone Bx :=
  fun _ _ h hP b => h (hP b)

theorem Quantifier.some_monotone {Bx Q : Type} [Quantifies Bx Q] :
    (Quantifier.some : Quantifier Q).Monotone Bx :=
  fun _ _ h ⟨b, hb⟩ => ⟨b, h hb⟩

/-! ## Properties -/

/-- A set of behaviors, as data. `K` is the type of the keys of the
statements, and `O` names the operators of the behavior type. -/
inductive Property (Sig : Signature) (K O : Type) where
  /-- The behaviors that satisfy each statement of `ks`. -/
  | stmts (ks : List K)
  /-- The behaviors that are in `q` if they are in `p`. -/
  | imp (p q : Property Sig K O)
  /-- The behaviors that are in `p` and in `q`. -/
  | and (p q : Property Sig K O)
  /-- The behaviors that agree on `same` with some behavior of `p`. The other
  phenomena are hidden. -/
  | keeping (same : PhenSet Sig) (p : Property Sig K O)
  /-- An operator of the behavior type, on `p`. -/
  | op (o : O) (p : Property Sig K O)
  deriving DecidableEq

/-- The keys of the statements that a property names, in order. -/
def Property.keys {Sig : Signature} {K O : Type} : Property Sig K O → List K
  | .stmts ks => ks
  | .imp p q => p.keys ++ q.keys
  | .and p q => p.keys ++ q.keys
  | .keeping _ p => p.keys
  | .op _ p => p.keys

section Meaning
variable {Sig : Signature} {K O Q X Bx : Type} [Behavior Sig Bx]
variable [Models (Structure Sig Bx) X] [Operates Bx O] [Quantifies Bx Q]

/-- The meaning of a property: a set of behaviors, at the interpretation `i`.
`t` is the table of the statements. -/
def Property.sat (t : K → X) (i : Interpretation Sig Bx) : Property Sig K O → Set Bx
  | .stmts ks => {b | ∀ k ∈ ks, Models.satisfies (⟨i, b⟩ : Structure Sig Bx) (t k)}
  | .imp p q => {b | b ∈ p.sat t i → b ∈ q.sat t i}
  | .and p q => p.sat t i ∩ q.sat t i
  | .keeping same p => Behavior.keeping same (p.sat t i)
  | .op o p => Operates.apply o (p.sat t i)

end Meaning

/-! ## Judgments -/

deriving instance DecidableEq for Formula

/-- An atom of a judgment: a quantifier with a property. -/
structure Judgment.Atom (Sig : Signature) (K O Q : Type) where
  quantifier : Quantifier Q
  property : Property Sig K O
  deriving DecidableEq

/-- A judgment: a formula of quantifiers with properties. -/
abbrev Judgment (Sig : Signature) (K O Q : Type) := Formula (Judgment.Atom Sig K O Q)

namespace Judgment
variable {Sig : Signature} {K O Q X Bx : Type} [Behavior Sig Bx]
variable [Models (Structure Sig Bx) X] [Operates Bx O] [Quantifies Bx Q]

/-- The meaning of an atom at the interpretation `i`. -/
def Atom.holds (t : K → X) (i : Interpretation Sig Bx) (a : Atom Sig K O Q) : Prop :=
  a.quantifier.holds (a.property.sat t i)

/-- The meaning of a judgment at the interpretation `i`. `t` is the table of
the statements. -/
def holds (t : K → X) (i : Interpretation Sig Bx) (j : Judgment Sig K O Q) : Prop :=
  @satisfies_formula (Interpretation Sig Bx) (Atom Sig K O Q) ⟨fun i a => a.holds t i⟩ i j

/-- `q` of `p`, as a judgment. -/
abbrev is (q : Quantifier Q) (p : Property Sig K O) : Judgment Sig K O Q := .atom ⟨q, p⟩

@[simp] theorem holds_atom (t : K → X) (i : Interpretation Sig Bx) (a : Atom Sig K O Q) :
    holds t i (.atom a) ↔ a.holds t i := Iff.rfl

@[simp] theorem holds_tt (t : K → X) (i : Interpretation Sig Bx) :
    holds t i (.tt : Judgment Sig K O Q) ↔ True := Iff.rfl

@[simp] theorem holds_not (t : K → X) (i : Interpretation Sig Bx) (j : Judgment Sig K O Q) :
    holds t i (.not j) ↔ ¬ holds t i j := Iff.rfl

@[simp] theorem holds_and (t : K → X) (i : Interpretation Sig Bx) (j₁ j₂ : Judgment Sig K O Q) :
    holds t i (.and j₁ j₂) ↔ holds t i j₁ ∧ holds t i j₂ := Iff.rfl

@[simp] theorem holds_or (t : K → X) (i : Interpretation Sig Bx) (j₁ j₂ : Judgment Sig K O Q) :
    holds t i (.or j₁ j₂) ↔ holds t i j₁ ∨ holds t i j₂ := Iff.rfl

@[simp] theorem holds_implies (t : K → X) (i : Interpretation Sig Bx)
    (j₁ j₂ : Judgment Sig K O Q) :
    holds t i (.implies j₁ j₂) ↔ (holds t i j₁ → holds t i j₂) := Iff.rfl

/-- Two properties with the same behaviors give the same answer for each
quantifier. The meaning of an atom reads only the set of the behaviors. -/
theorem Atom.holds_congr (t : K → X) (i : Interpretation Sig Bx) (q : Quantifier Q)
    {p p' : Property Sig K O} (h : p.sat t i = p'.sat t i) :
    (⟨q, p⟩ : Atom Sig K O Q).holds t i ↔ (⟨q, p'⟩ : Atom Sig K O Q).holds t i := by
  simp only [Atom.holds, h]

/-- A monotone quantifier is true of a larger property. -/
theorem Atom.holds_mono (t : K → X) (i : Interpretation Sig Bx) {q : Quantifier Q}
    (mono : q.Monotone Bx) {p p' : Property Sig K O} (h : p.sat t i ⊆ p'.sat t i)
    (hp : (⟨q, p⟩ : Atom Sig K O Q).holds t i) : (⟨q, p'⟩ : Atom Sig K O Q).holds t i :=
  mono _ _ h hp

/-- The keys of the statements that the atoms of a formula name, in order. -/
def atomKeys {Sig : Signature} {K O Q : Type} : Formula (Judgment.Atom Sig K O Q) → List K
  | .atom a => a.property.keys
  | .tt => []
  | .not p => atomKeys p
  | .implies a b => atomKeys a ++ atomKeys b
  | .and a b => atomKeys a ++ atomKeys b
  | .or a b => atomKeys a ++ atomKeys b

/-- The keys of the statements that a judgment names, each one time, in the
order of the judgment. A report shows these statements with the judgment. -/
def keys {Sig : Signature} {K O Q : Type} [DecidableEq K] (j : Judgment Sig K O Q) : List K :=
  (atomKeys j).eraseDups

end Judgment

/-- `all` of an implication between statements, at each interpretation, is
entailment (`Entails`). -/
theorem Judgment.all_imp_iff_entails {Sig : Signature} {K X Bx : Type} [Behavior Sig Bx]
    [Scope Sig X] [Models (Structure Sig Bx) X] (t : K → X) (ps : List K) (r : K) :
    (∀ i : Interpretation Sig Bx,
      Judgment.holds (O := Empty) (Q := Empty) t i (.is .all (.imp (.stmts ps) (.stmts [r])))) ↔
      (ps.map t ⊢[Structure Sig Bx] t r) := by
  constructor
  · intro h ⟨i, b⟩ hps
    refine h i b (fun k hk => ?_) r (List.mem_singleton_self r)
    exact (List.forall_iff_forall_mem.mp hps) _ (List.mem_map_of_mem hk)
  · intro h i b hps k hk
    obtain rfl := List.mem_singleton.mp hk
    refine h ⟨i, b⟩ (List.forall_iff_forall_mem.mpr fun x hx => ?_)
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
    exact hps k' hk'

/-! ## Along a map of phenomena

A map `f : S.Hom S'` of phenomena, with a map of the keys, of the operators
and of the quantifiers, gives a property over `S'` from a property over `S`,
and a judgment from a judgment. The meaning stays: the lifted property has a
behavior exactly when the property has its restriction. -/

section Lift
variable {B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable {S S' : Signature} (f : S.Hom S')

/-- `P'` is the set of the behaviors whose restriction is in `P`. -/
def Restrict.Preimage (P : Set (B S)) (P' : Set (B S')) : Prop :=
  ∀ b, b ∈ P' ↔ Restrict.restrict f b ∈ P

variable {f}

theorem Restrict.Preimage.imp {P Q : Set (B S)} {P' Q' : Set (B S')}
    (hP : Restrict.Preimage f P P') (hQ : Restrict.Preimage f Q Q') :
    Restrict.Preimage f {b | b ∈ P → b ∈ Q} {b | b ∈ P' → b ∈ Q'} :=
  fun b => imp_congr (hP b) (hQ b)

theorem Restrict.Preimage.inter {P Q : Set (B S)} {P' Q' : Set (B S')}
    (hP : Restrict.Preimage f P P') (hQ : Restrict.Preimage f Q Q') :
    Restrict.Preimage f (P ∩ Q) (P' ∩ Q') :=
  fun b => and_congr (hP b) (hQ b)

variable [Extend B]

/-- A hidden part along the map. The lower set of phenomena has each image of
the upper set. Each other phenomenon of it is new: it is not an image. -/
theorem Restrict.Preimage.keeping (hf : Function.Injective f.map) {P : Set (B S)}
    {P' : Set (B S')} (hP : Restrict.Preimage f P P') {X : PhenSet S} {X' : PhenSet S'}
    (lower : X.image f.map ⊆ X')
    (upper : X' ⊆ X.image f.map ∪ (Finset.univ \ Finset.univ.image f.map)) :
    Restrict.Preimage f (Behavior.keeping X P) (Behavior.keeping X' P') := by
  intro b
  constructor
  · rintro ⟨b', hb', hP'⟩
    exact ⟨Restrict.restrict f b',
      (Restrict.agree f X b b').mp (Behavior.agree_mono lower hb'), (hP b').mp hP'⟩
  · rintro ⟨b₀, hb₀, hP₀⟩
    refine ⟨Extend.extend f hf b₀ b, ?_, (hP _).mpr ?_⟩
    · exact (Behavior.equiv _).symm (Behavior.agree_mono upper
        (Extend.agree f hf ((Behavior.equiv _).symm hb₀) ((Behavior.equiv _).refl b)))
    · rw [Extend.restrict_extend]
      exact hP₀

/-- Each behavior is the restriction of some behavior. -/
theorem Restrict.restrict_surjective (hf : Function.Injective f.map) (b : B S) :
    ∃ b' : B S', Restrict.restrict f b' = b := by
  obtain ⟨base⟩ := Behavior.nonempty (Sig := S') (Bx := B S')
  exact ⟨Extend.extend f hf b base, Extend.restrict_extend f hf b base⟩

theorem Restrict.Preimage.all (hf : Function.Injective f.map) {P : Set (B S)}
    {P' : Set (B S')} (hP : Restrict.Preimage f P P') : (∀ b, b ∈ P') ↔ ∀ b, b ∈ P := by
  constructor
  · intro h b
    obtain ⟨b', rfl⟩ := Restrict.restrict_surjective (B := B) hf b
    exact (hP b').mp (h b')
  · exact fun h b' => (hP b').mpr (h _)

theorem Restrict.Preimage.some {P : Set (B S)} {P' : Set (B S')}
    (hf : Function.Injective f.map) (hP : Restrict.Preimage f P P') :
    (∃ b, b ∈ P') ↔ ∃ b, b ∈ P := by
  constructor
  · rintro ⟨b', hb'⟩
    exact ⟨_, (hP b').mp hb'⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b', rfl⟩ := Restrict.restrict_surjective (B := B) hf b
    exact ⟨b', (hP b').mpr hb⟩

end Lift

section LiftSyntax
variable {S S' : Signature} {K K' O O' Q Q' : Type}

/-- A property over `S`, as a property over `S'`. A hidden part keeps the
images of its phenomena: each new phenomenon is hidden. -/
def Property.lift (f : S.Hom S') (key : K → K') (op : O → O') :
    Property S K O → Property S' K' O'
  | .stmts ks => .stmts (ks.map key)
  | .imp p q => .imp (p.lift f key op) (q.lift f key op)
  | .and p q => .and (p.lift f key op) (q.lift f key op)
  | .keeping same p => .keeping (same.image f.map) (p.lift f key op)
  | .op o p => .op (op o) (p.lift f key op)

/-- A quantifier, with the map of the quantifiers of the behavior type. -/
def Quantifier.lift (quantifier : Q → Q') : Quantifier Q → Quantifier Q'
  | .all => .all
  | .some => .some
  | .other q => .other (quantifier q)

/-- An atom over `S`, as an atom over `S'`. -/
def Judgment.Atom.lift (f : S.Hom S') (key : K → K') (op : O → O') (quantifier : Q → Q')
    (a : Judgment.Atom S K O Q) : Judgment.Atom S' K' O' Q' :=
  ⟨a.quantifier.lift quantifier, a.property.lift f key op⟩

/-- A judgment over `S`, as a judgment over `S'`. -/
def Judgment.lift (f : S.Hom S') (key : K → K') (op : O → O') (quantifier : Q → Q')
    (j : Judgment S K O Q) : Judgment S' K' O' Q' :=
  j.map (Judgment.Atom.lift f key op quantifier)

end LiftSyntax

section LiftMeaning
variable {B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B] [Extend B]
variable {S S' : Signature} {K K' O O' Q Q' X X' : Type}
variable [Models (Structure S (B S)) X] [Models (Structure S' (B S')) X']
variable [Operates (B S) O] [Operates (B S') O'] [Quantifies (B S) Q] [Quantifies (B S') Q']
variable {f : S.Hom S'} {key : K → K'} {op : O → O'} {quantifier : Q → Q'}
variable {t : K → X} {t' : K' → X'}
variable {i : Interpretation S (B S)} {i' : Interpretation S' (B S')}

/-- The lifted property has a behavior exactly when the property has its
restriction. The conditions:

- `hf`: two phenomena have two images;
- `table`: the statement at the image of a key is true of a behavior exactly
  when the statement at the key is true of its restriction;
- `ops`: each operator and its image agree along the map. -/
theorem Property.sat_lift (hf : Function.Injective f.map)
    (table : ∀ k (b : B S'), Models.satisfies (⟨i', b⟩ : Structure S' (B S')) (t' (key k)) ↔
      Models.satisfies (⟨i, Restrict.restrict f b⟩ : Structure S (B S)) (t k))
    (ops : ∀ (o : O) (P : Set (B S)) (P' : Set (B S')), Restrict.Preimage f P P' →
      Restrict.Preimage f (Operates.apply o P) (Operates.apply (op o) P'))
    (p : Property S K O) :
    Restrict.Preimage f (p.sat t i) ((p.lift f key op).sat t' i') := by
  induction p with
  | stmts ks =>
    intro b
    constructor
    · intro h k hk
      exact (table k b).mp (h _ (List.mem_map_of_mem hk))
    · intro h k' hk'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hk'
      exact (table k b).mpr (h k hk)
  | imp p q ihp ihq => exact ihp.imp ihq
  | and p q ihp ihq => exact ihp.inter ihq
  | keeping same p ih =>
    exact ih.keeping hf (Finset.Subset.refl _) Finset.subset_union_left
  | op o p ih => exact ops o _ _ ih

/-- The lifted judgment is true at the lower interpretation exactly when the
judgment is true at the upper interpretation. The conditions are those of
`Property.sat_lift`, and:

- `quantifiers`: each quantifier and its image agree along the map. -/
theorem Judgment.holds_lift (hf : Function.Injective f.map)
    (table : ∀ k (b : B S'), Models.satisfies (⟨i', b⟩ : Structure S' (B S')) (t' (key k)) ↔
      Models.satisfies (⟨i, Restrict.restrict f b⟩ : Structure S (B S)) (t k))
    (ops : ∀ (o : O) (P : Set (B S)) (P' : Set (B S')), Restrict.Preimage f P P' →
      Restrict.Preimage f (Operates.apply o P) (Operates.apply (op o) P'))
    (quantifiers : ∀ (q : Q) (P : Set (B S)) (P' : Set (B S')), Restrict.Preimage f P P' →
      (Quantifies.holds (quantifier q) P' ↔ Quantifies.holds q P))
    (j : Judgment S K O Q) :
    (j.lift f key op quantifier).holds t' i' ↔ j.holds t i := by
  induction j with
  | atom a =>
    obtain ⟨q, p⟩ := a
    have hp := Property.sat_lift (t := t) (t' := t') (i := i) (i' := i') hf table ops p
    cases q with
    | all => exact hp.all hf
    | some => exact hp.some hf
    | other q => exact quantifiers q _ _ hp
  | tt => exact Iff.rfl
  | not p ih => exact not_congr ih
  | implies p q ihp ihq => exact imp_congr ihp ihq
  | and p q ihp ihq => exact and_congr ihp ihq
  | or p q ihp ihq => exact or_congr ihp ihq

end LiftMeaning
