import DarkCorners.Problems.Basic

/-! # Groups

A development can have problems in more than one context. A key has a meaning
only in its context, so the sets of a development are in groups: one set for
each context (`Groups`). The groups are in the order of a list of contexts.
Two families of groups over the same list agree by position. -/

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)]

/-- A value of the type `Z Γ` for each context `Γ` of a list, in order. -/
def Groups (Z : Context F → Type) : List (Context F) → Type
  | [] => Unit
  | Γ :: cs => Z Γ × Groups Z cs

namespace Groups
variable {Z Z₁ Z₂ : Context F → Type} {Γ : Context F} {cs cs' : List (Context F)}

/-- No group. -/
def nil : Groups Z [] := ()

/-- A first group, and the other groups. -/
def cons (z : Z Γ) (g : Groups Z cs) : Groups Z (Γ :: cs) := (z, g)

/-- One group: all is in one context. -/
def one (z : Z Γ) : Groups Z [Γ] := cons z nil

/-- The first group. -/
def head (g : Groups Z (Γ :: cs)) : Z Γ := g.1

/-- The groups after the first. -/
def tail (g : Groups Z (Γ :: cs)) : Groups Z cs := g.2

/-- Each group, with its context. -/
def toList : {cs : List (Context F)} → Groups Z cs → List (Σ Γ, Z Γ)
  | [], _ => []
  | Γ :: _, g => ⟨Γ, g.1⟩ :: toList g.2

/-- Change each group. -/
def map (f : ∀ Γ, Z Γ → Z₁ Γ) : {cs : List (Context F)} → Groups Z cs → Groups Z₁ cs
  | [], _ => ()
  | Γ :: _, g => (f Γ g.1, map f g.2)

/-- Combine the groups at the same position. -/
def map₂ (f : ∀ Γ, Z₁ Γ → Z₂ Γ → Z Γ) :
    {cs : List (Context F)} → Groups Z₁ cs → Groups Z₂ cs → Groups Z cs
  | [], _, _ => ()
  | Γ :: _, g, h => (f Γ g.1 h.1, map₂ f g.2 h.2)

def append : {cs : List (Context F)} → Groups Z cs → Groups Z cs' → Groups Z (cs ++ cs')
  | [], _, h => h
  | _ :: _, g, h => (g.1, append g.2 h)

/-- The groups of each element of a list, in the order of the list. -/
def flatMap {ι : Type} {f : ι → List (Context F)} (g : ∀ j, Groups Z (f j)) :
    (l : List ι) → Groups Z (l.flatMap f)
  | [] => ()
  | j :: l => append (g j) (flatMap g l)

/-- `q` is true for each group. -/
def All (q : ∀ Γ, Z Γ → Prop) : {cs : List (Context F)} → Groups Z cs → Prop
  | [], _ => True
  | Γ :: _, g => q Γ g.1 ∧ All q g.2

/-- Lean can decide `All` if it can decide `q`. -/
def decideAll {q : ∀ Γ, Z Γ → Prop} [∀ Γ z, Decidable (q Γ z)] :
    {cs : List (Context F)} → (g : Groups Z cs) → Decidable (g.All q)
  | [], _ => .isTrue trivial
  | Γ :: _, g =>
    let _ := decideAll (q := q) g.2
    inferInstanceAs (Decidable (q Γ g.1 ∧ All q g.2))

instance {q : ∀ Γ, Z Γ → Prop} [∀ Γ z, Decidable (q Γ z)] (g : Groups Z cs) :
    Decidable (g.All q) :=
  g.decideAll

/-- With no context there is no group. -/
theorem all_of_nil {q : ∀ Γ, Z Γ → Prop} (h : cs = []) (g : Groups Z cs) : g.All q := by
  subst h; exact trivial

/-- With one context, `All` is about the first group only. -/
theorem all_of_head {q : ∀ Γ, Z Γ → Prop} (h : cs = []) (g : Groups Z (Γ :: cs))
    (first : q Γ g.head) : g.All q :=
  ⟨first, all_of_nil h g.tail⟩

theorem all_append {q : ∀ Γ, Z Γ → Prop} : {cs : List (Context F)} → {g : Groups Z cs} →
    {h : Groups Z cs'} → (append g h).All q → g.All q ∧ h.All q
  | [], _, _, a => ⟨trivial, a⟩
  | _ :: _, _, _, a => ⟨⟨a.1, (all_append a.2).1⟩, (all_append a.2).2⟩

theorem all_flatMap {ι : Type} {f : ι → List (Context F)} {g : ∀ j, Groups Z (f j)}
    {q : ∀ Γ, Z Γ → Prop} : {l : List ι} → (flatMap g l).All q → ∀ j ∈ l, (g j).All q
  | [], _, _, h => nomatch h
  | _ :: _, a, j, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact (all_append (h := flatMap g _) a).1
    · exact all_flatMap (all_append (g := g _) a).2 j h

theorem all_map {q : ∀ Γ, Z₁ Γ → Prop} {f : ∀ Γ, Z Γ → Z₁ Γ} : {cs : List (Context F)} →
    {g : Groups Z cs} → (g.map f).All q ↔ g.All fun Γ z => q Γ (f Γ z)
  | [], _ => Iff.rfl
  | _ :: _, _ => and_congr Iff.rfl all_map

/-- `All` for two predicates gives `All` for a predicate that follows from
the two. -/
theorem All.and {q₁ q₂ q : ∀ Γ, Z Γ → Prop} (h : ∀ Γ z, q₁ Γ z → q₂ Γ z → q Γ z) :
    {cs : List (Context F)} → {g : Groups Z cs} → g.All q₁ → g.All q₂ → g.All q
  | [], _, _, _ => trivial
  | _ :: _, _, a, b => ⟨h _ _ a.1 b.1, All.and h a.2 b.2⟩

/-- From the second group and the combination at each position, the first
group. -/
theorem All.of_map₂ {q₁ : ∀ Γ, Z₁ Γ → Prop} {q₂ : ∀ Γ, Z₂ Γ → Prop} {q : ∀ Γ, Z Γ → Prop}
    {f : ∀ Γ, Z₁ Γ → Z₂ Γ → Z Γ} (h : ∀ Γ x y, q₂ Γ y → q Γ (f Γ x y) → q₁ Γ x) :
    {cs : List (Context F)} → {x : Groups Z₁ cs} → {y : Groups Z₂ cs} →
      y.All q₂ → (Groups.map₂ f x y).All q → x.All q₁
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, a, b => ⟨h _ _ _ a.1 b.1, All.of_map₂ h a.2 b.2⟩

/-- `All` is about each group of the list of the groups. -/
theorem all_iff_toList {q : ∀ Γ, Z Γ → Prop} : {cs : List (Context F)} → {g : Groups Z cs} →
    g.All q ↔ ∀ z ∈ g.toList, q z.1 z.2
  | [], _ => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | _ :: _, _ => by
    simp only [All, toList, List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl all_iff_toList

variable {B : Signature → Type} [∀ S, Behavior S (B S)] [∀ S, Models (B S) (F S)]

/-- Each statement of each group is true in the model of its context. -/
def Holds (M : ∀ Γ : Context F, Γ.Model B) (g : Groups (fun Γ => Finset Γ.K) cs) : Prop :=
  g.All fun Γ ks => _root_.Holds (M Γ) Γ.stmts ks

/-- Two groups, and the first one is empty: the statements of the second one
are true in the model of its context. -/
theorem Holds.second {Γ Γ' : Context F} {M : ∀ Γ : Context F, Γ.Model B} {ks : Finset Γ'.K}
    (h : _root_.Holds (M Γ') Γ'.stmts ks) :
    (Groups.cons (Γ := Γ) (∅ : Finset Γ.K) (.one ks)).Holds M :=
  ⟨(holds_empty _ _).mpr trivial, h, trivial⟩

end Groups

end
