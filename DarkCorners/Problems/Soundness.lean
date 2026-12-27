module

public import DarkCorners.Core
public import DarkCorners.Problems.Development

/-!
# Soundness

A claim is true or false at an interpretation of the informal statements of
its context. A development can have more than one context, so the theorems are
about an interpretation `I Γ`, or a model `M Γ`, for each context `Γ`. They
agree along each link of the tree.

- `Development.solves`: if each obligation is true, the solution of the
  development solves its problem.
- `Development.refines`: if each obligation is true, the specifications of the
  open problems give the specification of the problem.
- `Development.holds_of_evidence`: where the trusted items are true, each
  obligation is true.
-/

@[expose] public section

open DarkCorners

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] {N : ConsistencyNotion F B}

/-- Lean can decide if a solution is in the scope of a problem. -/
def Solution.decideScope {Γ : Context F} (P : Problem Γ) (S : Solution Γ.K) :
    Decidable (S.ScopeOK P) :=
  inferInstance

namespace Development

/-- Lean can decide if each solution is in the scope of its open problem, and
if each rule accepts the solutions of its subproblems. -/
def decideScope : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) →
    (s : D.Solutions) → Decidable (D.ScopeOK s)
  | _, _, .leaf P _, s => Solution.decideScope P s
  | _, _, .apply r subs, s =>
    let _ := r.decideAccepts fun j => (subs j).solution (s j)
    let _ := @Nat.decidableForallFin _ _ fun j => (subs j).decideScope (s j)
    inferInstanceAs (Decidable (_ ∧ _))

instance {Γ : Context F} {P : Problem Γ} (D : Development N P) (s : D.Solutions) :
    Decidable (D.ScopeOK s) :=
  D.decideScope s

/-! ## Lists of the nodes and groups -/

section
variable {Y : Context F → Type}

/-- `q` is true for each element of the list of each node. -/
def Lists.All (q : ∀ Γ, Y Γ → Prop) :
    {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Lists Y → Prop
  | Γ, _, .leaf _ _, s => ∀ y ∈ (show List (Y Γ) from s), q Γ y
  | Γ, _, .apply r subs, s => (∀ y ∈ s.1, q Γ y) ∧
      ∀ j, (∀ y ∈ (s.2 j).1, q (r.link j).context y) ∧ Lists.All q (subs j) (s.2 j).2

omit [Restrict B] [∀ S, Models (B S) (F S)] in
theorem _root_.Link.all_of_groups {Γ : Context F} {cs : List (Context F)} (q : ∀ Γ, Y Γ → Prop)
    (l : Link B Γ) (s : List (Y l.context)) (g : Groups (fun Γ => List (Y Γ)) cs)
    (first : ∀ y ∈ l.pull s, q Γ y)
    (others : (l.groups (Z := fun Γ => List (Y Γ)) s g).All fun Γ s => ∀ y ∈ s, q Γ y) :
    (∀ y ∈ s, q l.context y) ∧ g.All fun Γ s => ∀ y ∈ s, q Γ y := by
  cases l with
  | same => exact ⟨first, others⟩
  | «to» => exact others

variable [∀ Γ, DecidableEq (Y Γ)]

/-- What is true for each group is true at each node. -/
theorem Lists.all_of_groups (q : ∀ Γ, Y Γ → Prop) {Γ : Context F} {P : Problem Γ}
    (D : Development N P) : ∀ s : D.Lists Y,
      (Lists.groups D s).All (fun Γ s => ∀ y ∈ s, q Γ y) → Lists.All q D s := by
  induction D with
  | leaf P _ => exact fun _ h => h.1
  | apply r subs ih =>
    intro s h
    refine ⟨fun y hy => h.1 y (Keys.mem_union_left _ hy), fun j => ?_⟩
    have := (r.link j).all_of_groups q _ _
      (fun y hy => h.1 y (Keys.mem_union_right _ (mem_unionOver (List.mem_finRange j) hy)))
      (Groups.all_flatMap h.2 j (List.mem_finRange j))
    exact ⟨fun y hy => this.1 y (Keys.mem_union_left _ hy),
      ih j _ ⟨fun y hy => this.1 y (Keys.mem_union_right _ hy), this.2⟩⟩

end

/-- If each link is `same`, the models agree along each link. -/
theorem agrees_of_one {Γ : Context F} {P : Problem Γ} (D : Development N P)
    (M : ∀ Γ : Context F, Γ.Model B) : D.otherContexts = [] → D.Agrees M := by
  induction D with
  | leaf P _ => exact fun _ => trivial
  | apply r subs ih =>
    intro h j
    have hj := List.flatMap_eq_nil_iff.mp h j (List.mem_finRange j)
    suffices ∀ (l : Link B _) (cs : List (Context F)), l.contexts cs = [] →
        (l.interp (M _).interpretation (M l.context).interpretation ∧
          l.behavior (M _).behavior (M l.context).behavior) ∧ cs = [] from
      ⟨(this _ _ hj).1, ih j (this _ _ hj).2⟩
    intro l cs hl
    cases l with
    | same => exact ⟨⟨rfl, rfl⟩, hl⟩
    | «to» => cases hl

/-- If models agree, their interpretations agree. -/
theorem Agrees.interps {Γ : Context F} {P : Problem Γ} {D : Development N P}
    {M : ∀ Γ : Context F, Γ.Model B} :
    D.Agrees M → D.InterpsAgree fun Γ => (M Γ).interpretation := by
  induction D with
  | leaf P _ => exact id
  | apply r subs ih => exact fun h j => ⟨(h j).1.1, ih j (h j).2⟩

/-! ## The theorems -/

/-- If the solutions are in scope and each obligation is true, the solution of
a development solves its problem. -/
theorem solves

  {Γ : Context F} {P : Problem Γ}
  (D : Development N P)
  (s : D.Solutions)
  (scope : D.ScopeOK s)
  (I : ∀ Γ : Context F, Γ.Interp B)
  (agree : D.InterpsAgree I)
  (holds : D.Holds I s):
  -- ---------------------------
  (D.solution s).SolvesAt N P (I Γ)

:= by induction D with
      | leaf P _ =>
        exact ⟨scope, (Claim.satisfies_adequate _ P s).mp (holds (.adequate P s) (by simp [Claim.ofLeaf])),
          holds (.consistent N P s) (by simp [Claim.ofLeaf])⟩
      | apply r subs ih =>
        exact r.solvesAt _ (fun j => I (r.link j).context) _ (fun j => (agree j).1) scope.1
          holds.1 (fun j => (holds.2 j).1)
          fun j => ih j (s j) (scope.2 j) (agree j).2 (holds.2 j).2

/-- If each obligation is true: the domain knowledge of the problem and the
introduced statements, with the specifications of the open problems, give the
specification of the problem. -/
theorem refines

  {Γ : Context F} {P : Problem Γ}
  (D : Development N P)
  (s : D.Solutions)
  (scope : D.ScopeOK s)
  (M : ∀ Γ : Context F, Γ.Model B)
  (agree : D.Agrees M)
  (holds : D.Holds (fun Γ => (M Γ).interpretation) s)
  (hW : _root_.Holds (M Γ) Γ.stmts P.W)
  (hI : D.introduced.Holds M)
  (hS : (D.specification s).Holds M) :
  -- ---------------------------
  _root_.Holds (M Γ) Γ.stmts (D.solution s).S

:= by
  replace hI := Lists.all_of_groups (fun Γ k => Models.satisfies (M Γ) (Γ.stmts k)) D _ hI
  replace hS := Lists.all_of_groups (fun Γ k => Models.satisfies (M Γ) (Γ.stmts k)) D _ hS
  induction D with
  | leaf P _ => exact hS
  | apply r subs ih =>
    have hG := (holds_union _ _ _ _).mpr ⟨hW, hI.1⟩
    have interps := fun j => (agree j).1.1
    have behaviors := fun j => (agree j).1.2
    have below := r.knows _ (fun j => M (r.link j).context) _ interps behaviors
      holds.1 (fun j => (holds.2 j).1) hG fun j => (hI.2 j).1
    exact r.refines _ (fun j => M (r.link j).context) _ interps behaviors scope.1
      holds.1 (fun j => (holds.2 j).1)
      (fun j => (subs j).solves (s j) (scope.2 j) _ (Agrees.interps (agree j).2) (holds.2 j).2)
      hG (fun j => (hI.2 j).1)
      fun j => ih j (s j) (scope.2 j) (agree j).2 (holds.2 j).2 (below j) (hI.2 j).2 (hS.2 j).2

variable (T : Context F → Type) [∀ Γ, DecidableEq (T Γ)] [∀ Γ : Context F, Models (Γ.Interp B) (T Γ)]
variable {J : ∀ Γ : Context F, Justification (Claim B Γ)}
variable [∀ Γ : Context F, Justifies (B := Γ.Interp B) (T Γ) (J Γ)]

/-- Where the trusted items are true, each obligation of a development is
true. -/
theorem holds_of_evidence

  {Γ : Context F} {P : Problem Γ}
  (D : Development N P)
  (s : D.Solutions)
  (e : D.Evidence J s)
  (I : ∀ Γ : Context F, Γ.Interp B)
  (trust : (D.trusted T s e).All fun Γ ts => ∀ t ∈ ts, Models.satisfies (I Γ) t):
  -- ---------------------------
  D.Holds I s

:= by
  replace trust := Lists.all_of_groups (fun Γ t => Models.satisfies (I Γ) t) D _ trust
  induction D with
  | leaf P _ => exact _root_.Evidence.sound (T _) e _ trust
  | apply r subs ih =>
    exact ⟨_root_.Evidence.sound (T _) e.1 _ trust.1, fun j =>
      ⟨_root_.Evidence.sound (T _) (e.2 j).1 _ (trust.2 j).1, ih j (s j) (e.2 j).2 (trust.2 j).2⟩⟩

end Development

end
