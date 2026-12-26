import DarkCorners.Trace.Basic
import DarkCorners.Problems.Context

/-!
# Statements with a ghost

A ghost is a value that is not in the trace, but that the trace determines: how
many times an event has happened, or how long a value has not changed. A
`GStep` gives its value at the first instant, and its value at each next
instant from two states and its value now. So each trace has one history of
the ghost (`ghist`).

`Temporal Sig` is a statement about traces that hides the type of its ghost:
statements with different ghosts can be in one table. Make one with

- `Temporal.ghosted st body`: `body` is a formula that reads the ghost of `st`;
- `Temporal.ofLtl φ`: `φ` is a formula with no ghost.

A ghost is not a phenomenon. It is in no signature and in no scope. The
phenomena that its update reads are in the scope of the statement.

Two statements share a ghost if they use the same `GStep`: the trace determines
its value, so it has the same value in the two. `a.prod b` has the ghosts of `a`
and of `b`. Its scope is the two scopes, so make a `GStep` for each ghost that
a statement can need without the others, and give each statement the product of
those that it reads.
-/

open DarkCorners (IR)

section
variable {Sig : Signature} {G : Type}

/-- The update of a ghost.

- `init` is the ghost at the first instant.
- `next g s s'` is the ghost at the next instant, if it is `g` now, and `s` and
  `s'` are the state now and the next state.
- `scope`, `depends` and `term` are as for an action. The term has the first
  value and the update.

Use `gstep%` (`DarkCorners.Trace.Elab`) to make one. -/
structure GStep (Sig : Signature) (G : Type) where
  init : G
  next : G → State Sig → State Sig → G
  scope : PhenSet Sig
  depends : ∀ (g : G) (s₁ s₁' s₂ s₂' : State Sig),
    (∀ p ∈ scope, s₁ p = s₂ p) → (∀ p ∈ scope, s₁' p = s₂' p) →
    next g s₁ s₁' = next g s₂ s₂'
  term : (Sig.Phenomenon → String) → IR

/-- The ghost at each instant of a trace. -/
def ghist (st : GStep Sig G) (t : Trace Sig) : Nat → G
  | 0 => st.init
  | n + 1 => st.next (ghist st t n) (t n) (t (n + 1))

theorem ghist_zero (st : GStep Sig G) (t : Trace Sig) : ghist st t 0 = st.init :=
  rfl

theorem ghist_succ (st : GStep Sig G) (t : Trace Sig) (n : Nat) :
    ghist st t (n + 1) = st.next (ghist st t n) (t n) (t (n + 1)) :=
  rfl

/-- Traces that agree on what the update reads have the same history. -/
theorem ghist_agree (st : GStep Sig G) {t t' : Trace Sig} (ag : Trace.agree st.scope t t') :
    ghist st t = ghist st t' := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ghist_succ, ghist_succ, ih]
    exact st.depends _ _ _ _ _ (ag n) (ag (n + 1))

/-- The name of the ghost in a term. No phenomenon and no variable has it. -/
def DarkCorners.ghostName : String := "$ghosts"

/-- Give the ghost of a term the name `path`: `$ghosts.x` becomes `path.x`. -/
partial def DarkCorners.IR.renameGhost (path : String) : IR → IR
  | .var x =>
    if x == ghostName || x.startsWith (ghostName ++ ".") then
      .var (path ++ (x.drop ghostName.length).toString)
    else .var x
  | .primed x => .primed x
  | .lit t => .lit t
  | .app op args => .app op (args.map (IR.renameGhost path))

/-- The term of the product of two updates. For a reader, the parts are the two
fields of one ghost. For a tool, each part keeps its own term, so that a tool can
see the same part in two products. -/
def DarkCorners.IR.prodGhost : IR → IR → IR
  | .app "ghost" [i₁, n₁, f₁], .app "ghost" [i₂, n₂, f₂] =>
    .app "ghost" [.app "mk" [i₁, i₂],
      .app "mk" [n₁.renameGhost (ghostName ++ ".fst"), n₂.renameGhost (ghostName ++ ".snd")],
      .app "prod" [f₁, f₂]]
  | a, b =>
    .app "ghost" [.lit "?", .app "mk" [a, b],
      .app "unknown" [.lit "a part was not made with gstep%"]]

section
variable {H : Type}

/-- The two ghosts together. Each one has its own update, which does not read
the other. -/
def GStep.prod (a : GStep Sig G) (b : GStep Sig H) : GStep Sig (G × H) where
  init := (a.init, b.init)
  next := fun g s s' => (a.next g.1 s s', b.next g.2 s s')
  scope := a.scope ∪ b.scope
  depends := fun g s₁ s₁' s₂ s₂' h h' =>
    Prod.ext
      (a.depends g.1 s₁ s₁' s₂ s₂' (fun p hp => h p (Finset.mem_union_left _ hp))
        (fun p hp => h' p (Finset.mem_union_left _ hp)))
      (b.depends g.2 s₁ s₁' s₂ s₂' (fun p hp => h p (Finset.mem_union_right _ hp))
        (fun p hp => h' p (Finset.mem_union_right _ hp)))
  term := fun name => (a.term name).prodGhost (b.term name)

theorem GStep.prod_init (a : GStep Sig G) (b : GStep Sig H) :
    (a.prod b).init = (a.init, b.init) :=
  rfl

theorem GStep.prod_next (a : GStep Sig G) (b : GStep Sig H) (g : G × H) (s s' : State Sig) :
    (a.prod b).next g s s' = (a.next g.1 s s', b.next g.2 s s') :=
  rfl

/-- The history of a product is the two histories. So a ghost has the same value
in each product that it is in. -/
theorem ghist_prod (a : GStep Sig G) (b : GStep Sig H) (t : Trace Sig) (n : Nat) :
    ghist (a.prod b) t n = (ghist a t n, ghist b t n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ghist_succ, ih]; rfl

end

/-- A statement about traces, with its scope. The type of its ghost, if it has
one, is not in its type. -/
structure Temporal (Sig : Signature) where
  holds : Trace Sig → Prop
  scope : PhenSet Sig
  depends : ∀ t t' : Trace Sig, Trace.agree scope t t' → (holds t ↔ holds t')
  term : (Sig.Phenomenon → String) → IR

instance : Scope Sig (Temporal Sig) where
  scope := Temporal.scope

instance : Models (Trace Sig) (Temporal Sig) where
  satisfies := fun t φ => φ.holds t

instance : DependsOnScope Sig (Trace Sig) (Temporal Sig) := ⟨Temporal.depends⟩

/-- The statement `body`, which reads the ghost of `st`. -/
def Temporal.ghosted (st : GStep Sig G) (body : Ltl Sig G) : Temporal Sig where
  holds := fun t => body.sat (ghist st t) t
  scope := st.scope ∪ body.scope
  depends := by
    intro t t' ag
    rw [ghist_agree st (Trace.agree_mono Finset.subset_union_left ag)]
    exact body.sat_depends _ t t' (Trace.agree_mono Finset.subset_union_right ag)
  term := fun name => .app "ghosted" [st.term name, body.term name]

/-- A statement with no ghost. -/
def Temporal.ofLtl (φ : Ltl Sig) : Temporal Sig where
  holds := fun t => t.satisfies φ
  scope := φ.scope
  depends := φ.depends
  term := fun name => φ.term name

/-- A statement that is a formula with no ghost: its text, then the formula. -/
def Stmt.ofLtl (text : String) (φ : Ltl Sig) : Stmt Sig (Temporal Sig) :=
  .formal text (.ofLtl φ)

theorem Temporal.ghosted_holds (st : GStep Sig G) (body : Ltl Sig G) (t : Trace Sig) :
    (Temporal.ghosted st body).holds t ↔ body.sat (ghist st t) t :=
  Iff.rfl

theorem Temporal.ofLtl_holds (φ : Ltl Sig) (t : Trace Sig) :
    (Temporal.ofLtl φ).holds t ↔ t.satisfies φ :=
  Iff.rfl

end

/-! ## Substitution of phenomena -/

section
variable {S S' : Signature} {G : Type}

/-- An update after substitution. It reads the images of the phenomena. -/
def GStep.subst (f : S.Hom S') (st : GStep S G) : GStep S' G where
  init := st.init
  next := fun g s s' => st.next g (s.restrict f) (s'.restrict f)
  scope := st.scope.image f.map
  depends := fun _ _ _ _ _ h h' =>
    st.depends _ _ _ _ _
      (fun p hp => congrArg (cast (f.denotation p)) (h _ (Finset.mem_image_of_mem _ hp)))
      (fun p hp => congrArg (cast (f.denotation p)) (h' _ (Finset.mem_image_of_mem _ hp)))
  term := fun name => st.term (name ∘ f.map)

theorem ghist_subst (f : S.Hom S') (st : GStep S G) (t : Trace S') :
    ghist (st.subst f) t = ghist st (t.restrict f) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ghist_succ, ghist_succ, ih]
    rfl

/-- A statement after substitution. -/
def Temporal.subst (f : S.Hom S') (φ : Temporal S) : Temporal S' where
  holds := fun t => φ.holds (t.restrict f)
  scope := φ.scope.image f.map
  depends := fun t t' ag => φ.depends _ _ ((Restrict.agree f φ.scope t t').mp ag)
  term := fun name => φ.term (name ∘ f.map)

/-- The substitution goes into the update and the body. -/
theorem Temporal.ghosted_subst (f : S.Hom S') (st : GStep S G) (body : Ltl S G) (t : Trace S') :
    ((Temporal.ghosted st body).subst f).holds t ↔
      (Temporal.ghosted (st.subst f) (body.subst f)).holds t := by
  rw [Temporal.ghosted_holds, ghist_subst, Ltl.subst_sat]
  rfl

instance : Subst Temporal Trace where
  subst := Temporal.subst
  scope := fun _ _ => rfl
  satisfies := fun _ _ _ => Iff.rfl

end
