module

public import DarkCorners.Core
public import DarkCorners.Problems.ContextDiagram

/-! # Contexts

A context is what a problem is about: the domains with their phenomena and
interfaces (`ContextDiagram`), and a table of statements. -/

@[expose] public section

open DarkCorners

section variable (Sig : Signature) (A : Type) [Scope Sig A]

/-- A statement: its text in natural language and its formula. A development
has its statements in a table (`DarkCorners.Table`). The key of a statement is
its identity and gives its name. A problem holds keys. -/
structure Stmt where
  text : String
  statement : Formula (Statement Sig A)

instance : Scope Sig (Stmt Sig A) where
  scope := fun s => Scope.scope s.statement

instance {B : Type} [Models B (Statement Sig A)] : Models B (Stmt Sig A) where
  satisfies := fun b s => Models.satisfies b s.statement

end

/-- A statement that is a formula: its text, then the formula. -/
def Stmt.formal {Sig : Signature} {A : Type} [Scope Sig A] (text : String) (φ : A) : Stmt Sig A :=
  ⟨text, .atom (.formal φ)⟩

/-- A statement that has no formula: its text, its name, where a person finds
what it means, and the phenomena that it is about. -/
def Stmt.informal {Sig : Signature} {A : Type} [Scope Sig A] (text name designation : String)
    (scope : PhenSet Sig) : Stmt Sig A :=
  ⟨text, .atom (.informal ⟨name, ⟨designation⟩, scope⟩)⟩

/-- Substitute phenomena in a statement: the same text, and each phenomenon
of the formula replaced by its image. -/
def Stmt.subst
  {Sig Sig' : Signature}
  {B F : Signature -> Type}
  [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
  (f : Sig.Hom Sig') (s : Stmt Sig (F Sig)): Stmt Sig' (F Sig') :=
  ⟨ s.text, s.statement.map (Statement.subst f) ⟩

/-- The scope after substitution is the image of the scope. -/
theorem Stmt.subst_scope
  {Sig Sig' : Signature}
  {B F : Signature -> Type}
  [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
  (f : Sig.Hom Sig') (s : Stmt Sig (F Sig)):
  (Scope.scope (s.subst f) : PhenSet Sig') = (Scope.scope s : PhenSet Sig).image f.map :=
  Formula.subst_scope f s.statement

/-- A context: a context diagram, a type of keys, and a table of statements
about the phenomena of the diagram. `F` is the formalism of the formulas, for
example `Ltl`.

A context is not a list of assumptions. The table has each statement that a
problem can use, also requirements and specifications. A problem assumes only
its `W`. -/
structure Context (F : Signature → Type) [∀ S, Scope S (F S)] where
  diagram : ContextDiagram
  /-- The keys of the statements. -/
  K : Type
  stmts : Table K (Stmt diagram.signature (F diagram.signature))
  [deceq : DecidableEq K]
  [keyName : KeyName K]

attribute [instance] Context.deceq Context.keyName

/-- The signature of a context: calculated from its domains. -/
abbrev Context.signature {F : Signature → Type} [∀ S, Scope S (F S)] (Γ : Context F) : Signature :=
  Γ.diagram.signature

section
variable {F : Signature → Type} [∀ S, Scope S (F S)]
variable (B : Signature → Type) [∀ S, Behavior S (B S)]

/-- An interpretation of the informal statements of a context. -/
abbrev Context.Interp (Γ : Context F) : Type :=
  Interpretation Γ.signature (B Γ.signature)

/-- An interpretation and a behavior: what makes the statements of a context
true or false. -/
abbrev Context.Model (Γ : Context F) : Type :=
  Structure Γ.signature (B Γ.signature)

variable {B}

/-- A model for each context: `m` for `Γ`, and some model for each other
context. -/
noncomputable def Context.Model.everywhere {Γ : Context F} (m : Γ.Model B) :
    ∀ Γ' : Context F, Γ'.Model B :=
  open Classical in
  Function.update
    (fun Γ' => ⟨fun _ => ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩,
      Classical.choice (Behavior.nonempty (Sig := Γ'.signature))⟩) Γ m

theorem Context.Model.everywhere_self {Γ : Context F} (m : Γ.Model B) :
    m.everywhere Γ = m :=
  open Classical in Function.update_self ..

end
