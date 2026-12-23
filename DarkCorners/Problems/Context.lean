import DarkCorners.Core
import DarkCorners.Problems.ContextDiagram

/-! # Contexts

A context is what a problem is about: the domains with their phenomena and
interfaces (`ContextDiagram`), and a table of statements. -/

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
