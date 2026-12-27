module

public import DarkCorners.Problems.Consistency

/-!
# Claims

A claim is what a rule of a development asks for, and what evidence is for.
It is a sentence (`Context.Sentence`) with a label.

- The **sentence** is a judgment about the behaviors of the context. It
  fixes the meaning of the claim (`Claim.holdsAt`).
- The **label** is for a report: the name of the kind of the claim, the
  problem that it is about, and for some claims the statements that it is
  about. The label has no meaning.

A claim is data: Lean can decide if two claims are the same. Evidence can
trust a claim, and the trusted items of a development are a list.

The library gives three claims, for each notion:

- `Claim.adequate P S`: in each behavior, `W` and `S` give `R`;
- `Claim.consistent N P S`: the check of the notion `N`;
- `Claim.reading P informal read`: the two statements are true in the same
  behaviors.

A rule can make other claims: see `Narrowing`.

No function of the library asks what a claim is. A report shows each claim in
the same way: its label, its sentence, and the statements that the sentence
names (`Claim.keys`).
-/

@[expose] public section

open DarkCorners

section
variable {F : Signature → Type} (B : Signature → Type) [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B] [Vocabulary F B]

/-- A claim of a development: a sentence with a label. See the header of
this file. -/
structure Claim (Γ : Context F) where
  /-- The name of the kind of the claim, for a report. -/
  kind : String
  /-- The problem that the claim is about, for a report. -/
  problem : Problem Γ
  /-- The statements that the claim is about, if it is not about the whole
  problem. A report shows their names after the name of the problem. -/
  subject : List Γ.K := []
  /-- The sentence: the meaning of the claim. -/
  sentence : Γ.Sentence B
  deriving DecidableEq

end

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B] [Vocabulary F B]
variable {Γ : Context F}

/-- The statement is one informal statement: a sentence with no formula. -/
def Stmt.is_informal_statement {A : Type} {Sig : Signature} (s : Stmt Sig A) : Bool :=
  match s.statement with
  | .atom (.informal _) => true
  | _ => false

namespace Claim

/-- In each behavior, `W` and `S` give `R`. -/
def adequate (P : Problem Γ) (S : Solution Γ.K) : Claim B Γ where
  kind := "adequate"
  problem := P
  sentence := Judgment.adequate P S

/-- The check of the notion `N` for `P` and `S`. -/
def consistent (N : ConsistencyNotion F B) (P : Problem Γ) (S : Solution Γ.K) : Claim B Γ where
  kind := N.name
  problem := P
  sentence := N.check P S

/-- `read` is a reading of the statement `informal` of the problem `P`: the
two are true in the same behaviors. The rule `formalize` makes a reading only
of an informal statement, and only if the reading reads no phenomenon outside
the scope of that statement (`Rule.CanRead`). -/
def reading (P : Problem Γ) (informal read : Γ.K) : Claim B Γ where
  kind := "reading"
  problem := P
  subject := [informal, read]
  sentence := Judgment.reading informal read

/-- The statements that the sentence of the claim names. A report shows them
with the claim. -/
def keys (c : Claim B Γ) : List Γ.K :=
  Judgment.keys c.sentence

/-- The meaning of a claim at the interpretation `i`: the meaning of its
sentence. -/
def holdsAt (i : Γ.Interp B) (c : Claim B Γ) : Prop :=
  Γ.holds i c.sentence

instance : Models (Γ.Interp B) (Claim B Γ) where
  satisfies := Claim.holdsAt

theorem satisfies_adequate (i : Γ.Interp B) (P : Problem Γ) (S : Solution Γ.K) :
    Models.satisfies i (adequate (B := B) P S) ↔ S.AdequateAt P i :=
  Judgment.holds_adequate i P S

theorem satisfies_consistent (N : ConsistencyNotion F B) (i : Γ.Interp B) (P : Problem Γ)
    (S : Solution Γ.K) : Models.satisfies i (consistent N P S) ↔ N.checkAt P S i :=
  Iff.rfl

theorem satisfies_reading (i : Γ.Interp B) (P : Problem Γ) (informal read : Γ.K) :
    Models.satisfies i (reading (B := B) P informal read) ↔
      ∀ b : B Γ.signature, Models.satisfies (⟨i, b⟩ : Γ.Model B) (Γ.stmts informal) ↔
        Models.satisfies (⟨i, b⟩ : Γ.Model B) (Γ.stmts read) :=
  Judgment.holds_reading i informal read

end Claim


end
