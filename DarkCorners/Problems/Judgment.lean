import DarkCorners.Core.Judgment
import DarkCorners.Problems.Refinement

/-!
# Judgments about problems

The claims about a problem and a solution, as judgments
(`DarkCorners.Core.Judgment`). Each judgment has the meaning of a definition
of `DarkCorners.Problems.Basic`: a theorem of this file says so.

| Judgment | Meaning |
|---|---|
| `Judgment.adequate P S` | `S.AdequateAt P` |
| `Judgment.reading a b` | `a` and `b` are true in the same behaviors |
| `Judgment.satisfiable P S` | `S.ConsistentAt P` |
| `Judgment.specFeasible P S` | `S.SpecFeasibleAt P`, for each behavior of `W` |
| `Judgment.conservative P S` | `S.ConservativeAt P`, for each behavior of `W` |
| `Judgment.envFeasible P S` | `S.EnvFeasibleAt P`, for each behavior of `W` |
| `Judgment.relativelyConsistent P S` | `S.RelativelyConsistentAt P` |

A judgment of a context lifts along a refinement of the context
(`Context.Refinement.liftJudgment`), and the meaning stays
(`Context.Refinement.holds_liftJudgment`).
-/

open DarkCorners

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)]
variable [∀ S, Models (B S) (F S)]
variable {Γ : Context F} {O Q : Type}

/-- The judgments of a context: the keys are the keys of its statements. -/
abbrev Context.Judgment (Γ : Context F) (O Q : Type) : Type :=
  _root_.Judgment Γ.signature Γ.K O Q

/-- The meaning of a judgment of a context, at the interpretation `i`. -/
abbrev Context.holds (Γ : Context F) [Operates (B Γ.signature) O] [Quantifies (B Γ.signature) Q]
    (i : Γ.Interp B) (j : Γ.Judgment O Q) : Prop :=
  Judgment.holds Γ.stmts i j

variable [Operates (B Γ.signature) O] [Quantifies (B Γ.signature) Q]

/-- The statements `ks` are true of a behavior exactly when the behavior is
in the property `stmts ks`. -/
theorem Property.mem_sat_stmts (i : Γ.Interp B) (ks : List Γ.K) (b : B Γ.signature) :
    b ∈ (Property.stmts ks : Property Γ.signature Γ.K O).sat Γ.stmts i ↔
      Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts ks :=
  Iff.rfl

namespace Judgment

/-- In each behavior, `W` and `S` give `R`. -/
def adequate (P : Problem Γ) (S : Solution Γ.K) : Γ.Judgment O Q :=
  .is .all (.imp (.stmts P.W) (.imp (.stmts S.S) (.stmts P.R)))

/-- The statements `a` and `b` are true in the same behaviors. -/
def reading (a b : Γ.K) : Γ.Judgment O Q :=
  .is .all (.and (.imp (.stmts [a]) (.stmts [b])) (.imp (.stmts [b]) (.stmts [a])))

/-- Some behavior satisfies `W` and `S`. -/
def satisfiable (P : Problem Γ) (S : Solution Γ.K) : Γ.Judgment O Q :=
  .is .some (.stmts (P.W ∪ S.S))

/-- The machine can satisfy `S`: for each behavior of `W`, some behavior
satisfies `S` and has the same visible behavior of the environment. -/
def specFeasible (P : Problem Γ) (S : Solution Γ.K) : Γ.Judgment O Q :=
  .is .all (.imp (.stmts P.W) (.keeping P.envVisible (.stmts S.S)))

/-- `S` excludes no behavior of the environment: for each behavior of `W`,
some behavior satisfies `W` and `S` and has the same behavior of the
environment. -/
def conservative (P : Problem Γ) (S : Solution Γ.K) : Γ.Judgment O Q :=
  .is .all (.imp (.stmts P.W) (.keeping P.envControlled (.stmts (P.W ∪ S.S))))

/-- The machine cannot make `W` false: for each behavior of `S` that has the
visible behavior of the environment of some behavior of `W`, the hidden part
of the environment can satisfy `W`. -/
def envFeasible (P : Problem Γ) (S : Solution Γ.K) : Γ.Judgment O Q :=
  .is .all (.imp (.keeping P.envVisible (.stmts P.W))
    (.imp (.stmts S.S) (.keeping P.notEnvHidden (.stmts P.W))))

/-- Relative consistency: the machine can satisfy `S`, and it cannot make `W`
false. -/
def relativelyConsistent (P : Problem Γ) (S : Solution Γ.K) : Γ.Judgment O Q :=
  .and (specFeasible P S) (envFeasible P S)

variable (i : Γ.Interp B) (P : Problem Γ) (S : Solution Γ.K)

theorem holds_adequate :
    Γ.holds i (adequate (O := O) (Q := Q) P S) ↔ S.AdequateAt P i :=
  ⟨fun h r hr b hb => h b (fun k hk => hb k (Keys.mem_union_left _ hk))
      (fun k hk => hb k (Keys.mem_union_right _ hk)) r hr,
    fun h b hW hS r hr => h r hr b ((holds_union _ _ _ _).mpr ⟨hW, hS⟩)⟩

theorem holds_reading (a b : Γ.K) :
    Γ.holds i (reading (O := O) (Q := Q) a b) ↔
      ∀ t : B Γ.signature, Models.satisfies (⟨i, t⟩ : Γ.Model B) (Γ.stmts a) ↔
        Models.satisfies (⟨i, t⟩ : Γ.Model B) (Γ.stmts b) := by
  constructor
  · intro h t
    exact ⟨fun ha => (h t).1 (fun k hk => by rw [List.mem_singleton.mp hk]; exact ha) b
        (List.mem_singleton_self b),
      fun hb => (h t).2 (fun k hk => by rw [List.mem_singleton.mp hk]; exact hb) a
        (List.mem_singleton_self a)⟩
  · intro h t
    exact ⟨fun ha k hk => by
        rw [List.mem_singleton.mp hk]; exact (h t).mp (ha a (List.mem_singleton_self a)),
      fun hb k hk => by
        rw [List.mem_singleton.mp hk]; exact (h t).mpr (hb b (List.mem_singleton_self b))⟩

theorem holds_satisfiable :
    Γ.holds i (satisfiable (O := O) (Q := Q) P S) ↔ S.ConsistentAt P i :=
  Iff.rfl

theorem holds_specFeasible :
    Γ.holds i (specFeasible (O := O) (Q := Q) P S) ↔
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.SpecFeasibleAt P i b :=
  Iff.rfl

theorem holds_conservative :
    Γ.holds i (conservative (O := O) (Q := Q) P S) ↔
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.ConservativeAt P i b :=
  Iff.rfl

/-- The judgment has the hidden part in its condition: a behavior of `S`
with the visible behavior of the environment of some behavior of `W`. The
definition has the behavior of `W` first. The two are the same. -/
theorem holds_envFeasible :
    Γ.holds i (envFeasible (O := O) (Q := Q) P S) ↔
      ∀ b, Holds (⟨i, b⟩ : Γ.Model B) Γ.stmts P.W → S.EnvFeasibleAt P i b := by
  constructor
  · intro h b hW b' hb' hS
    exact h b' ⟨b, (Behavior.equiv _).symm hb', hW⟩ hS
  · rintro h b' ⟨b, hb, hW⟩ hS
    exact h b hW b' ((Behavior.equiv _).symm hb) hS

theorem holds_relativelyConsistent :
    Γ.holds i (relativelyConsistent (O := O) (Q := Q) P S) ↔ S.RelativelyConsistentAt P i := by
  refine (and_congr (holds_specFeasible i P S) (holds_envFeasible i P S)).trans ?_
  exact ⟨fun h b hW => ⟨h.1 b hW, h.2 b hW⟩, fun h => ⟨fun b hW => (h b hW).1, fun b hW => (h b hW).2⟩⟩

/-- A problem is not vacuous exactly when, at some interpretation, `W` does
not give `R`. -/
theorem nonVacuous_iff :
    P.NonVacuous (B := B Γ.signature) ↔
      ∃ i : Γ.Interp B, ¬ Γ.holds i
        (.is .all (.imp (.stmts P.W) (.stmts P.R)) : Γ.Judgment O Q) := by
  constructor
  · rintro ⟨⟨i, b⟩, hW, hR⟩
    exact ⟨i, fun h => hR (h b hW)⟩
  · rintro ⟨i, h⟩
    obtain ⟨b, hb⟩ := not_forall.mp h
    exact ⟨⟨i, b⟩, (Classical.not_imp.mp hb).1, (Classical.not_imp.mp hb).2⟩

end Judgment

end

/-! ## Along a refinement -/

section
variable {F B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]
variable {Γ₀ Γ₁ : Context F} {O O' Q Q' : Type}

/-- A judgment of `Γ₀`, as a judgment of `Γ₁`. `op` and `quantifier` are the
maps of the operators and of the quantifiers of the behavior type. -/
def Context.Refinement.liftJudgment (ρ : Context.Refinement Γ₀ Γ₁) (op : O → O')
    (quantifier : Q → Q') (j : Γ₀.Judgment O Q) : Γ₁.Judgment O' Q' :=
  j.lift ρ.hom ρ.key op quantifier

variable [Extend B]
variable [Operates (B Γ₀.signature) O] [Operates (B Γ₁.signature) O']
variable [Quantifies (B Γ₀.signature) Q] [Quantifies (B Γ₁.signature) Q']

/-- The lifted judgment is true at the lower interpretation exactly when the
judgment is true at the upper interpretation, if each operator and each
quantifier agrees with its image along the refinement. -/
theorem Context.Refinement.holds_liftJudgment (ρ : Context.Refinement Γ₀ Γ₁)
    {op : O → O'} {quantifier : Q → Q'}
    {i₀ : Γ₀.Interp B} {i₁ : Γ₁.Interp B} (along : Interpretation.Along ρ.hom i₀ i₁)
    (ops : ∀ (o : O) (P : Set (B Γ₀.signature)) (P' : Set (B Γ₁.signature)),
      Restrict.Preimage ρ.hom P P' →
      Restrict.Preimage ρ.hom (Operates.apply o P) (Operates.apply (op o) P'))
    (quantifiers : ∀ (q : Q) (P : Set (B Γ₀.signature)) (P' : Set (B Γ₁.signature)),
      Restrict.Preimage ρ.hom P P' →
      (Quantifies.holds (quantifier q) P' ↔ Quantifies.holds q P))
    (j : Γ₀.Judgment O Q) :
    Γ₁.holds i₁ (ρ.liftJudgment op quantifier j) ↔ Γ₀.holds i₀ j :=
  Judgment.holds_lift ρ.diagram.phenomenon_inj (fun k b => ρ.satisfies_lift along k b)
    ops quantifiers j

end

/-! ## The vocabulary of a behavior type

A behavior type gives operators and quantifiers for the judgments of each
context (`Vocabulary`). A claim of a development is a judgment with them
(`Context.Sentence`). The traces give the conditions of a game
(`DarkCorners.Trace.GameJudgment`). `Vocabulary.none` gives no operator and
no quantifier: the judgments have `all` and `some` only. -/

section
variable (F B : Signature → Type) [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [∀ S, Scope S (F S)] [Subst F B]

/-- The operators and the quantifiers of the behavior type `B`, for each
context, with their maps along a refinement. An operator and its image agree
along the refinement, and a quantifier and its image also. -/
class Vocabulary : Type 1 where
  /-- The names of the operators. -/
  Op : Context F → Type
  /-- The names of the quantifiers. -/
  Quant : Context F → Type
  [opEq : ∀ Γ, DecidableEq (Op Γ)]
  [quantEq : ∀ Γ, DecidableEq (Quant Γ)]
  [operates : ∀ Γ, Operates (B Γ.signature) (Op Γ)]
  [quantifies : ∀ Γ, Quantifies (B Γ.signature) (Quant Γ)]
  liftOp : ∀ {Γ₀ Γ₁ : Context F}, Context.Refinement Γ₀ Γ₁ → Op Γ₀ → Op Γ₁
  liftQuant : ∀ {Γ₀ Γ₁ : Context F}, Context.Refinement Γ₀ Γ₁ → Quant Γ₀ → Quant Γ₁
  liftOp_preimage : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) (o : Op Γ₀)
    (P : Set (B Γ₀.signature)) (P' : Set (B Γ₁.signature)), Restrict.Preimage ρ.hom P P' →
    Restrict.Preimage ρ.hom (Operates.apply o P) (Operates.apply (liftOp ρ o) P')
  liftQuant_holds : ∀ {Γ₀ Γ₁ : Context F} (ρ : Context.Refinement Γ₀ Γ₁) (q : Quant Γ₀)
    (P : Set (B Γ₀.signature)) (P' : Set (B Γ₁.signature)), Restrict.Preimage ρ.hom P P' →
    (Quantifies.holds (liftQuant ρ q) P' ↔ Quantifies.holds q P)

attribute [instance_reducible, instance]
  Vocabulary.opEq Vocabulary.quantEq Vocabulary.operates Vocabulary.quantifies

/-- No operator and no quantifier of the behavior type. -/
@[reducible] def Vocabulary.none : Vocabulary F B where
  Op := fun _ => Empty
  Quant := fun _ => Empty
  liftOp := fun _ => id
  liftQuant := fun _ => id
  liftOp_preimage := fun _ o => nomatch o
  liftQuant_holds := fun _ q => nomatch q

variable {F} [Vocabulary F B]

/-- The judgments of a context with the vocabulary of the behavior type `B`:
the sentences of the claims of a development. -/
abbrev Context.Sentence (Γ : Context F) : Type :=
  Γ.Judgment (Vocabulary.Op B Γ) (Vocabulary.Quant B Γ)

variable {B} {Γ₀ Γ₁ : Context F}

/-- A sentence of `Γ₀`, as a sentence of `Γ₁`. -/
def Context.Refinement.liftSentence (ρ : Context.Refinement Γ₀ Γ₁) (j : Γ₀.Sentence B) :
    Γ₁.Sentence B :=
  ρ.liftJudgment (Vocabulary.liftOp ρ) (Vocabulary.liftQuant ρ) j

/-- The lifted sentence is true at the lower interpretation exactly when the
sentence is true at the upper interpretation. -/
theorem Context.Refinement.holds_liftSentence [Extend B] (ρ : Context.Refinement Γ₀ Γ₁)
    {i₀ : Γ₀.Interp B} {i₁ : Γ₁.Interp B} (along : Interpretation.Along ρ.hom i₀ i₁)
    (j : Γ₀.Sentence B) : Γ₁.holds i₁ (ρ.liftSentence j) ↔ Γ₀.holds i₀ j :=
  ρ.holds_liftJudgment along (Vocabulary.liftOp_preimage ρ) (Vocabulary.liftQuant_holds ρ) j

end
