import Mathlib.Data.FinEnum
import DarkCorners.Evidence.Implementation

/-!
# Completed developments

A `CompletedDevelopment` has all that a person needs for a review:

- `development`: the tree of problems and rules for `result`;
- `solutions`: a solution for each open problem of the tree;
- `evidence`: evidence for each obligation;
- `implementations`: `M, P ⊢ S`, for parts of the specifications of the open
  problems;
- `platformScope`: the platform statements `M` and the statements that the
  rules introduce about the machine do not read what the environment hides;
- `consistent`: a model that shows that the end-to-end claim is not empty.

A person must accept these sets. They are definitions. All but `result.W` are
in groups, one for each context of the development (`Groups`):

| A person must accept | Definition |
|---|---|
| the domain knowledge | `result.W` |
| what the rules say about parts of the machine | `inside` |
| what the rules assume about the environment | `assumed` |
| the platform statements | `platform` |
| the part of the specifications that no implementation gives | `unimplemented` |
| the items that the evidence trusts | `trusted` |
| the result of the tool of each implementation | `toolResults` |

The theorems are the results:

| Theorem | What it says |
|---|---|
| `solves` | where the trusted items are true, the solution solves the result, for the consistency notion of the development |
| `sound` | in models that agree and that satisfy the trusted items, the tool results and the platform: `W`, the introduced statements and the part of the specifications that is not implemented give `R` |
| `sound_one` | the same for a development in one context, with one model |

The trusted items are true or false at an interpretation. `consistent` does
not speak about them.
-/

open DarkCorners

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] {Γ : Context F}

/-- Each statement of each group is about the machine side: it reads no
phenomenon that the environment controls and hides. It can read a phenomenon
that the machine hides. `machines` has the machine in each context. -/
def OnMachineSide {cs : List (Context F)} (machines : Groups (fun Γ => Finset Γ.diagram.Dom) cs)
    (statements : Groups (fun Γ => Finset Γ.K) cs) : Prop :=
  (Groups.map₂ (Z := fun Γ : Context F => Finset Γ.diagram.Dom × Finset Γ.K)
      (fun _ m ks => (m, ks)) machines statements).All fun Γ g =>
    ∀ k ∈ g.2, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
      Γ.diagram.classOf g.1 p ∈ machineReads

instance {cs : List (Context F)} (machines : Groups (fun Γ => Finset Γ.diagram.Dom) cs)
    (statements : Groups (fun Γ => Finset Γ.K) cs) :
    Decidable (OnMachineSide machines statements) := by
  unfold OnMachineSide; infer_instance

/-- A development of `result` with its solutions, its evidence, and the
implementations of its specification. `N` is the consistency notion of the
development. `T Γ` is the type of the items that the evidence trusts in the
context `Γ`. -/
structure CompletedDevelopment {B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B]
    [∀ S, Models (B S) (F S)] [Subst F B] (N : ConsistencyNotion F B)
    (T : Context F → Type) [∀ Γ, DecidableEq (T Γ)] [∀ Γ : Context F, Models (Γ.Interp B) (T Γ)]
    (J : ∀ Γ : Context F, Justification (Claim N Γ))
    [∀ Γ : Context F, Justifies (B := Γ.Interp B) (T Γ) (J Γ)]
    (C : Type → Type) [Certificate C]
    (result : Problem Γ) where
  /-- The tree of problems and rules. -/
  development : Development N result
  /-- A solution for each open problem. -/
  solutions : development.Solutions
  /-- Each solution is in the scope of its problem. -/
  scope : development.ScopeOK solutions := by decide
  /-- Evidence for each obligation. -/
  evidence : development.Evidence J solutions
  /-- `M, P ⊢ S`, each for a part of the specifications of the open problems.
  The implementations of each context are at the position of the context. -/
  implementations : Groups (fun Γ => List (Implementation Γ C)) development.contexts
  /-- Each platform statement, and each statement that a rule introduces, is
  about the machine side. Lean can decide it. The check does not apply to an
  introduced statement that is about the environment (`Development.assumed`):
  its rule has an obligation that it excludes no behavior of the
  environment. -/
  platformScope : OnMachineSide development.machines
    (.map₂ (fun _ platform introduced => platform ∪ introduced)
      (implementations.map fun _ => Implementation.platforms) development.inside) := by decide
  /-- The end-to-end claim is not empty: models that agree satisfy the result
  of each tool, the domain knowledge, the introduced statements, the platform,
  and the part of the specifications that is not implemented. -/
  consistent : ∃ M : ∀ Γ : Context F, Γ.Model B, development.Agrees M ∧
    (implementations.All fun Γ Is => ∀ I ∈ Is, Models.satisfies (M Γ) I.result) ∧
      Holds (M Γ) Γ.stmts result.W ∧
        development.introduced.Holds M ∧
          (implementations.map fun _ => Implementation.platforms).Holds M ∧
            (Groups.map₂ (Z := fun Γ : Context F => Finset Γ.K)
              (fun _ all given => all \ given) (development.specification solutions)
              (implementations.map fun _ => Implementation.specifications)).Holds M

namespace CompletedDevelopment

variable {B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (F S)]
variable [Subst F B] {N : ConsistencyNotion F B}
variable {T : Context F → Type} [∀ Γ, DecidableEq (T Γ)] [∀ Γ : Context F, Models (Γ.Interp B) (T Γ)]
variable {J : ∀ Γ : Context F, Justification (Claim N Γ)}
variable [∀ Γ : Context F, Justifies (B := Γ.Interp B) (T Γ) (J Γ)]
variable {C : Type → Type} [Certificate C]
variable {result : Problem Γ}

/-- The solution of `result`. -/
def solution (X : CompletedDevelopment N T J C result) : Solution Γ.K :=
  X.development.solution X.solutions

/-- The contexts of the development. The first is the context of `result`. -/
abbrev contexts (X : CompletedDevelopment N T J C result) : List (Context F) :=
  X.development.contexts

/-- The items that the evidence trusts. -/
def trusted (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset (T Γ)) X.contexts :=
  X.development.trusted T X.solutions X.evidence

/-- The platform statements: what the tools assumed about what the programs
run on. -/
def platform (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset Γ.K) X.contexts :=
  X.implementations.map fun _ => Implementation.platforms

/-- The statements of the specification that an implementation gives. -/
def implemented (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset Γ.K) X.contexts :=
  X.implementations.map fun _ => Implementation.specifications

/-- The specifications of the open problems. The programs implement these.
With no rule that changes the machine, they are the solution of `result`. -/
def specification (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset Γ.K) X.contexts :=
  X.development.specification X.solutions

/-- The introduced statements that are about the environment. -/
def assumed (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset Γ.K) X.contexts :=
  X.development.assumed

/-- The introduced statements that are about the machine side. -/
def inside (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset Γ.K) X.contexts :=
  X.development.inside

/-- The statements that the rules introduce: what is known about the parts of
the machine that a rule moved to the environment, and what a rule assumes
about the environment (`assumed`). -/
def introduced (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset Γ.K) X.contexts :=
  X.development.introduced

/-- The statements of the specifications that no implementation gives. They
stay a hypothesis of the end-to-end claim. -/
def unimplemented (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => Finset Γ.K) X.contexts :=
  .map₂ (fun _ all given => all \ given) X.specification X.implemented

/-- The results of the tools that the implementations trust. An
implementation with no tool (`Implementation.NoTool`) has no result here: its
result is true in each behavior, and its statements are in `platform`. -/
def toolResults (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => List (ToolResult Γ C)) X.contexts :=
  X.implementations.map fun _ Is =>
    (Is.filter fun I => !decide I.NoTool).map Implementation.result

/-- If each result of `toolResults` is true, the result of each
implementation is true. This is the hypothesis `tools` of `sound`. -/
theorem tools_of_toolResults (X : CompletedDevelopment N T J C result)
    (M : ∀ Γ : Context F, Γ.Model B)
    (h : X.toolResults.All fun Γ rs => ∀ r ∈ rs, Models.satisfies (M Γ) r) :
    X.implementations.All fun Γ Is => ∀ I ∈ Is, Models.satisfies (M Γ) I.result := by
  have h' := Groups.all_map.mp h
  refine Groups.All.and (fun Γ Is h _ I hI => ?_) h' h'
  by_cases no : I.NoTool
  · exact no.result _
  · exact h _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hI, by simpa using no⟩))

/-- Where the trusted items are true, the solution solves the result. -/
theorem solves (X : CompletedDevelopment N T J C result)
    (I : ∀ Γ : Context F, Γ.Interp B)
    (agree : X.development.InterpsAgree I)
    (trust : X.trusted.All fun Γ ts => ∀ t ∈ ts, Models.satisfies (I Γ) t) :
    X.solution.SolvesAt N result (I Γ) :=
  X.development.solves X.solutions X.scope I agree
    (X.development.holds_of_evidence T X.solutions X.evidence I trust)

/-- In each context, the results of the tools and the platform give the
statements that the implementations implement. -/
theorem implemented_holds (X : CompletedDevelopment N T J C result)
    (M : ∀ Γ : Context F, Γ.Model B)
    (tools : X.implementations.All fun Γ Is => ∀ I ∈ Is, Models.satisfies (M Γ) I.result)
    (hM : X.platform.Holds M) : X.implemented.Holds M :=
  Groups.all_map.mpr (Groups.All.and
    (fun Γ Is h h' => Implementation.give Is (M Γ) h h') tools (Groups.all_map.mp hM))

/-- The statements that are implemented and those that are not give the
specifications. -/
theorem specification_holds (X : CompletedDevelopment N T J C result)
    (M : ∀ Γ : Context F, Γ.Model B)
    (given : X.implemented.Holds M) (rest : X.unimplemented.Holds M) :
    X.specification.Holds M :=
  Groups.All.of_map₂ (fun Γ all given h h' k hk => by
    by_cases hg : k ∈ given
    · exact h k hg
    · exact h' k (Finset.mem_sdiff.mpr ⟨hk, hg⟩)) given rest

/-- **The end-to-end claim.** `M` has a model for each context, and they agree
where the development goes from one context to another. If each model
satisfies the trusted items, the results of the tools and the platform of its
context: the domain knowledge, the introduced statements and the part of the
specifications that is not implemented give the requirements. -/
theorem sound (X : CompletedDevelopment N T J C result)
    (M : ∀ Γ : Context F, Γ.Model B)
    (agree : X.development.Agrees M)
    (trust : X.trusted.All fun Γ ts => ∀ t ∈ ts, Models.satisfies (M Γ).interpretation t)
    (tools : X.implementations.All fun Γ Is => ∀ I ∈ Is, Models.satisfies (M Γ) I.result)
    (hM : X.platform.Holds M)
    (hW : Holds (M Γ) Γ.stmts result.W)
    (hI : X.introduced.Holds M)
    (hS : X.unimplemented.Holds M) :
    Holds (M Γ) Γ.stmts result.R := by
  have given : X.implemented.Holds M := X.implemented_holds M tools hM
  have below : X.specification.Holds M := X.specification_holds M given hS
  have holds := X.development.holds_of_evidence T X.solutions X.evidence _ trust
  have hS := X.development.refines X.solutions X.scope M agree holds hW hI below
  exact fun r hr => (X.solves _ agree.interps trust).2.1 r hr (M Γ).behavior
    ((holds_union _ _ _ _).mpr ⟨hW, hS⟩)

/-! ## The assumptions, as one value

`Assumptions` has each hypothesis of the end-to-end claim, and each part of
it is a value that Lean calculates from the completed development. So a
report that shows these values shows each assumption. -/

/-- **All that the end-to-end claim assumes**, for models `M`:

- `trusted`: the items that the evidence of the obligations trusts;
- `toolResults`: the results of the tools;
- `platform`: the platform statements;
- `result.W`: the domain knowledge of the first problem;
- `introduced`: the statements that the rules introduce;
- `unimplemented`: the part of the specifications with no program. -/
structure Assumptions (X : CompletedDevelopment N T J C result)
    (M : ∀ Γ : Context F, Γ.Model B) : Prop where
  trusted : X.trusted.All fun Γ ts => ∀ t ∈ ts, Models.satisfies (M Γ).interpretation t
  tools : X.toolResults.All fun Γ rs => ∀ r ∈ rs, Models.satisfies (M Γ) r
  platform : X.platform.Holds M
  knowledge : Holds (M Γ) Γ.stmts result.W
  introduced : X.introduced.Holds M
  unimplemented : X.unimplemented.Holds M

/-- **The end-to-end claim, from the calculated assumptions.** In models
that agree and that satisfy `Assumptions`, the requirements are true. The
theorem has no other hypothesis. -/
theorem sound_of_assumptions (X : CompletedDevelopment N T J C result)
    (M : ∀ Γ : Context F, Γ.Model B) (agree : X.development.Agrees M)
    (h : X.Assumptions M) : Holds (M Γ) Γ.stmts result.R :=
  X.sound M agree h.trusted (X.tools_of_toolResults M h.tools) h.platform h.knowledge
    h.introduced h.unimplemented

/-! ## The assumptions, one by one

`Assumptions` has six groups. `Assumption` is one item of one group, and
`Assumes` says which items a completed development has. `sound_of_assumed`
is the end-to-end claim from the items: a report that shows each item of
`Assumes` shows each assumption of the claim. `assumptionCount` is the number
of the items, for a report to compare with what it shows. -/

/-- One assumption of the end-to-end claim of a development of a problem in
the context `Γ`. -/
inductive Assumption (Γ : Context F) (T : Context F → Type) (C : Type → Type) where
  /-- An item that the evidence of an obligation trusts. -/
  | trusted (Δ : Context F) (t : T Δ)
  /-- The result of a tool. -/
  | tool (Δ : Context F) (r : ToolResult Δ C)
  /-- A platform statement. -/
  | platform (Δ : Context F) (k : Δ.K)
  /-- A statement of the domain knowledge of the first problem. -/
  | knowledge (k : Γ.K)
  /-- A statement that a rule introduced. -/
  | introduced (Δ : Context F) (k : Δ.K)
  /-- A statement of a specification that no program implements. -/
  | unimplemented (Δ : Context F) (k : Δ.K)

/-- The assumption is true in the models `M`. -/
def Assumption.Holds (M : ∀ Γ : Context F, Γ.Model B) : Assumption Γ T C → Prop
  | .trusted Δ t => Models.satisfies (M Δ).interpretation t
  | .tool Δ r => Models.satisfies (M Δ) r
  | .knowledge k => _root_.Holds (M Γ) Γ.stmts {k}
  | .platform Δ k | .introduced Δ k | .unimplemented Δ k => _root_.Holds (M Δ) Δ.stmts {k}

/-- The completed development has this assumption. -/
def Assumes (X : CompletedDevelopment N T J C result) : Assumption Γ T C → Prop
  | .trusted Δ t => ∃ ts, (⟨Δ, ts⟩ : Σ Δ, Finset (T Δ)) ∈ X.trusted.toList ∧ t ∈ ts
  | .tool Δ r => ∃ rs, (⟨Δ, rs⟩ : Σ Δ, List (ToolResult Δ C)) ∈ X.toolResults.toList ∧ r ∈ rs
  | .platform Δ k => ∃ ks, (⟨Δ, ks⟩ : Σ Δ : Context F, Finset Δ.K) ∈ X.platform.toList ∧ k ∈ ks
  | .knowledge k => k ∈ result.W
  | .introduced Δ k =>
    ∃ ks, (⟨Δ, ks⟩ : Σ Δ : Context F, Finset Δ.K) ∈ X.introduced.toList ∧ k ∈ ks
  | .unimplemented Δ k =>
    ∃ ks, (⟨Δ, ks⟩ : Σ Δ : Context F, Finset Δ.K) ∈ X.unimplemented.toList ∧ k ∈ ks

/-- **The end-to-end claim, from the assumptions one by one.** In models that
agree, if each assumption of the completed development is true, the
requirements are true. The theorem has no other hypothesis. -/
theorem sound_of_assumed (X : CompletedDevelopment N T J C result)
    (M : ∀ Γ : Context F, Γ.Model B) (agree : X.development.Agrees M)
    (h : ∀ a, X.Assumes a → a.Holds M) : Holds (M Γ) Γ.stmts result.R := by
  have one : ∀ {Δ : Context F} {ks : Finset Δ.K},
      (∀ k ∈ ks, _root_.Holds (M Δ) Δ.stmts {k}) → _root_.Holds (M Δ) Δ.stmts ks :=
    fun hk k hmem => hk k hmem k (Finset.mem_singleton_self k)
  refine X.sound_of_assumptions M agree ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Groups.all_iff_toList.mpr fun z hz t ht => h (.trusted z.1 t) ⟨z.2, hz, ht⟩
  · exact Groups.all_iff_toList.mpr fun z hz r hr => h (.tool z.1 r) ⟨z.2, hz, hr⟩
  · exact Groups.all_iff_toList.mpr fun z hz => one fun k hk => h (.platform z.1 k) ⟨z.2, hz, hk⟩
  · exact one fun k hk => h (.knowledge k) hk
  · exact Groups.all_iff_toList.mpr fun z hz =>
      one fun k hk => h (.introduced z.1 k) ⟨z.2, hz, hk⟩
  · exact Groups.all_iff_toList.mpr fun z hz =>
      one fun k hk => h (.unimplemented z.1 k) ⟨z.2, hz, hk⟩

/-- The number of the assumptions: the sum of the sizes of the six groups. A
report compares it with the number of the items that it shows. -/
def assumptionCount (X : CompletedDevelopment N T J C result) : Nat :=
  ((X.trusted.toList.map fun z => z.2.card).sum) +
    ((X.toolResults.toList.map fun z => z.2.length).sum) +
    ((X.platform.toList.map fun z => z.2.card).sum) +
    result.W.card +
    ((X.introduced.toList.map fun z => z.2.card).sum) +
    ((X.unimplemented.toList.map fun z => z.2.card).sum)

/-! ## The assumptions as a list

A set has no order, so a program that Lean verifies cannot list it. With a
list of all keys of each context (`KeyLists`, from `FinEnum` of Mathlib), the
assumptions are a list: `assumptionItems`. `mem_assumptionItems` says that
the list has each assumption of the completed development and no other item.
`sound_of_items` is the end-to-end claim from the list. A report that shows
each element of the list shows each assumption. -/

/-- The elements of a set of keys, in the order of the list of all keys. -/
def listOf {K : Type} [DecidableEq K] (E : FinEnum K) (ks : Finset K) : List K :=
  (@FinEnum.toList K E).filter (· ∈ ks)

theorem toFinset_listOf {K : Type} [DecidableEq K] (E : FinEnum K) (ks : Finset K) :
    (listOf E ks).toFinset = ks := by
  ext k
  simp only [listOf, List.mem_toFinset, List.mem_filter, @FinEnum.mem_toList K E k, true_and,
    decide_eq_true_eq]

open Lean Elab Command in
/-- `enumerate_keys K` makes the instance `FinEnum K` for an enumeration `K`:
the list of its constructors, in their order. -/
elab "enumerate_keys " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some (.inductInfo iv) := (← getEnv).find? n
    | throwError "{n} is not an inductive type"
  let ctors := (iv.ctors.map fun c => mkIdent c).toArray
  elabCommand (← `(instance : FinEnum $id :=
    FinEnum.ofList [$[$ctors],*] (by intro x; cases x <;> simp)))

/-- A list of all keys of each context of a list of contexts. -/
abbrev _root_.Groups.KeyLists (cs : List (Context F)) : Type :=
  Groups (fun Γ : Context F => FinEnum Γ.K) cs

/-- The list of each set of keys of each group. -/
def _root_.Groups.listed {cs : List (Context F)}
    (g : Groups (fun Γ : Context F => Finset Γ.K) cs) (E : Groups.KeyLists cs) : Groups (fun Γ : Context F => List Γ.K) cs :=
  .map₂ (fun _ E ks => listOf E ks) E g

theorem _root_.Groups.listed_toFinset : {cs : List (Context F)} →
    (g : Groups (fun Γ : Context F => Finset Γ.K) cs) → (E : Groups.KeyLists cs) →
    (Groups.listed g E).map (fun _ => List.toFinset) = g
  | [], _, _ => rfl
  | _ :: _, g, E => Prod.ext (toFinset_listOf E.1 g.1) (Groups.listed_toFinset g.2 E.2)

open Lean Elab Tactic Meta in
/-- `key_lists` makes a value of `Groups.KeyLists cs` for a list of contexts
that Lean can calculate: it finds the instance `FinEnum` for the keys of each
context. -/
elab "key_lists" : tactic => do
  let rec go (fuel : Nat) (g : MVarId) : TacticM Unit := g.withContext do
    let fuel + 1 := fuel | throwError "key_lists: too many contexts"
    let t ← whnf (← g.getType)
    match_expr t with
    | PUnit => g.assign (mkConst ``PUnit.unit [Level.one])
    | Prod a b =>
      let ga ← mkFreshExprMVar a
      let gb ← mkFreshExprMVar b
      g.assign (← mkAppM ``Prod.mk #[ga, gb])
      go fuel ga.mvarId!
      go fuel gb.mvarId!
    | FinEnum k =>
      let k ← reduce k (skipTypes := false)
      g.assign (← synthInstance (← mkAppM ``FinEnum #[k]))
    | _ => throwError "key_lists: the goal is not a list of the keys of each context: {t}"
  go 1000 (← getMainGoal)
  replaceMainGoal []

section
variable [∀ Γ : Context F, JustifiesListed (B := Γ.Interp B) (T Γ) (J Γ)]

/-- A list of all keys of each context of the development. -/
abbrev KeyLists (X : CompletedDevelopment N T J C result) : Type := Groups.KeyLists X.contexts

/-- The items that the evidence trusts, as a list for each context. -/
def trustedList (X : CompletedDevelopment N T J C result) :
    Groups (fun Γ => List (T Γ)) X.contexts :=
  X.development.trustedList T X.solutions X.evidence

theorem trustedList_toFinset (X : CompletedDevelopment N T J C result) :
    X.trustedList.map (fun _ => List.toFinset) = X.trusted :=
  X.development.trustedList_toFinset T X.solutions X.evidence

/-- **Each assumption of the end-to-end claim, as one list.** Each item has
the number of its context. The order: the trusted items, the results of the
tools, the platform, the domain knowledge of the first problem, the
introduced statements, the statements with no program. -/
def assumptionItems (X : CompletedDevelopment N T J C result) (E : X.KeyLists) :
    List (Nat × Assumption Γ T C) :=
  X.trustedList.flat Assumption.trusted ++
    X.toolResults.flat Assumption.tool ++
    (Groups.listed X.platform E).flat Assumption.platform ++
    (listOf E.head result.W).map (fun k => (1, Assumption.knowledge k)) ++
    (Groups.listed X.introduced E).flat Assumption.introduced ++
    (Groups.listed X.unimplemented E).flat Assumption.unimplemented

/-- **The list has each assumption of the completed development, and no other
item.** -/
theorem mem_assumptionItems (X : CompletedDevelopment N T J C result) (E : X.KeyLists)
    (a : Assumption Γ T C) : (∃ n, (n, a) ∈ X.assumptionItems E) ↔ X.Assumes a := by
  have keys := fun (g : Groups (fun Γ : Context F => Finset Γ.K) X.contexts)
      (mk : ∀ Δ : Context F, Δ.K → Assumption Γ T C) =>
    Groups.mem_flat_sets mk (Groups.listed_toFinset g E) a
  have know : (∃ n, (n, a) ∈ (listOf E.head result.W).map
      (fun k => ((1 : Nat), Assumption.knowledge (T := T) (C := C) k))) ↔
      ∃ k, Assumption.knowledge k = a ∧ k ∈ result.W := by
    simp only [List.mem_map, Prod.mk.injEq, ← List.mem_toFinset (l := listOf _ _),
      toFinset_listOf]
    exact ⟨fun ⟨_, k, hk, _, h⟩ => ⟨k, h, hk⟩, fun ⟨k, h, hk⟩ => ⟨1, k, hk, rfl, h⟩⟩
  simp only [assumptionItems, List.mem_append, exists_or,
    Groups.mem_flat_sets Assumption.trusted X.trustedList_toFinset a,
    Groups.mem_flat Assumption.tool X.toolResults a, keys, know]
  cases a with
  | trusted Δ t =>
    exact ⟨by rintro (((((⟨_, _, h, r⟩ | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, h, _⟩) |
        ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) <;> cases h; exact r,
      fun r => .inl (.inl (.inl (.inl (.inl ⟨Δ, t, rfl, r⟩))))⟩
  | tool Δ t =>
    exact ⟨by rintro (((((⟨_, _, h, _⟩ | ⟨_, _, h, r⟩) | ⟨_, _, h, _⟩) | ⟨_, h, _⟩) |
        ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) <;> cases h; exact r,
      fun r => .inl (.inl (.inl (.inl (.inr ⟨Δ, t, rfl, r⟩))))⟩
  | platform Δ k =>
    exact ⟨by rintro (((((⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) | ⟨_, _, h, r⟩) | ⟨_, h, _⟩) |
        ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) <;> cases h; exact r,
      fun r => .inl (.inl (.inl (.inr ⟨Δ, k, rfl, r⟩)))⟩
  | knowledge k =>
    exact ⟨by rintro (((((⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, h, r⟩) |
        ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) <;> cases h; exact r,
      fun r => .inl (.inl (.inr ⟨k, rfl, r⟩))⟩
  | introduced Δ k =>
    exact ⟨by rintro (((((⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, h, _⟩) |
        ⟨_, _, h, r⟩) | ⟨_, _, h, _⟩) <;> cases h; exact r,
      fun r => .inl (.inr ⟨Δ, k, rfl, r⟩)⟩
  | unimplemented Δ k =>
    exact ⟨by rintro (((((⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) | ⟨_, _, h, _⟩) | ⟨_, h, _⟩) |
        ⟨_, _, h, _⟩) | ⟨_, _, h, r⟩) <;> cases h; exact r,
      fun r => .inr ⟨Δ, k, rfl, r⟩⟩

/-- **The end-to-end claim, from the list of the assumptions.** In models
that agree, if each item of the list is true, the requirements are true. The
theorem has no other hypothesis. -/
theorem sound_of_items (X : CompletedDevelopment N T J C result) (E : X.KeyLists)
    (M : ∀ Γ : Context F, Γ.Model B) (agree : X.development.Agrees M)
    (h : ∀ p ∈ X.assumptionItems E, p.2.Holds M) : Holds (M Γ) Γ.stmts result.R :=
  X.sound_of_assumed M agree fun a ha =>
    let ⟨_, hn⟩ := (X.mem_assumptionItems E a).mpr ha
    h _ hn

end

/-! ## Developments in one context -/

/-- `consistent` for a development in one context (`one`), from one model. -/
theorem consistent_one {D : Development N result} {s : D.Solutions}
    {Is : Groups (fun Γ => List (Implementation Γ C)) D.contexts}
    (one : D.contexts = [Γ])
    (h : ∃ m : Γ.Model B, (∀ I ∈ Is.head, Models.satisfies m I.result) ∧
      Holds m Γ.stmts ((result.W ∪ D.introduced.head) ∪
        (Implementation.platforms Is.head ∪
          ((D.specification s).head \ Implementation.specifications Is.head)))) :
    ∃ M : ∀ Γ : Context F, Γ.Model B, D.Agrees M ∧
      (Is.All fun Γ Is => ∀ I ∈ Is, Models.satisfies (M Γ) I.result) ∧
        Holds (M Γ) Γ.stmts result.W ∧
          D.introduced.Holds M ∧
            (Is.map fun _ => Implementation.platforms).Holds M ∧
              (Groups.map₂ (Z := fun Γ : Context F => Finset Γ.K)
                (fun _ all given => all \ given) (D.specification s)
                (Is.map fun _ => Implementation.specifications)).Holds M := by
  obtain ⟨m, tools, holds⟩ := h
  have one := (List.cons.inj one).2
  simp only [holds_union] at holds
  refine ⟨m.everywhere, D.agrees_of_one _ one, ?_, ?_, ?_, ?_, ?_⟩
  · exact Groups.all_of_head one _ (by rw [m.everywhere_self]; exact tools)
  · rw [m.everywhere_self]; exact holds.1.1
  · exact Groups.all_of_head one _ (by rw [m.everywhere_self]; exact holds.1.2)
  · exact Groups.all_of_head one _ (by rw [m.everywhere_self]; exact holds.2.1)
  · exact Groups.all_of_head one _ (by rw [m.everywhere_self]; exact holds.2.2)

/-- **The end-to-end claim for a development in one context** (`one`). It is
about one model. The sets are those of the one group. -/
theorem sound_one (X : CompletedDevelopment N T J C result) (one : X.contexts = [Γ])
    (m : Γ.Model B)
    (trust : ∀ t ∈ X.trusted.head, Models.satisfies m.interpretation t)
    (tools : ∀ I ∈ X.implementations.head, Models.satisfies m I.result)
    (hM : Holds m Γ.stmts X.platform.head)
    (hW : Holds m Γ.stmts ((result.W ∪ X.introduced.head) ∪ X.unimplemented.head)) :
    Holds m Γ.stmts result.R := by
  have one := (List.cons.inj one).2
  simp only [holds_union] at hW
  have := X.sound m.everywhere (X.development.agrees_of_one _ one)
    (Groups.all_of_head one _ (by rw [m.everywhere_self]; exact trust))
    (Groups.all_of_head one _ (by rw [m.everywhere_self]; exact tools))
    (Groups.all_of_head one _ (by rw [m.everywhere_self]; exact hM))
    (by rw [m.everywhere_self]; exact hW.1.1)
    (Groups.all_of_head one _ (by rw [m.everywhere_self]; exact hW.1.2))
    (Groups.all_of_head one _ (by rw [m.everywhere_self]; exact hW.2))
  rwa [m.everywhere_self] at this

end CompletedDevelopment

end
