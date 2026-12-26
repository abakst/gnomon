import DarkCorners.Core
import DarkCorners.Problems.Rule
import DarkCorners.Problems.Groups

/-!
# Developments

A development is a tree of problems and rules. It has no solution and no
evidence. A leaf is an open problem: a problem that a solution must solve. The
problems of a tree can be in more than one context: a rule says where its
subproblems are (`Rule.link`).

From a development `D`, these are definitions:

- `D.Solutions`: a solution for each leaf;
- `D.solution s`: the solution of the problem of `D`, from the solutions `s`;
- `D.Holds I s`: each obligation is true at the interpretation `I Γ` of its
  context `Γ`;
- `D.Evidence J s`: evidence for each obligation;
- `D.contexts`: the contexts of the tree. The introduced statements, the
  specifications and the trusted items are in groups, one for each of these
  contexts (`Groups`).

`DarkCorners.Evidence.Completed` puts a development together with its
solutions and its evidence.
-/

open DarkCorners

/-! ## Evidence for a list of claims -/

section
variable {O : Type}

/-- Evidence for each claim of a list, in the order of the list. -/
inductive Evidence (J : Justification O) : List O -> Type where
  | nil : Evidence J []
  | cons {o : O} {os : List O} (j : J o) (rest : Evidence J os) : Evidence J (o :: os)

/-- Each claim with its evidence. -/
def Evidence.toList {J : Justification O} {os : List O} : Evidence J os -> List (Σ o, J o)
  | .nil => []
  | .cons j rest => ⟨_, j⟩ :: rest.toList

/-- The same evidence for each claim of a list. -/
def Evidence.all {J : Justification O} (j : ∀ o, J o) : (os : List O) -> Evidence J os
  | [] => .nil
  | o :: os => .cons (j o) (Evidence.all j os)

/-- Evidence of one kind as evidence of a different kind. -/
def Evidence.map {J J' : Justification O} (f : ∀ o, J o -> J' o) {os : List O} :
    Evidence J os -> Evidence J' os
  | .nil => .nil
  | .cons j rest => .cons (f _ j) (rest.map f)

variable {M : Type} [Models M O] (T : Type) [DecidableEq T] [Models M T]
variable {J : Justification O} [Justifies (B := M) T J]

/-- The items that the evidence trusts. -/
def Evidence.trusted {os : List O} : Evidence J os -> Finset T
  | .nil => ∅
  | .cons j rest => Justifies.trusted (B := M) (T := T) j ∪ rest.trusted

/-- Where the trusted items are true, each claim is true. -/
theorem Evidence.sound {os : List O} (e : Evidence J os) (m : M)
    (trust : ∀ t ∈ e.trusted T, Models.satisfies m t) :
    ∀ o ∈ os, Models.satisfies m o := by
  induction e with
  | nil => intro o ho; cases ho
  | cons j rest ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | h
    · exact Justifies.sound (T := T) j m fun t ht => trust t (Finset.mem_union_left _ ht)
    · exact ih (fun t ht => trust t (Finset.mem_union_right _ ht)) o h

/-- The items that the evidence trusts, as a list. -/
def Evidence.trustedList [JustifiesListed (B := M) T J] {os : List O} : Evidence J os -> List T
  | .nil => []
  | .cons j rest => JustifiesListed.list (B := M) (T := T) j ++ rest.trustedList

theorem Evidence.trustedList_toFinset [JustifiesListed (B := M) T J] {os : List O}
    (e : Evidence J os) : (e.trustedList (M := M) T).toFinset = e.trusted (M := M) T := by
  induction e with
  | nil => rfl
  | cons j rest ih =>
    rw [Evidence.trustedList, List.toFinset_append, ih, JustifiesListed.toFinset]; rfl

end

/-- The union of a set for each element of a list. -/
def unionOver {ι T : Type} [DecidableEq T] (l : List ι) (f : ι -> Finset T) : Finset T :=
  l.foldr (fun j acc => f j ∪ acc) ∅

theorem mem_unionOver {ι T : Type} [DecidableEq T] {l : List ι} {f : ι -> Finset T} {j : ι}
    (hj : j ∈ l) {t : T} (ht : t ∈ f j) : t ∈ unionOver l f := by
  induction l with
  | nil => cases hj
  | cons a l ih =>
    rcases List.mem_cons.mp hj with rfl | h
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (ih h)

/-! ## Developments -/

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] {N : ConsistencyNotion F B}

variable (N) in
/-- A development of the problem `P`, for the consistency notion `N`. One
development uses one notion. -/
inductive Development : {Γ : Context F} → Problem Γ → Type 1 where
  /-- An open problem. It is not vacuous: `W` alone does not give `R`. -/
  | leaf {Γ : Context F} (P : Problem Γ) (nonvacuous : P.NonVacuous (B := B Γ.signature)) :
      Development P
  /-- One use of a rule, with a development for each subproblem. -/
  | apply {Γ : Context F} (r : Rule N Γ) (subs : ∀ j, Development (r.subproblem j)) :
      Development r.goal

section
variable {Γ : Context F}

/-- `G` with the specification `D`, and a development of `G` with a smaller
machine. Lean finds the removed domains, the name and the domain knowledge of
the smaller problem from the problem of `sub`. -/
def Development.narrow [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    (G : Problem Γ) (D : Solution Γ.K)
    {removed : Finset Γ.diagram.Dom} {name : String} {W : Finset Γ.K}
    {scope : D.ScopeOK G}
    {W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
      Γ.diagram.classOf (G.machine \ removed) p ∈ envReads}
    (sub : Development N (G.narrow D removed name W scope W_scope))
    (ok : N.narrowOK G (G.narrow D removed name W scope W_scope) := by decide) :
    Development N G :=
  .apply (Rule.narrow G D removed name W scope W_scope ok) (fun _ => sub)

/-- `H` with each statement replaced by its reading, and a development of the
problem `L` that has the readings. -/
def Development.formalize (H L : Problem Γ) (W R : List (Γ.K × Γ.K))
    (D : Development N L)
    (machine : H.machine = L.machine := by decide)
    (toldW : H.W = (W.map Prod.fst).toFinset := by decide)
    (readW : L.W = (W.map Prod.snd).toFinset := by decide)
    (toldR : H.R = (R.map Prod.fst).toFinset := by decide)
    (readR : L.R = (R.map Prod.snd).toFinset := by decide)
    (can : ∀ p ∈ W ++ R, Rule.CanRead Γ p := by decide) :
    Development N H :=
  .apply (Rule.formalize H L W R machine toldW readW toldR readR can) (fun _ => D)

end

namespace Development

/-- The open problems of a development, each with its context. -/
def leaves : {Γ : Context F} → {P : Problem Γ} → Development N P → List (Σ Γ : Context F, Problem Γ)
  | Γ, _, .leaf P _ => [⟨Γ, P⟩]
  | _, _, .apply r subs => (List.finRange r.arity).flatMap fun j => (subs j).leaves

/-- A solution for each open problem of a development. -/
def Solutions : {Γ : Context F} → {P : Problem Γ} → Development N P → Type
  | Γ, _, .leaf _ _ => Solution Γ.K
  | _, _, .apply r subs => ∀ j : Fin r.arity, (subs j).Solutions

/-- The solution of the problem of a development: each rule combines the
solutions of its subproblems. -/
def solution : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Solutions →
    Solution Γ.K
  | _, _, .leaf _ _, s => s
  | _, _, .apply r subs, s => r.combine fun j => (subs j).solution (s j)

/-- Each solution is in the scope of its open problem, and each rule accepts
the solutions of its subproblems. Lean can decide it. -/
def ScopeOK : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Solutions → Prop
  | _, _, .leaf P _, s => Solution.ScopeOK P s
  | _, _, .apply r subs, s =>
    r.accepts (fun j => (subs j).solution (s j)) ∧ ∀ j, (subs j).ScopeOK (s j)

/-! ### The contexts of a development, and its sets

Each step to another context starts a group. The groups of the root and of a
step contain all nodes that `same` links connect. -/

end Development

/-- The contexts of a subproblem, after those of the goal. `cs` are the
contexts of the subproblem after its first one. -/
def Link.contexts {Γ : Context F} : Link B Γ → List (Context F) → List (Context F)
  | .same, cs => cs
  | .to Γ' _ _ _ _, cs => Γ' :: cs

/-- The part of a set of a subproblem that is in the first group of the
goal. -/
def Link.pull {Y : Context F → Type} {Γ : Context F} :
    (l : Link B Γ) → Finset (Y l.context) → Finset (Y Γ)
  | .same, s => s
  | .to _ _ _ _ _, _ => ∅

/-- The groups of a subproblem, after the first group of the goal. -/
def Link.groups {Z : Context F → Type} {Γ : Context F} {cs : List (Context F)} :
    (l : Link B Γ) → Z l.context → Groups Z cs → Groups Z (l.contexts cs)
  | .same, _, g => g
  | .to _ _ _ _ _, z, g => .cons z g

/-- The machine of the goal, in the context of the subproblem. -/
def Link.machineOf {Γ : Context F} :
    (l : Link B Γ) → Finset Γ.diagram.Dom → Finset l.context.diagram.Dom
  | .same, m => m
  | .to _ _ _ f _, m => f m

namespace Development

/-- The contexts of a development after the context of its problem. -/
def otherContexts : {Γ : Context F} → {P : Problem Γ} → Development N P → List (Context F)
  | _, _, .leaf _ _ => []
  | _, _, .apply r subs => (List.finRange r.arity).flatMap fun j =>
      (r.link j).contexts (subs j).otherContexts

/-- The contexts of a development. The first is the context of its problem. A
context is in the list one time for each step that goes to it. -/
abbrev contexts {Γ : Context F} {P : Problem Γ} (D : Development N P) : List (Context F) :=
  Γ :: D.otherContexts

/-- A set for each node of a development, in the context of the node. A rule
also has a set in the context of each subproblem. -/
def Sets (Y : Context F → Type) : {Γ : Context F} → {P : Problem Γ} → Development N P → Type
  | Γ, _, .leaf _ _ => Finset (Y Γ)
  | Γ, _, .apply r subs => Finset (Y Γ) × ∀ j, Finset (Y (r.link j).context) × (subs j).Sets Y

section
variable {Y : Context F → Type} [∀ Γ, DecidableEq (Y Γ)]

/-- The union of the sets of the nodes in the first group. -/
def Sets.first : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Sets Y → Finset (Y Γ)
  | _, _, .leaf _ _, s => s
  | _, _, .apply r subs, s => s.1 ∪ unionOver (List.finRange r.arity) fun j =>
      (r.link j).pull (Y := Y) ((s.2 j).1 ∪ Sets.first (subs j) (s.2 j).2)

/-- The union of the sets of the nodes in each other group. -/
def Sets.others : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Sets Y →
    Groups (fun Γ => Finset (Y Γ)) D.otherContexts
  | _, _, .leaf _ _, _ => .nil
  | _, _, .apply r subs, s => Groups.flatMap (Z := fun Γ => Finset (Y Γ))
      (fun j => (r.link j).groups (Z := fun Γ => Finset (Y Γ))
        ((s.2 j).1 ∪ Sets.first (subs j) (s.2 j).2) (Sets.others (subs j) (s.2 j).2))
      (List.finRange r.arity)

/-- The union of the sets of the nodes in each group. -/
def Sets.groups {Γ : Context F} {P : Problem Γ} (D : Development N P) (s : D.Sets Y) :
    Groups (fun Γ => Finset (Y Γ)) D.contexts :=
  .cons (Sets.first D s) (Sets.others D s)

end

/-! ### Lists of the nodes

A set has no order, so a program that Lean verifies cannot list it. `Lists`
is `Sets` with a list at each node. `Lists.groups` is the list of each group,
and `Lists.groups_toSets` says that it has the elements of the set of the
group. -/

/-- A list for each node of a development, in the context of the node: the
list form of `Sets`. -/
def Lists (Y : Context F → Type) : {Γ : Context F} → {P : Problem Γ} → Development N P → Type
  | Γ, _, .leaf _ _ => List (Y Γ)
  | Γ, _, .apply r subs => List (Y Γ) × ∀ j, List (Y (r.link j).context) × (subs j).Lists Y

/-- The list form of `Link.pull`. -/
def _root_.Link.pullList {Y : Context F → Type} {Γ : Context F} :
    (l : Link B Γ) → List (Y l.context) → List (Y Γ)
  | .same, s => s
  | .to _ _ _ _ _, _ => []

section
variable {Y : Context F → Type}

/-- The lists of the nodes in the first group, one after the other. -/
def Lists.first : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Lists Y → List (Y Γ)
  | _, _, .leaf _ _, s => s
  | _, _, .apply r subs, s => s.1 ++ (List.finRange r.arity).flatMap fun j =>
      (r.link j).pullList (Y := Y) ((s.2 j).1 ++ Lists.first (subs j) (s.2 j).2)

/-- The lists of the nodes in each other group, one after the other. -/
def Lists.others : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Lists Y →
    Groups (fun Γ => List (Y Γ)) D.otherContexts
  | _, _, .leaf _ _, _ => .nil
  | _, _, .apply r subs, s => Groups.flatMap (Z := fun Γ => List (Y Γ))
      (fun j => (r.link j).groups (Z := fun Γ => List (Y Γ))
        ((s.2 j).1 ++ Lists.first (subs j) (s.2 j).2) (Lists.others (subs j) (s.2 j).2))
      (List.finRange r.arity)

/-- The lists of the nodes in each group, one after the other. -/
def Lists.groups {Γ : Context F} {P : Problem Γ} (D : Development N P) (s : D.Lists Y) :
    Groups (fun Γ => List (Y Γ)) D.contexts :=
  .cons (Lists.first D s) (Lists.others D s)

variable [∀ Γ, DecidableEq (Y Γ)]

/-- The set of each node, from its list. -/
def Lists.toSets : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Lists Y → D.Sets Y
  | _, _, .leaf _ _, s => List.toFinset s
  | _, _, .apply _ subs, s =>
    (s.1.toFinset, fun j => ((s.2 j).1.toFinset, Lists.toSets (subs j) (s.2 j).2))

omit [Restrict B] [∀ S, Models (B S) (F S)] in
theorem _root_.Link.pullList_toFinset {Γ : Context F} (l : Link B Γ) (s : List (Y l.context)) :
    (l.pullList s).toFinset = l.pull (Y := Y) s.toFinset := by
  cases l <;> rfl

omit [Restrict B] [∀ S, Models (B S) (F S)] in
theorem _root_.Link.groups_map {Z Z₁ : Context F → Type} {Γ : Context F} {cs : List (Context F)}
    (f : ∀ Γ, Z Γ → Z₁ Γ) (l : Link B Γ) (z : Z l.context) (g : Groups Z cs) :
    (l.groups z g).map f = l.groups (f _ z) (g.map f) := by
  cases l <;> rfl

theorem _root_.toFinset_flatMap {ι T : Type} [DecidableEq T] (l : List ι) (f : ι → List T) :
    (l.flatMap f).toFinset = unionOver l fun j => (f j).toFinset := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.toFinset_append, ih, unionOver, List.foldr]

/-- The first list has the elements of the first set. -/
theorem Lists.first_toSets {Γ : Context F} {P : Problem Γ} (D : Development N P) :
    ∀ s : D.Lists Y, (Lists.first D s).toFinset = Sets.first D (Lists.toSets D s) := by
  induction D with
  | leaf P _ => exact fun _ => rfl
  | apply r subs ih =>
    intro s
    simp only [Lists.first, Sets.first, Lists.toSets, List.toFinset_append, toFinset_flatMap,
      Link.pullList_toFinset, ih]

/-- The list of each other group has the elements of the set of the group. -/
theorem Lists.others_toSets {Γ : Context F} {P : Problem Γ} (D : Development N P) :
    ∀ s : D.Lists Y, (Lists.others D s).map (fun _ => List.toFinset) =
      Sets.others D (Lists.toSets D s) := by
  induction D with
  | leaf P _ => exact fun _ => rfl
  | apply r subs ih =>
    intro s
    refine (Groups.map_flatMap _ _).trans
      (congrArg (fun g => Groups.flatMap g (List.finRange r.arity)) (funext fun j => ?_))
    rw [Link.groups_map, List.toFinset_append, Lists.first_toSets, ih]
    rfl

/-- **The list of each group has the elements of the set of the group.** -/
theorem Lists.groups_toSets {Γ : Context F} {P : Problem Γ} (D : Development N P) (s : D.Lists Y) :
    (Lists.groups D s).map (fun _ => List.toFinset) = Sets.groups D (Lists.toSets D s) :=
  congrArg₂ Groups.cons (Lists.first_toSets D s) (Lists.others_toSets D s)

end

/-- The introduced statements at each node. -/
def introducedSets : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) →
    D.Sets fun Γ => Γ.K
  | _, _, .leaf _ _ => (∅ : Finset _)
  | _, _, .apply r subs => (r.introduced, fun j => (r.introducedBelow j, (subs j).introducedSets))

/-- At each node, the introduced statements that are about the environment
(`Rule.assumedBelow`). -/
def assumedSets : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) →
    D.Sets fun Γ => Γ.K
  | _, _, .leaf _ _ => (∅ : Finset _)
  | _, _, .apply r subs =>
    ((∅ : Finset _), fun j => (r.introducedBelow j ∩ r.assumedBelow j, (subs j).assumedSets))

/-- The specification at each leaf. -/
def specificationSets : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) →
    D.Solutions → D.Sets fun Γ => Γ.K
  | _, _, .leaf _ _, s => s.S
  | _, _, .apply _ subs, s =>
    ((∅ : Finset _), fun j => ((∅ : Finset _), (subs j).specificationSets (s j)))

/-- The specifications of the open problems of a development, in groups. The
programs implement these. -/
def specification {Γ : Context F} {P : Problem Γ} (D : Development N P) (s : D.Solutions) :
    Groups (fun Γ => Finset Γ.K) D.contexts :=
  Sets.groups (Y := fun Γ => Γ.K) D (D.specificationSets s)

/-- The statements that the rules of a development introduce, in groups: what
is known about the parts of the machine that a rule moved to the
environment. -/
def introduced {Γ : Context F} {P : Problem Γ} (D : Development N P) :
    Groups (fun Γ => Finset Γ.K) D.contexts :=
  Sets.groups (Y := fun Γ => Γ.K) D D.introducedSets

/-- The introduced statements that are about the environment, in groups. A
rule that introduces one has an obligation that shows that these statements
exclude no behavior of the environment. -/
def assumed {Γ : Context F} {P : Problem Γ} (D : Development N P) :
    Groups (fun Γ => Finset Γ.K) D.contexts :=
  Sets.groups (Y := fun Γ => Γ.K) D D.assumedSets

/-- The introduced statements that are about the machine side, in groups. -/
def inside {Γ : Context F} {P : Problem Γ} (D : Development N P) :
    Groups (fun Γ => Finset Γ.K) D.contexts :=
  .map₂ (fun _ introduced assumed => introduced \ assumed) D.introduced D.assumed

/-- The machine `m` of the problem of a development, in each other context. -/
def otherMachines : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) →
    Finset Γ.diagram.Dom → Groups (fun Γ => Finset Γ.diagram.Dom) D.otherContexts
  | _, _, .leaf _ _, _ => .nil
  | _, _, .apply r subs, m => Groups.flatMap (Z := fun Γ : Context F => Finset Γ.diagram.Dom)
      (fun j => (r.link j).groups (Z := fun Γ : Context F => Finset Γ.diagram.Dom)
        ((r.link j).machineOf m) ((subs j).otherMachines ((r.link j).machineOf m)))
      (List.finRange r.arity)

/-- The machine of the problem of a development, in each of its contexts. -/
def machines {Γ : Context F} {P : Problem Γ} (D : Development N P) :
    Groups (fun Γ => Finset Γ.diagram.Dom) D.contexts :=
  .cons P.machine (D.otherMachines P.machine)

/-- `q` is true for each link of a development. -/
def EachLink (q : ∀ {Γ : Context F}, Link B Γ → Prop) :
    {Γ : Context F} → {P : Problem Γ} → Development N P → Prop
  | _, _, .leaf _ _ => True
  | _, _, .apply r subs => ∀ j, q (r.link j) ∧ (subs j).EachLink q

/-- The interpretations of the contexts agree along each link. -/
def InterpsAgree {Γ : Context F} {P : Problem Γ} (D : Development N P)
    (I : ∀ Γ : Context F, Γ.Interp B) : Prop :=
  D.EachLink fun {Γ} l => l.interp (I Γ) (I l.context)

/-- The models of the contexts agree along each link: their interpretations
and their behaviors. -/
def Agrees {Γ : Context F} {P : Problem Γ} (D : Development N P)
    (M : ∀ Γ : Context F, Γ.Model B) : Prop :=
  D.EachLink fun {Γ} l => l.interp (M Γ).interpretation (M l.context).interpretation ∧
    l.behavior (M Γ).behavior (M l.context).behavior

end Development

/-- The claims about an open problem with a solution: it is adequate, and it
is consistent for the notion. -/
def Claim.ofLeaf {Γ : Context F} (P : Problem Γ) (S : Solution Γ.K) : List (Claim N Γ) :=
  [.adequate P S, .consistent P S]

/-- Each obligation of a development is true at the interpretation of its
context: the claims about each open problem, and the obligations of each
rule. -/
def Development.Holds (I : ∀ Γ : Context F, Γ.Interp B) :
    {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Solutions → Prop
  | Γ, _, .leaf P _, s => ∀ o ∈ Claim.ofLeaf (N := N) P s, Models.satisfies (I Γ) o
  | Γ, _, .apply r subs, s =>
    (∀ o ∈ r.obligations (fun j => (subs j).solution (s j)), Models.satisfies (I Γ) o) ∧
      ∀ j, (∀ o ∈ r.below (fun j => (subs j).solution (s j)) j,
          Models.satisfies (I (r.link j).context) o) ∧
        (subs j).Holds I (s j)

/-- Evidence for each obligation of a development. `J Γ` is the kind of the
evidence in the context `Γ`. -/
def Development.Evidence (J : ∀ Γ : Context F, Justification (Claim N Γ)) :
    {Γ : Context F} → {P : Problem Γ} → (D : Development N P) → D.Solutions → Type
  | Γ, _, .leaf P _, s => _root_.Evidence (J Γ) (Claim.ofLeaf P s)
  | Γ, _, .apply r subs, s =>
    _root_.Evidence (J Γ) (r.obligations fun j => (subs j).solution (s j)) ×
      ∀ j, _root_.Evidence (J (r.link j).context) (r.below (fun j => (subs j).solution (s j)) j) ×
        (subs j).Evidence J (s j)

section
variable {Γ : Context F}

/-- Evidence for an open problem. -/
def Development.Evidence.leaf {J : ∀ Γ : Context F, Justification (Claim N Γ)} {P : Problem Γ}
    {S : Solution Γ.K}
    (adequate : J Γ (.adequate P S)) (consistent : J Γ (.consistent P S)) :
    _root_.Evidence (J Γ) (Claim.ofLeaf P S) :=
  .cons adequate (.cons consistent .nil)

/-- Evidence for a use of `narrow`: for its three obligations (adequate, the
side claim about the part that moved, the side claim about the goal), and for
the development of the smaller problem. -/
def Development.Evidence.narrow [DependsOnScope Γ.signature (B Γ.signature) (F Γ.signature)]
    {J : ∀ Γ : Context F, Justification (Claim N Γ)}
    {G : Problem Γ} {D : Solution Γ.K}
    {removed : Finset Γ.diagram.Dom} {name : String} {W : Finset Γ.K}
    {scope : D.ScopeOK G}
    {W_scope : ∀ k ∈ W, ∀ p ∈ (Scope.scope (Γ.stmts k) : PhenSet Γ.signature),
      Γ.diagram.classOf (G.machine \ removed) p ∈ envReads}
    {sub : Development N (G.narrow D removed name W scope W_scope)} {s : sub.Solutions}
    {ok : N.narrowOK G (G.narrow D removed name W scope W_scope)}
    (adequate : J Γ (.adequate G D))
    (part : J Γ (.side (N.partSide G (G.narrow D removed name W scope W_scope))))
    (goal : J Γ (.side (N.goalSide G D)))
    (below : sub.Evidence J s) :
    (Development.narrow G D sub ok).Evidence J (fun _ => s) :=
  (.cons adequate (.cons part (.cons goal .nil)), fun _ => (.nil, below))

/-- Evidence for a use of `formalize`: evidence for each reading, and for the
development below it. -/
def Development.Evidence.formalize {J : ∀ Γ : Context F, Justification (Claim N Γ)}
    {H L : Problem Γ} {W R : List (Γ.K × Γ.K)} {D : Development N L} {s : D.Solutions}
    {machine : H.machine = L.machine}
    {toldW : H.W = (W.map Prod.fst).toFinset} {readW : L.W = (W.map Prod.snd).toFinset}
    {toldR : H.R = (R.map Prod.fst).toFinset} {readR : L.R = (R.map Prod.snd).toFinset}
    {can : ∀ p ∈ W ++ R, Rule.CanRead Γ p}
    (readings : _root_.Evidence (J Γ) (Rule.readings H (W ++ R) can))
    (below : D.Evidence J s) :
    (Development.formalize H L W R D machine toldW readW toldR readR can).Evidence J
      (fun _ => s) :=
  (readings, fun _ => (.nil, below))

end

/-- The evidence of a development, as evidence of a different kind. -/
def Development.Evidence.map {J J' : ∀ Γ : Context F, Justification (Claim N Γ)}
    (f : ∀ Γ c, J Γ c → J' Γ c) : {Γ : Context F} → {P : Problem Γ} →
    (D : Development N P) → (s : D.Solutions) → D.Evidence J s → D.Evidence J' s
  | Γ, _, .leaf _ _, _, e => _root_.Evidence.map (f Γ) e
  | Γ, _, .apply _ subs, s, e =>
    (_root_.Evidence.map (f Γ) e.1, fun j =>
      (_root_.Evidence.map (f _) (e.2 j).1, Development.Evidence.map f (subs j) (s j) (e.2 j).2))

section
variable (T : Context F → Type) [∀ Γ, DecidableEq (T Γ)] [∀ Γ : Context F, Models (Γ.Interp B) (T Γ)]
variable {J : ∀ Γ : Context F, Justification (Claim N Γ)}
variable [∀ Γ : Context F, Justifies (B := Γ.Interp B) (T Γ) (J Γ)]

/-- The items that the evidence trusts at each node. -/
def Development.trustedSets : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) →
    (s : D.Solutions) → D.Evidence J s → D.Sets T
  | Γ, _, .leaf _ _, _, e => _root_.Evidence.trusted (M := Γ.Interp B) (T Γ) e
  | Γ, _, .apply r subs, s, e => (_root_.Evidence.trusted (M := Γ.Interp B) (T Γ) e.1, fun j =>
      (_root_.Evidence.trusted (M := (r.link j).context.Interp B) (T _) (e.2 j).1,
        (subs j).trustedSets (s j) (e.2 j).2))

/-- The items that the evidence trusts, in groups. `T Γ` is the type of the
items in the context `Γ`. With proofs in Lean only, each group is empty. -/
def Development.trusted {Γ : Context F} {P : Problem Γ} (D : Development N P) (s : D.Solutions)
    (e : D.Evidence J s) : Groups (fun Γ => Finset (T Γ)) D.contexts :=
  Sets.groups D (D.trustedSets T s e)

variable [∀ Γ : Context F, JustifiesListed (B := Γ.Interp B) (T Γ) (J Γ)]

/-- The items that the evidence trusts at each node, as a list. -/
def Development.trustedLists : {Γ : Context F} → {P : Problem Γ} → (D : Development N P) →
    (s : D.Solutions) → D.Evidence J s → D.Lists T
  | Γ, _, .leaf _ _, _, e => _root_.Evidence.trustedList (M := Γ.Interp B) (T Γ) e
  | Γ, _, .apply r subs, s, e => (_root_.Evidence.trustedList (M := Γ.Interp B) (T Γ) e.1, fun j =>
      (_root_.Evidence.trustedList (M := (r.link j).context.Interp B) (T _) (e.2 j).1,
        (subs j).trustedLists (s j) (e.2 j).2))

theorem Development.trustedLists_toSets {Γ : Context F} {P : Problem Γ} (D : Development N P) :
    ∀ (s : D.Solutions) (e : D.Evidence J s),
      Lists.toSets D (D.trustedLists T s e) = D.trustedSets T s e := by
  induction D with
  | leaf P _ => exact fun _ e => _root_.Evidence.trustedList_toFinset _ e
  | apply r subs ih =>
    intro s e
    refine Prod.ext (_root_.Evidence.trustedList_toFinset _ e.1) (funext fun j => ?_)
    exact Prod.ext (_root_.Evidence.trustedList_toFinset _ (e.2 j).1) (ih j (s j) (e.2 j).2)

/-- The items that the evidence trusts, in groups, as lists. -/
def Development.trustedList {Γ : Context F} {P : Problem Γ} (D : Development N P) (s : D.Solutions)
    (e : D.Evidence J s) : Groups (fun Γ => List (T Γ)) D.contexts :=
  Lists.groups D (D.trustedLists T s e)

/-- The list of each group has the elements of the set of the group. -/
theorem Development.trustedList_toFinset {Γ : Context F} {P : Problem Γ} (D : Development N P)
    (s : D.Solutions) (e : D.Evidence J s) :
    (D.trustedList T s e).map (fun _ => List.toFinset) = D.trusted T s e :=
  (Lists.groups_toSets D _).trans (congrArg (Sets.groups D) (D.trustedLists_toSets T s e))

end

end
