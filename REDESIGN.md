# Gnomon: a redesign for simplicity

Status, 2026-12-06: **a design sketch. Nothing here is implemented.** No Lean
code in this document was compiled. The design comes from a read of the
current Gnomon code (see `REVIEW_2026-12-05.md` for what was read and what was
found). Each "not necessary" below is an estimate from that read.

Revised 2026-12-07: a problem now holds the class of each phenomenon (§5.1),
with no agents or domains; the step to a lower problem is one order condition
(§5.2); the realizability check is written out (§5.3, §6.1). `Dev.sound` now
has the descriptions of all levels as hypotheses (§5.2); before, it had the
root's W only, which was an error.

This document is written to be read without the review.

## 1. What Gnomon is for

Gnomon is a Lean 4 library for requirements engineering in the style of
Jackson, Zave, and Gunter, and of POSE (Hall, Rapanotti, Jackson).

- You name the **phenomena** of the world and the machine.
- You write **statements** about them: domain descriptions W, a specification
  S, and requirements R. A statement can be formal or informal.
- You show **W, S ⊢ R**, and then develop S down through more levels, until a
  proof or an external tool (VeriFast, for example) discharges it.
- You **explore** the statements with a bounded model finder (Alloy, for
  example).
- Lean's types record **what is proved and what is assumed**. A report lists
  all that is assumed.

## 2. Principles

1. **One judgment.** Each claim has the form "if the assumptions `A` hold, the
   formula `φ` is valid". Adequacy, consistency, readings of informal text,
   and tool results all have this form.
2. **Trust is data.** A signed claim is a member of `A`. A proved claim adds
   nothing to `A`. The list `A` of a development is computed from it.
3. **Each fact is stored one time.** The classification of phenomena comes
   from the problem boundary. Report rows come from the development tree.
4. **What you read is what is proved.** The meaning, the printed form, and the
   export of a statement are functions of one value.
5. **Check, do not prove, what is only display.** If a transform changes only
   how text looks, the tool checks its result at run time.

## 3. Layers

| Layer | Contents | Depends on |
| --- | --- | --- |
| 1. Logic | signatures, behaviours, statements, formulas, assumptions, the judgment | nothing |
| 2. Problems | problems, hygiene, falsifiers, developments, tool runs, soundness | 1 |
| 3. Trace semantics | traces, the expression language, LTL, environment models, the game | 1, 2 |
| 4. Exploration and reports | export, backends, the report walk | 1, 2, and a semantics |

Layers 1 and 2 do not know about traces, printing, or export.

## 4. Layer 1: Logic

### 4.1 Signatures and behaviours

```lean
structure Designation where
  says : String                 -- the recognition rule
  anchors : List Anchor := []   -- where it is, if it is in a file
  row : Option String := none   -- the register row that reviews it

structure Signature where
  Phen : Type
  Val : Phen → Type
  designation : Phen → Designation
  all : List Phen

abbrev PhenSet (Σ : Signature) := Σ.Phen → Bool
```

A signature says what there is to talk about. It does not say who controls or
who sees a phenomenon. That is the job of a problem (layer 2).

The logic must be able to say "this statement reads only these phenomena". For
that, the type of behaviours `μ` must supply one relation:

```lean
class Behaviour (Σ : Signature) (μ : Type) where
  sameOn : PhenSet Σ → μ → μ → Prop
  equiv : ∀ X, Equivalence (sameOn X)
  mono : X ⊆ Y → sameOn Y m m' → sameOn X m m'

def DependsOnly [Behaviour Σ μ] (X : PhenSet Σ) (p : μ → Prop) : Prop :=
  ∀ m m', Behaviour.sameOn X m m' → (p m ↔ p m')
```

`sameOn X m m'` means: `m` and `m'` are the same as far as the phenomena in
`X` are concerned. An observer who sees only `X` cannot tell them apart.

- For traces: at each instant, each phenomenon in `X` has the same value.
- For probability distributions on traces: the two distributions are equal
  after projection to `X`.

There is no law "the same on `X` and on `Y` gives the same on `X ∪ Y`". It is
true for traces and false for distributions.

### 4.2 Statements

```lean
class Formalism (Σ : Signature) (α : Type) (μ : outParam Type) [Behaviour Σ μ] where
  scope : α → PhenSet Σ
  sem : α → μ → Prop
  inScope : ∀ a, DependsOnly (scope a) (sem a)

inductive Stmt (Σ : Signature) (α : Type) where
  | formal (name : String) (body : α)
  | informal (name : String) (says : Designation) (scope : PhenSet Σ)
```

- `α` is the syntax of formal statements. The logic knows only that a body has
  a scope and a meaning.
- An informal statement has no meaning in Lean. An **interpretation** gives it
  one, and each claim is quantified over all interpretations:

```lean
structure Interpretation (Σ : Signature) (μ : Type) [Behaviour Σ μ] where
  meaning : (name : String) → (scope : PhenSet Σ) → { p : μ → Prop // DependsOnly scope p }

def Stmt.holds (I : Interpretation Σ μ) (s : Stmt Σ α) (m : μ) : Prop :=
  match s with
  | .formal _ body => Formalism.sem body m
  | .informal name _ scope => (I.meaning name scope).val m
```

Thus a proof can use an informal statement only as an opaque hypothesis with a
known scope.

### 4.3 Formulas

```lean
inductive Form (A : Type) where
  | atom (a : A)
  | tt
  | not (φ : Form A)
  | and (φ ψ : Form A)
  | imp (φ ψ : Form A)

def Form.Sat (v : A → Prop) : Form A → Prop
def Form.map (f : A → B) : Form A → Form B

abbrev Claim (Σ : Signature) (α : Type) := Form (Stmt Σ α)

def Claim.holds (I : Interpretation Σ μ) (φ : Claim Σ α) (m : μ) : Prop :=
  φ.Sat fun s => s.holds I m

def Claim.Valid (I : Interpretation Σ μ) (φ : Claim Σ α) : Prop := ∀ m, φ.holds I m
def Claim.Satisfiable (I : Interpretation Σ μ) (φ : Claim Σ α) : Prop := ∃ m, φ.holds I m
```

- The connectives are between statements, not inside them. `informal ↔ formal`
  is a formula. `□ (informal → ◇ formal)` is not, and that is intended.
- `or`, `iff`, and `all` (the conjunction of a list) are definitions.
- `Form` is parametric because the explorer uses the same formulas with
  exported names as atoms (`Form String`). The file for `Form` imports nothing
  from Gnomon.

### 4.4 Assumptions and the judgment

```lean
inductive Assumed (Σ : Signature) (α : Type) where
  | judgment (φ : Claim Σ α) (s : SignOff)          -- a signed entailment or reading
  | check (name : String) (s : SignOff)             -- a signed hygiene check
  | bounded (φ : Claim Σ α) (run : ExploreRun)      -- found valid within bounds only
  | toolRun (φ : Claim Σ α) (run : RunRecord)       -- an external tool's theorem
  | trust (c : TrustCond)                           -- a condition on a tool or its inputs
  | designation (symbol : String) (d : Designation) -- reviewed, has no truth value
  | classification (agent phenomenon : String)      -- a modelling decision
  | description (stmt : String)                     -- an entry of W, refutable by observation

def Assumed.hold (I : Interpretation Σ μ) : List (Assumed Σ α) → Prop

structure Shown (p : Interpretation Σ μ → Prop) where
  assumed : List (Assumed Σ α)
  proof : ∀ I, Assumed.hold I assumed → p I

abbrev Judge (φ : Claim Σ α) := Shown fun I => φ.Valid I
```

- `Assumed.hold` gives content to the items that have a formula (`judgment`,
  `bounded`, `toolRun`). The other items are true by definition. They are in
  the list because a person must review them.
- A proof in Lean is a `Shown` with `assumed := []`.
- A signed claim is a `Shown` whose `assumed` is that claim. No separate type
  for "proved or signed" is necessary.
- A **reading** is `Assumed.judgment (informal ↔ formal) s`. In Jackson's
  terms it is a signed assertion, not a definition and not a designation: the
  two sides each have their own meaning. Two theorems are wanted and not yet
  proved: a set of readings with distinct informal sides is consistent, and a
  claim proved with readings can be restated without the informal atoms.
- The kinds stay distinct because each needs a different review. A designation
  is checked for recognizability. A description is refuted by observation. A
  reading is judged for fidelity to the text.

## 5. Layer 2: Problems and developments

### 5.1 Problems

A problem holds the class of each phenomenon at its boundary. The classes are
those of Gunter et al., ordered by distance from the machine:

```lean
inductive Class where
  | eh   -- the environment controls it; hidden from the machine
  | ev   -- the environment controls it; the machine sees it
  | sv   -- the machine controls it; the environment sees it
  | sh   -- the machine controls it; hidden from the environment
  deriving DecidableEq, Fintype

instance : LinearOrder Class     -- eh < ev < sv < sh

structure Described (Σ : Signature) (α : Type) where
  stmt : Stmt Σ α
  falsifiers : List Falsifier       -- how it can be shown false

structure Problem (Σ : Signature) (α : Type) where
  cls : Σ.Phen → Class
  W : List (Described Σ α)
  R : List (Stmt Σ α)
  W_scope : ∀ w ∈ W, w.stmt.scope ⊆ (fun p => cls p ≠ .sh) := by decide
  R_scope : ∀ r ∈ R, r.scope ⊆ (fun p => cls p ≠ .sh) := by decide
  distinct : (W.map (·.stmt.name) ++ R.map (·.name)).Nodup := by decide

/-- What a specification can read: `ev` and `sv`. -/
def Problem.interface (P : Problem Σ α) : PhenSet Σ :=
  fun p => P.cls p = .ev || P.cls p = .sv
```

- **W and R read all except `sh`.** A requirement can be about phenomena that
  are hidden from the machine (`eh`). It cannot be about the machine's private
  state.
- **The classes are data in the problem, not part of the signature.** All
  statements have a meaning on behaviours of the full signature. A statement
  does not change when the boundary moves.
- **The proofs are by `decide`.** This needs `scope` to compute. Do not use
  `native_decide`: it adds the compiler to the trusted base. When a proof
  fails, a function `Problem.offenders` should list the statement and the
  phenomenon.
- **Scope is not control.** The scope proof says what a statement can mention.
  It cannot say that S does not constrain an `ev` phenomenon, or that W does
  not constrain an `sv` phenomenon. That is the realizability check (§5.3).

**No agents and no domains.** An earlier version of this design gave each
phenomenon an owner domain and gave each domain a set of phenomena that it
sees, and computed the classes from that. No definition in layers 1 to 3 needs
it: the scope checks, the step to a lower problem, soundness, and
realizability all use `cls` only. What domains would add is finer checks on
the structure of W: a scope check for each description against its own domain,
and a game with one player for each domain. If a case study needs these, a
context diagram can be added as a function that computes `cls` for each
boundary. `Problem` does not change.

### 5.2 Developments

To move the boundary in, no phenomenon's class can increase:

```lean
/-- The boundary of `child` is inside the boundary of `parent`. -/
def Inward (parent child : Σ.Phen → Class) : Prop :=
  ∀ p, child p ≤ parent p
```

| Class in the parent | Possible classes in the child |
| --- | --- |
| `eh` | `eh` |
| `ev` | `eh`, `ev` |
| `sv` | `eh`, `ev`, `sv` |
| `sh` | any |

The table says three things. What the environment controls stays with the
environment. What the environment sees stays visible to it. The smaller
machine sees no more of the outside than the larger machine did. The last row
is where a new interface comes from: a phenomenon that was internal to the old
machine is now between the platform and the new machine.

One lemma follows. The parent's S reads no `sh` phenomenon of the parent, so
it reads none of the child, and S is a legal R for the child. The same is true
for the parent's W. So each description stays in scope at each lower boundary,
and the hypotheses of the final theorem are in scope at the last one.

```lean
inductive Dev : Problem Σ α → Type where
  | specify (S : List (Stmt Σ α))
      (S_scope : ∀ s ∈ S, s.scope ⊆ P.interface := by decide)
      (adequate : Judge (P.adequacy S))     -- W ∧ S → R
      (checks : Hygiene P S)
      (next : Dev (P.build S)) : Dev P
  | expand (cls : Σ.Phen → Class) (inward : Inward P.cls cls := by decide)
      (platform : List (Described Σ α))
      (platform_scope : ∀ w ∈ platform, w.stmt.scope ⊆ (fun p => cls p ≠ .sh) := by decide)
      (next : Dev (P.inside cls inward platform platform_scope)) : Dev P
  | attest (run : ToolRun P) (rest : Dev (P.without run.discharges)) : Dev P
  | leave : Dev P                            -- the rest is an assumption on the machine

def Dev.open : Dev P → List (Stmt Σ α)     -- requirements left at the leaves
def Dev.assumed : Dev P → List (Assumed Σ α)

/-- The platform descriptions that the steps below `P` add. -/
def Dev.platforms : Dev P → List (Described Σ α)
  | .specify _ _ _ _ next =>
      next.platforms
  | .expand _ _ platform _ next =>
      platform ++ next.platforms
  | .attest _ rest =>
      rest.platforms
  | .leave =>
      []

/-- The result of a development: the descriptions of all levels, with what
is left open, give the root's requirement. -/
def Dev.claim (d : Dev P) : Claim Σ α :=
  .imp (.all ((P.W ++ d.platforms).map (.atom ·.stmt) ++ d.open.map .atom)) (.all (P.R.map .atom))

theorem Dev.sound (d : Dev P) (I : Interpretation Σ μ) :
    Assumed.hold I d.assumed → d.claim.Valid I
```

**The problems of the steps.**

| Step | Next problem | Its W | Its R |
| --- | --- | --- | --- |
| `specify S` | `P.build S` | `P.W` | `S` |
| `expand cls platform` | `P.inside …` | `platform` | `P.R` |

- **The child of `expand` does not have the parent's W.** This is the
  reference model of Gunter et al.: the obligation for the implementer is
  M, P ⊢ S, with the platform M and the program P, and with no W. The
  specification is the full contract. If S holds only under an assumption on
  the environment, that assumption is written in S.
- **A child can repeat entries of the parent's W** in `platform`. That is
  weakening, and it is permitted.
- **The hypotheses collect in the result, not in the child.** Each step is a
  cut: from W, S ⊢ R and M, S' ⊢ S you get W, M, S' ⊢ R. So `Dev.claim` has
  the root's W and the platform of each `expand` step. With two levels it is
  `P.W ++ M ++ S' ⊢ R`.

**The proof of `Dev.sound`** is by induction on `d`:

- `specify`: `adequate` gives `P.W ∧ S → R`. The induction hypothesis for
  `next` gives `P.W ∧ next.platforms ∧ next.open → S`. Cut on S.
- `expand`: the induction hypothesis gives
  `platform ∧ next.platforms ∧ next.open → P.R`. Add `P.W` by weakening.
- `attest`: the tool's formula, which is in `assumed`, gives the discharged
  requirements from W. Cut on them.
- `leave`: `open` is `P.R`, so the claim is `P.W ∧ P.R → P.R`.

- `specify` reduces R to S. The next problem, `P.build S`, has the same
  boundary and has S as its requirement.
- `expand` moves the boundary in. The machine becomes a platform, whose
  descriptions are the W of the new problem, and a smaller machine. `P.inside`
  gets the scope proof for R from the lemma above.
- `attest` hands some requirements to an external tool. The tool's theorem and
  its trust conditions go into `assumed`.
- `leave` stops. What remains is in `Dev.open`.
- `Dev.claim` is the only statement of the result. For a development with one
  `specify` and `leave`, it is the plain "W, S ⊢ R".
- A development is a chain. Two sibling machines that are developed in
  parallel are not supported. That step needs each sibling to assume the
  other's specification, and it is not sound in general.

`Dev.assumed` is a recursion in which each step adds only what it introduces,
and the root adds what the problem brings:

```lean
def Problem.given (P : Problem Σ α) : List (Assumed Σ α) :=
  Σ.all.map (fun p => .designation (name p) (Σ.designation p))
    ++ Σ.all.map (fun p => .classification (name p) (P.cls p))
    ++ P.W.map (fun d => .description d.stmt.name)
    ++ (informalOf (P.W.map (·.stmt) ++ P.R)).map (fun (n, d) => .designation n d)

def Dev.added : Dev P → List (Assumed Σ α)
  | .specify S _ adequate checks next =>
      adequate.assumed
        ++ checks.assumed
        ++ (informalOf S).map (fun (n, d) => .designation n d)
        ++ next.added
  | .expand cls _ platform _ next =>
      platform.map (fun d => .description d.stmt.name)
        ++ (changed P.cls cls).map (fun p => .classification (name p) (cls p))
        ++ next.added
  | .attest run rest =>
      .toolRun run.claim run.record
        :: run.trust.map .trust
        ++ run.designations.map (fun (p, d) => .designation p d)
        ++ rest.added
  | .leave =>
      []

def Dev.assumed (d : Dev P) : List (Assumed Σ α) :=
  P.given ++ d.added
```

- A report needs to know which step uses an item, so the real function should
  return each item with the path of its step.
- One sign-off used in two steps appears two times. The report merges them.
- `adequate.assumed` is what the author of the proof declared. It can be
  longer than necessary. It cannot be too short, because the proof has only
  the listed items as hypotheses.
- A classification is a modelling decision. One entry needs special review: a
  phenomenon that is `ev` at a deep boundary and was `ev` at the top. It
  claims that the deep machine reads a world phenomenon exactly and at once.
  The alternative is a new phenomenon for the platform's image of it, and a
  description in W that relates the two.

The exact shape of the constructors is the least certain part of this
document. The current code has three (`case`, `expand`, `attest`), and the
split above was not tested on an example.

### 5.3 Hygiene and falsifiers

```lean
structure Hygiene (P : Problem Σ α) (S : List (Stmt Σ α)) where
  consistent : Shown fun I => (P.consistency S).Satisfiable I   -- W ∧ S
  nonVacuous : Shown fun I => (P.nonVacuity).Satisfiable I      -- W ∧ ¬R
  realizable : Shown fun I =>
    Realizability.Realizable P.cls (fun m => P.holdsW I m) (fun m => Stmts.holds I S m)
  layered : Shown fun _ => P.layeredCheck S = true
```

- **Consistency and non-vacuity are formulas**, so the explorer can find
  witnesses for them with no special code.
- **Realizability is semantic.** It says that W never needs the machine's
  cooperation, and that the machine can satisfy S for all behaviour of the
  environment that W permits. It is a property of the meanings and of who
  controls each phenomenon, so a class supplies it for each semantics:

```lean
class Realizability (Σ : Signature) (μ : Type) where
  Realizable : (cls : Σ.Phen → Class) → (W S : μ → Prop) → Prop
```

  The instance for traces is a game between two players (§6.1). It uses `cls`
  only.
- **A statement with an informal part** must be realizable for an arbitrary
  meaning of that part. That is usually impossible to prove, so the field is
  then closed by a sign-off.
- **Falsifiers.** `Refutable` is also supplied by the semantics. An observer
  is a set of phenomena that it can see.
- **`layered`** is an optional style check: R at the top boundary reads only
  `eh` phenomena, or the exception is signed.

### 5.4 Tool runs

A `ToolRun` records what the tool was given and what it proved:

- the statements of S it discharges;
- what the tool assumed, transcribed, and a Lean proof that W gives it;
- one `Designation` for each phenomenon it reads, in the terms of the tool's
  artefact, with anchors into the files;
- the trust conditions and the trusted items (contracts, axioms);
- the run record (command, versions, hashes).

A check becomes possible: each phenomenon in the scope of what a run assumes
or discharges has a designation in that run.

## 6. Layer 3: Trace semantics

- **Behaviours.** `Trace Σ := Nat → Snap Σ`, with
  `sameOn X t t' := ∀ n, ∀ p ∈ X, t n p = t' n p`.
- **One expression language.** A typed, deep-embedded `Expr Σ X τ`, indexed by
  the scope `X`. It has two interpreters: `eval` gives the Lean value, and
  `export` gives the untyped form for tools. One theorem relates them.
- **Real syntax.**

```lean
inductive TraceStmt (Σ : Signature) where
  | ltl (φ : Ltl Σ X)
  | env (e : EnvModel Σ X)
  | prop (text : String) (p : Trace Σ → Prop) (h : DependsOnly X p)
```

  The `Formalism` instance is one function by cases. `DependsOnly` for `ltl`
  and `env` is one theorem for each language, because the syntax is indexed by
  scope. The `prop` case is the only one whose text is not derived from its
  meaning. Reports mark it.
- **The game.** Realizability and refutability by an observer are defined
  here (§6.1). This theory is difficult and it stays.

### 6.1 The game

The first half below is the current `TraceProp.WellSeparated`
(`Gnomon/Trace/Checks/WellSeparated.lean`), moved to full-signature
snapshots. The second half is new: the current code has no realizability
check for S.

A snapshot gives a value to each phenomenon. The classes divide it in two
moves:

```lean
/-- Values for the phenomena that the environment controls (`eh`, `ev`). -/
abbrev EnvMove (cls : Σ.Phen → Class) := (p : Σ.Phen) → cls p ≤ .ev → Σ.Val p

/-- Values for the phenomena that the machine controls (`sv`, `sh`). -/
abbrev MachMove (cls : Σ.Phen → Class) := (p : Σ.Phen) → .sv ≤ cls p → Σ.Val p

def Snap.join (e : EnvMove cls) (o : MachMove cls) : Snap Σ

/-- What the machine can see of a snapshot: all except `eh`. -/
def Snap.machView (cls : Σ.Phen → Class) (s : Snap Σ) : MachView cls

/-- The environment moves first, from the history of complete instants. -/
abbrev EnvStrategy (cls) := List (Snap Σ) → EnvMove cls

/-- The machine answers. It sees its view of the history and the visible
part of the environment's present move. -/
abbrev MachStrategy (cls) := List (MachView cls) → EnvView cls → MachMove cls

/-- The behaviour that continues history `h` under the two strategies. -/
def play (h : List (Snap Σ)) (σ : EnvStrategy cls) (μ : MachStrategy cls) : Trace Σ

/-- The history `h` can be continued to a behaviour in `P`. -/
def Extendable (P : Trace Σ → Prop) (h : List (Snap Σ)) : Prop :=
  ∃ t, P t ∧ ∀ i (hi : i < h.length), t i = h[i]
```

The order of moves is that of GR(1), as in the current code: at each instant
the environment moves, and then the machine answers with that move in view.

```lean
/-- W: if the environment makes a move that `P` permits for some answer of the
machine, then it can keep `P` true for all answers, now and later. -/
def WellSeparated (cls : Σ.Phen → Class) (P : Trace Σ → Prop) : Prop :=
  ∀ (h : List (Snap Σ)) (e : EnvMove cls),
    (∃ o, Extendable P (h ++ [Snap.join e o])) →
    ∀ o', ∃ σ : EnvStrategy cls, ∀ μ : MachStrategy cls,
      P (play (h ++ [Snap.join e o']) σ μ)

/-- S: the machine has a strategy that satisfies `S` on each play that
satisfies `W`. -/
def Implementable (cls : Σ.Phen → Class) (W S : Trace Σ → Prop) : Prop :=
  ∃ μ : MachStrategy cls, ∀ σ : EnvStrategy cls,
    W (play [] σ μ) → S (play [] σ μ)

instance : Realizability Σ (Trace Σ) where
  Realizable cls W S := WellSeparated cls W ∧ Implementable cls W S
```

- **The machine's strategy must not see `eh`.** If it could, a specification
  that depends on hidden phenomena would pass. The current code gives the
  machine's strategy the full history. That is safe for well-separation, where
  the machine is the adversary. It would be unsound for `Implementable`.
- **The two halves need each other.** `Implementable` alone has a known
  weakness: the machine can win by making W false. Well-separation of W closes
  it, because the environment can then keep W true for all machine behaviour
  (Maoz and Ringert, *On Well-Separation of GR(1) Specifications*, FSE 2016).
- **Proof principles.** For well-separation, give one environment strategy, or
  one memoryless response function, as the current file does. For
  `Implementable`, give the machine strategy. For most specifications it is
  the program's control flow.
- **Example (HelloWorld).** The specification "write `h`, then `i`, then
  nothing" is implementable by a strategy that ignores its inputs.
  `○ (ok = true)` is in scope for S and is not implementable: the environment
  controls `ok`, and the `stdout` description permits `false`.
- **A syntactic check can be sufficient.** Some forms are well-separated by
  construction, such as an environment model whose step constrains only the
  next values of environment phenomena. The current causal lint is a check of
  this type. It is not complete, so the game stays the definition.

## 7. Layer 4: Exploration and reports

```lean
class Render (α : Type) where
  doc : α → Doc

class Exportable (α : Type) where
  export : α → Option Export
```

- **Exploration.** A query is a `Claim` and a question: "valid?" or
  "satisfiable?". The explorer puts each statement in a table, gives it a
  name, and sends the formula with those names (`Form String`) to the backend.
  A counterexample comes back as values for the atoms, and Lean evaluates each
  instance to check the backend's answer.
- **A bounded result is evidence.** It becomes `Assumed.bounded`, with its
  bounds, if a development uses it in place of a proof.
- **Reports.** `Dev.report : Dev P → Json` is one walk of the tree. To attach
  the name of each Lean theorem, the evidence carries it (an elaborator
  `shown% thm`), so no second walk and no join by position is necessary.
- **Renderers.** They read the JSON. One plain text printer stays in Lean for
  `#guard_msgs`.
- **The register.** The external register of reviews is compared with
  `Dev.assumed` only.

## 8. What is not necessary any more

| Today | In this design |
| --- | --- |
| `Vocab` with `cls` and `layer`; `Vocab.reclass`; `Trace/Reclass.lean`; the rebase functions | a signature, and `cls` in `Problem` |
| `Decomposition` (controller, observers, derived classes); `world_mono` | `Inward`: `child p ≤ parent p` |
| `Syn` (a record of text and meaning), `Clause`, `Embed`, `Scoped`, `Footprint` | `Formalism` with three fields; `TraceStmt` |
| `Judgment`, `Blessing`, `Entails B Γ Δ`, `Evidence` | `Claim`, `Assumed`, `Shown` |
| `Goal`, `Group`, `addDomain`, `addSpec`, `addReq`, the partial `expand` | `Form String` and `Form.map` |
| `Adequate`, `Case`, `Problem.Claim`, flat `Attested` | `Dev.claim` |
| `Vocab.designation`, the attestation's `Designation`, `InformalAtom` | one `Designation` |
| `residual`, `unchecked`, the blessings table, the trust rows, each on its own path | `Dev.assumed` |
| `Tm`, `Expr`, `IR.E` | `Expr` with two interpreters |
| `Hoist.lean` (proofs about a display transform) | a run-time check |
| two report walks joined by position; three renderers | one walk; renderers read JSON |

## 9. What becomes more difficult, and what is not known

- **`Dev.sound` for an arbitrary `μ`.** Today the trace instance does part of
  this work. With full-signature behaviours the proof is possibly pure logic,
  but I did not write it.
- **The game on full-signature behaviours.** §6.1 states it. No theorem about
  it was proved, and the proof principles of the current file were not moved.
- **`Implementable` is new.** It was not tried on an example. Two points need
  care: the exact view of the machine's strategy, and whether "W implies S on
  each play" is the right relative form.
- **Descriptions that constrain each other.** With two players, a description
  of one environment domain can constrain what a different environment domain
  controls, and no check finds it.
- **Export correctness.** One language with two interpreters needs one
  theorem that relates them, for all constructors.
- **Names in backend output.** Alloy output today has named predicates for
  groups such as D. A `Form` has no names. Either `Form` gets a display label,
  or the output is less readable.
- **Laws of `Behaviour`.** `equiv` and `mono` are enough for layer 1. Layer 2
  possibly needs more.
- **A probabilistic semantics.** It fits `Behaviour` and `Formalism`. It does
  not fit realizability or falsifiers as they are for traces. A development
  with a probabilistic requirement above a deterministic specification needs a
  step that changes `μ`, and that step is not in this design.
- **The HS case study.** It uses the current API. Its code was not read for
  this design.

## 10. First steps

1. Write layer 1 in full, with the lemmas for `Form` and `Shown`.
2. Write `Problem`, `Dev`, and `Dev.sound` for an abstract `μ`. This shows
   early if the constructors of §5.2 are correct.
3. Write the minimum of layer 3: traces, `Expr`, LTL, and environment models,
   with no game.
4. Port the HelloWorld example. Compare its report with the current one.
5. Port one layered example with a tool run. Then decide on the rest.
