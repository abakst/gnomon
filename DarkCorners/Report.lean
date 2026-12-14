import DarkCorners.Core
import DarkCorners.Problems
import DarkCorners.Evidence
import DarkCorners.Trace
import DarkCorners.ContractVerifier
import Lean.Data.Json

/-!
# Reports

`X.report title` is a completed development as text, for a reviewer.
`X.reportJson title` is the same data as JSON, for `viewer/index.html`, which
shows the tree with levels that open and close. A report has:

- the review: all that a person must accept, in one place. It has a part
  for each kind of reviewer:
  1. the model, for the experts of the domain: the designations, the
     requirements, and the domain knowledge of each level;
  2. the programs and the platform, for the experts of the software: what
     each program implements, what the tool assumed about the platform, and
     the part of the specification that has no implementation;
  3. the trust: the results of the tools, and the claims that the evidence
     trusts and nobody proves;
  4. what Lean checked, which needs no review;
- the phenomena;
- the problem at which the development starts, the problem that it proves,
  and the domain knowledge that the second has and the first does not have;
- the tree of the development: each cut, and each claim with its `W`, `S` and
  `R`, and its evidence.

A formula is printed with the usual symbols (`DarkCorners.IR.pretty`). The
JSON also has each formula in the form for tools, in the field `sexpr`.

A statement has the name of its key (`DarkCorners.KeyName`). A set of keys is
printed in the order in which the set was made. Two equal sets can have two
orders.

The report does not name the theorems that prove the claims. For that, a
program must read the Lean terms.
-/

open DarkCorners

namespace Report

open Lean (Json)

/-! ## Formulas as text -/

open DarkCorners (IR)

/-- A formalism whose formulas a report can print: each formula as a term
(`DarkCorners.IR`). -/
class Render (A : Type) where
  ir : A → IR

/-- The width of a printed formula. -/
def width : Nat := 90

/-- A formula as text for a reviewer. It can have more than one line. -/
def pretty {A : Type} [Render A] (a : A) : String :=
  (Render.ir a).pretty width

/-- An LTL formula as a term. `Ltl.or` and `Ltl.implies` are found again from
their definitions. -/
def ltlIR {Sig : Signature} : Ltl Sig → IR
  | .action a => a.term
  | .not (.and (.not φ) (.not ψ)) => .app "or" [ltlIR φ, ltlIR ψ]
  | .not (.and φ (.not ψ)) => .app "=>" [ltlIR φ, ltlIR ψ]
  | .not φ => .app "not" [ltlIR φ]
  | .and φ ψ => .app "and" [ltlIR φ, ltlIR ψ]
  | .next φ => .app "next" [ltlIR φ]
  | .always φ => .app "always" [ltlIR φ]
  | .eventually φ => .app "eventually" [ltlIR φ]
  | .weakUntil φ ψ => .app "unless" [ltlIR φ, ltlIR ψ]

instance {Sig : Signature} : Render (Ltl Sig) where
  ir := ltlIR

instance {Sig : Signature} {A : Type} [Render A] : Render (Statement Sig A) where
  ir
    | .informal i => .app "informal" [.var i.name, .lit (repr i.designation.description).pretty]
    | .formal f => Render.ir f

def formulaIR {A : Type} [Render A] : Formula A → IR
  | .atom a => Render.ir a
  | .tt => .lit "true"
  | .not p => .app "not" [formulaIR p]
  | .implies p q => .app "=>" [formulaIR p, formulaIR q]
  | .and p q => .app "and" [formulaIR p, formulaIR q]
  | .or p q => .app "or" [formulaIR p, formulaIR q]

instance {A : Type} [Render A] : Render (Formula A) where
  ir := formulaIR

/-! ## Parts of a report -/

unsafe def phenomenaImpl (Sig : Signature) : List Sig.Phenomenon :=
  Quot.unquot (Finset.univ : Finset Sig.Phenomenon).val

/-- The phenomena of a signature, as a list. A program can calculate it. A
proof cannot use it. -/
@[implemented_by phenomenaImpl]
opaque phenomena (Sig : Signature) : List Sig.Phenomenon

unsafe def keysImpl {K : Type} (ks : Finset K) : List K :=
  Quot.unquot ks.val

/-- The keys of a set, as a list, in the order in which the set was made. A
program can calculate it. A proof cannot use it. -/
@[implemented_by keysImpl]
opaque keys {K : Type} (ks : Finset K) : List K

def className : Class → String
  | .eh => "eh"
  | .ev => "ev"
  | .sv => "sv"
  | .sh => "sh"

/-- A tree of text: a label, lines below the label, and subtrees. -/
inductive Tree where
  | node (label : String) (body : List String) (children : List Tree)

partial def Tree.lines : Tree → List String
  | .node label body children =>
    let n := children.length
    let below := body.map ((if n == 0 then "  " else "│   ") ++ ·)
    let kids := children.zipIdx.flatMap fun (c, k) =>
      let last := k + 1 == n
      match c.lines with
      | [] => []
      | l :: ls =>
        ((if last then "└── " else "├── ") ++ l) ::
          ls.map ((if last then "    " else "│   ") ++ ·)
    label :: (below ++ kids)

/-- A certificate that a report can show in detail: its parts as JSON. It
gets the function that shows a statement of a key. The default is no
detail. -/
class Detailed (K C : Type) where
  detail : (K → Json) → C → Json

instance (priority := low) {K C : Type} : Detailed K C where
  detail := fun _ _ => Json.null

/-- A source of evidence that a report can describe: as one line of text, and
as JSON. The JSON has the field `source`. -/
class Described {X : Type} (J : Justification X) where
  describe : {x : X} → J x → String
  json : {x : X} → J x → Json

/-- A type of trusted items that a report can show: as lines of text, and as
JSON. -/
class Trusted (T : Type) where
  lines : T → List String
  json : T → Json

instance {B X : Type} [Models B X] : Described (ByProof B (X := X)) where
  describe := fun _ => "proof in Lean"
  json := fun _ => Json.mkObj [("source", "proof")]

instance {X : Type} : Described (ByText (A := X)) where
  describe := fun {x} (j : ByText x) => "text: " ++ (show String from j)
  json := fun {x} (j : ByText x) =>
    Json.mkObj [("source", "text"), ("text", (show String from j))]

instance {X : Type} {J₁ J₂ : Justification X} [Described J₁] [Described J₂] :
    Described (fun x => J₁ x ⊕ J₂ x) where
  describe := fun j =>
    match j with
    | .inl j₁ => Described.describe j₁
    | .inr j₂ => Described.describe j₂
  json := fun j =>
    match j with
    | .inl j₁ => Described.json j₁
    | .inr j₂ => Described.json j₂

instance {T₁ T₂ : Type} [Trusted T₁] [Trusted T₂] : Trusted (T₁ ⊕ T₂) where
  lines := fun t =>
    match t with
    | .inl t₁ => Trusted.lines t₁
    | .inr t₂ => Trusted.lines t₂
  json := fun t =>
    match t with
    | .inl t₁ => Trusted.json t₁
    | .inr t₂ => Trusted.json t₂

section
variable {Sig : Signature} {A : Type} [Scope Sig A] [Render A]
variable {K : Type} [DecidableEq K] [KeyName K]
variable (stmts : Table K (Stmt Sig A))

/-- The names of a set of statements. -/
def names (ks : Finset K) : String :=
  "[" ++ ", ".intercalate ((keys ks).map KeyName.name) ++ "]"

/-- A statement: its name and text, then its formula. -/
def stmtLines (k : K) : List String :=
  s!"{KeyName.name k}: {(stmts k).text}" ::
    ((pretty (stmts k).statement).splitOn "\n").map ("    " ++ ·)

/-- A set of statements with a title. -/
def stmtSection (title : String) (ks : Finset K) : List String :=
  if (keys ks).isEmpty then [s!"{title}: (none)"]
  else s!"{title}:" :: (keys ks).flatMap fun k => (stmtLines stmts k).map ("  " ++ ·)

variable {stmts}

/-- A problem on one line. -/
def sequent (P : Problem stmts) : String :=
  s!"{names P.W}, {names P.S} ⊢ {names P.R}"

/-- The class of each phenomenon in a problem. -/
def classesLine (P : Problem stmts) : String :=
  "phenomena: " ++ ", ".intercalate ((phenomena Sig).map fun p =>
    s!"{Sig.phenomenonName p} {className (P.phenomenonClass p)}")

/-! ### JSON -/

variable (stmts) in
def stmtJson (k : K) : Json :=
  Json.mkObj [
    ("name", KeyName.name k),
    ("text", (stmts k).text),
    ("formula", pretty (stmts k).statement),
    ("sexpr", (Render.ir (stmts k).statement).render)]

variable (stmts) in
def stmtsJson (ks : List K) : Json :=
  Json.arr (ks.map (stmtJson stmts)).toArray

def problemJson (P : Problem stmts) : Json :=
  Json.mkObj [
    ("name", P.name),
    ("classes", Json.arr ((phenomena Sig).map fun p => Json.mkObj [
      ("phenomenon", Sig.phenomenonName p),
      ("class", className (P.phenomenonClass p))]).toArray),
    ("W", stmtsJson stmts (keys P.W)),
    ("S", stmtsJson stmts (keys P.S)),
    ("R", stmtsJson stmts (keys P.R))]

/-! ### Evidence and trusted items over a table -/

instance {C : Type} [Certificate K C] [Detailed K C] :
    Described (ByCertificate (stmts := stmts) C) where
  describe := fun j => "certificate: " ++ Certificate.describe j.certificate
  json := fun j =>
    Json.mkObj [
      ("source", "certificate"),
      ("description", Certificate.describe j.certificate),
      ("complete", Certificate.complete j.certificate),
      ("assumed", stmtsJson stmts (keys (Certificate.assumed j.certificate))),
      ("proved", stmtsJson stmts (keys (Certificate.proved j.certificate))),
      ("detail", Detailed.detail (stmtJson stmts) j.certificate)]

/-- The result of a tool: what it assumed and what it proved, by name. -/
instance {C : Type} [Certificate K C] : Trusted (ToolResult stmts C) where
  lines := fun r => [
    s!"result of the tool: {Certificate.describe r.certificate}",
    s!"    {names (Certificate.assumed r.certificate)} ⊢ {names (Certificate.proved r.certificate)}"]
  json := fun r =>
    Json.mkObj [
      ("kind", "tool-result"),
      ("description", Certificate.describe r.certificate),
      ("complete", Certificate.complete r.certificate),
      ("assumed", stmtsJson stmts (keys (Certificate.assumed r.certificate))),
      ("proved", stmtsJson stmts (keys (Certificate.proved r.certificate)))]

/-- A realizability claim: the name of its problem. -/
instance : Trusted (RealizabilityClaim stmts) where
  lines := fun c => [s!"realizable: {c.problem.name}"]
  json := fun c =>
    Json.mkObj [("kind", "realizable"), ("problem", problemJson c.problem)]

/-- The certificate of a contract verifier, with the readings of each
function. -/
instance : Detailed K (VerifierCertificate K) where
  detail := fun stmt c =>
    let list (ks : List K) : Json := Json.arr (ks.map stmt).toArray
    let reading (r : FunctionReading K) : Json := Json.mkObj [
      ("function", r.function),
      ("atCall", list r.atCall),
      ("afterCall", list r.afterCall)]
    Json.mkObj [
      ("kind", "contract-verifier"),
      ("context", list c.context),
      ("entryProved", Json.arr (c.entry_proved.map reading).toArray),
      ("externAssumed", Json.arr (c.extern_assumed.map reading).toArray),
      ("other", Json.arr (c.other.map fun (label, k) =>
        Json.mkObj [("label", label), ("statement", stmt k)]).toArray)]

end

end Report

/-! ## The tree of a development

`T` is the type of the items that the evidence for adequacy trusts. -/

section
variable {Sig : Signature} {A B : Type} [Scope Sig A] [Behavior Sig B] [Models B A]
variable {K : Type} [DecidableEq K] [KeyName K] {stmts : Table K (Stmt Sig A)}
variable {Jₚ : Justification (Problem stmts)} {Jᵣ : Justification (RealizabilityClaim stmts)}
variable [Report.Render A] [Report.Described Jₚ] [Report.Described Jᵣ]
variable (T : Type) [DecidableEq T] [Models (Structure Sig B) T] [Report.Trusted T]
variable [Justifies (B := Structure Sig B) T Jₚ]
variable [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]

open Report in
/-- The tree of a development. Each node has the name of its problem. -/
def Development.tree {top P : Problem stmts} (d : Development B Jₚ Jᵣ top P) : Tree :=
  match d with
  | Development.claim P _ _ realizable adequate =>
    let trustedₚ := keys (Justifies.trusted (B := Structure Sig B) (T := T) adequate)
    let trustedᵣ := keys
      (Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim stmts) realizable)
    let body :=
      [classesLine P] ++
      stmtSection stmts "W" P.W ++
      stmtSection stmts "S" P.S ++
      stmtSection stmts "R" P.R ++
      [s!"adequate: {Described.describe adequate}"] ++
      (if trustedₚ.isEmpty then [] else
        "  trusts:" :: trustedₚ.flatMap fun t => (Trusted.lines t).map ("    " ++ ·)) ++
      [s!"realizable: {Described.describe realizable}"] ++
      (if trustedᵣ.isEmpty then [] else
        "  trusts:" :: trustedᵣ.flatMap fun c => (Trusted.lines c).map ("    " ++ ·))
    .node s!"claim {P.name}: {sequent P}" body []
  | Development.expand name P₁ P₂ _ subproblem d₁ d₂ =>
    let P := Problem.cut name P₁ P₂ subproblem
    .node s!"cut {P.name} on {names P₁.S}: {sequent P}" [] [d₁.tree, d₂.tree]

open Report Lean in
/-- The tree of a development as JSON. -/
def Development.treeJson {top P : Problem stmts} (d : Development B Jₚ Jᵣ top P) : Json :=
  match d with
  | Development.claim P _ _ realizable adequate =>
    let trustedₚ := keys (Justifies.trusted (B := Structure Sig B) (T := T) adequate)
    let trustedᵣ := keys
      (Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim stmts) realizable)
    Json.mkObj [
      ("kind", "claim"),
      ("problem", problemJson P),
      ("adequate", Json.mkObj [
        ("evidence", Described.json adequate),
        ("trusted", Json.arr (trustedₚ.map Trusted.json).toArray)]),
      ("realizable", Json.mkObj [
        ("evidence", Described.json realizable),
        ("trusted", Json.arr (trustedᵣ.map Trusted.json).toArray)])]
  | Development.expand name P₁ P₂ _ subproblem d₁ d₂ =>
    Json.mkObj [
      ("kind", "cut"),
      ("on", stmtsJson stmts (keys P₁.S)),
      ("problem", problemJson (Problem.cut name P₁ P₂ subproblem)),
      ("children", Json.arr #[d₁.treeJson, d₂.treeJson])]

/-- The claims of a development, each with the name of its problem and the
items that its evidence trusts: for adequacy, and for realizability. -/
def Development.trustUses {top P : Problem stmts} (d : Development B Jₚ Jᵣ top P) :
    List (String × List T × List (RealizabilityClaim stmts)) :=
  match d with
  | Development.claim P _ _ realizable adequate =>
    [(P.name,
      Report.keys (Justifies.trusted (B := Structure Sig B) (T := T) adequate),
      Report.keys
        (Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim stmts)
          realizable))]
  | Development.expand _ _ _ _ _ d₁ d₂ => d₁.trustUses ++ d₂.trustUses

end

/-! ## The report of a completed development -/

section
variable {Sig : Signature} {A B : Type} [Scope Sig A] [Behavior Sig B] [Models B A]
variable {K : Type} [DecidableEq K] [KeyName K] {stmts : Table K (Stmt Sig A)}
variable {Jₚ : Justification (Problem stmts)} {Jᵣ : Justification (RealizabilityClaim stmts)}
variable [Report.Render A] [Report.Described Jₚ] [Report.Described Jᵣ]
variable {T : Type} [DecidableEq T] [Models (Structure Sig B) T] [Report.Trusted T]
variable [Justifies (B := Structure Sig B) T Jₚ]
variable [Justifies (B := Interpretation Sig B) (RealizabilityClaim stmts) Jᵣ]
variable {C : Type} [Certificate K C] [Report.Detailed K C]
variable {top P : Problem stmts}

namespace CompletedDevelopment

open Report

/-- The end-to-end claim in words. It names only the hypotheses that the
development has. -/
def claimText (X : CompletedDevelopment B T Jₚ Jᵣ C top P) : String :=
  let trusts := !(keys (X.development.trusted T)).isEmpty
  let tools := !X.implementations.isEmpty
  let rest := !(keys X.unimplemented).isEmpty
  let conditions :=
    (if trusts then ["the trusted items are true"] else []) ++
    (if tools then ["the results of the tools are true", "the platform statements are true"]
      else [])
  let given := "the domain knowledge" ++
    (if rest then " and the statements of the specification that have no implementation give"
      else " gives")
  (if conditions.isEmpty then "In each behavior: "
    else "In each behavior in which " ++ ", and ".intercalate conditions ++ ": ") ++
  given ++ " the requirements." ++
  (if rest then "" else " No statement of the specification is a hypothesis.")

/-- The levels of a development from the highest to the lowest, each with the
domain knowledge that no higher level has. Each statement of `W` is thus at
one level only. -/
def levelKnowledge (X : CompletedDevelopment B T Jₚ Jᵣ C top P) :
    List (Problem stmts × Finset K) :=
  (X.development.leaves.foldl
    (fun (acc : List (Problem stmts × Finset K) × Finset K) L =>
      (acc.1 ++ [(L, L.W \ acc.2)], acc.2 ∪ L.W))
    ([], ∅)).1

/-- The review as text: all that a person must accept, with a part for each
kind of reviewer. -/
def reviewLines (X : CompletedDevelopment B T Jₚ Jᵣ C top P) : List String :=
  let d := X.development
  let uses := d.trustUses (T := T)
  let none_ (ls : List String) := if ls.isEmpty then ["(nothing)"] else ls
  let ind (n : Nat) (ls : List String) := ls.map fun l =>
    if l.isEmpty then l else String.ofList (List.replicate n ' ') ++ l
  let stmtsOf (ks : Finset K) : List String :=
    none_ ((keys ks).flatMap (stmtLines stmts))
  let model : List String :=
    ["1. The model: for the experts of the domain", "",
     "  Designations: how a person recognizes each phenomenon"] ++
    ind 4 ((phenomena Sig).map fun p =>
      s!"{Sig.phenomenonName p}: {(Sig.designation p).description}") ++
    ["", "  Requirements"] ++ ind 4 (stmtsOf P.R) ++
    X.levelKnowledge.flatMap fun (L, W) =>
      ["", s!"  Domain knowledge of the level {L.name}"] ++
      ind 4 ([classesLine L] ++
        (if (keys W).isEmpty then ["(nothing more than the levels above)"] else stmtsOf W))
  let programs : List String :=
    ["2. The programs and the platform: for the experts of the software"] ++
    (if X.implementations.isEmpty then ["", "  Programs: (none)"] else
      X.implementations.flatMap fun I =>
        ["", s!"  Program: {I.program}",
         "    It implements these statements. Compare them with the annotations of the program."] ++
        ind 6 (stmtsOf I.specification) ++
        ["    It runs on a platform of which these statements are true."] ++
        ind 6 (stmtsOf I.platform)) ++
    ["", "  Specification with no implementation: a person accepts that the machine satisfies it"] ++
    ind 4 (stmtsOf X.unimplemented)
  let trust : List String :=
    ["3. Trust: the tools, and the claims that nobody proves", "",
     "  Results of the tools of the implementations"] ++
    ind 4 (none_ (X.implementations.flatMap fun I =>
      s!"for {I.program}:" :: (Trusted.lines I.result).map ("  " ++ ·))) ++
    ["", "  Trusted by the evidence for adequacy"] ++
    ind 4 (none_ (uses.flatMap fun (name, ts, _) =>
      if ts.isEmpty then [] else
        s!"in the claim {name}:" :: ts.flatMap fun t => (Trusted.lines t).map ("  " ++ ·))) ++
    ["", "  Trusted by the evidence for realizability"] ++
    ind 4 (none_ (uses.flatMap fun (name, _, cs) =>
      if cs.isEmpty then [] else
        s!"in the claim {name}:" :: cs.flatMap fun c => (Trusted.lines c).map ("  " ++ ·)))
  let list (ns : List String) := if ns.isEmpty then "(none)" else ", ".intercalate ns
  let checked : List String :=
    ["4. Checked by Lean: no review is necessary", "",
     s!"  Adequate, with no trust: {list (uses.filterMap fun (name, ts, _) =>
        if ts.isEmpty then some name else none)}",
     s!"  Realizable, with no trust: {list (uses.filterMap fun (name, _, cs) =>
        if cs.isEmpty then some name else none)}",
     "  Each level is consistent and is not vacuous.",
     "  The cuts: the levels together give the end-to-end claim.",
     "  The end-to-end claim is not empty: a behavior satisfies all its hypotheses.",
     "  Each tool assumed only platform statements, and proved the statements that its program implements."]
  ["Review: all that a person must accept", "",
   s!"  The claim: {X.claimText}", ""] ++
  ind 2 model ++ [""] ++ ind 2 programs ++ [""] ++ ind 2 trust ++ [""] ++ ind 2 checked

open Lean in
/-- The review as JSON. -/
def reviewJson (X : CompletedDevelopment B T Jₚ Jᵣ C top P) : Json :=
  let d := X.development
  let uses := d.trustUses (T := T)
  let str (ns : List String) : Json := Json.arr (ns.map Json.str).toArray
  Json.mkObj [
    ("claim", X.claimText),
    ("model", Json.mkObj [
      ("phenomena", Json.arr ((phenomena Sig).map fun p => Json.mkObj [
        ("name", Sig.phenomenonName p),
        ("designation", (Sig.designation p).description)]).toArray),
      ("requirements", stmtsJson stmts (keys P.R)),
      ("levels", Json.arr (X.levelKnowledge.map fun (L, W) => Json.mkObj [
        ("name", L.name),
        ("classes", Json.arr ((phenomena Sig).map fun p => Json.mkObj [
          ("phenomenon", Sig.phenomenonName p),
          ("class", className (L.phenomenonClass p))]).toArray),
        ("W", stmtsJson stmts (keys W))]).toArray)]),
    ("programs", Json.mkObj [
      ("implementations", Json.arr (X.implementations.map fun I => Json.mkObj [
        ("program", I.program),
        ("specification", stmtsJson stmts (keys I.specification)),
        ("platform", stmtsJson stmts (keys I.platform)),
        ("detail", Detailed.detail (stmtJson stmts) I.certificate)]).toArray),
      ("unimplemented", stmtsJson stmts (keys X.unimplemented))]),
    ("trust", Json.mkObj [
      ("tools", Json.arr (X.implementations.map fun I => Json.mkObj [
        ("program", I.program),
        ("result", Trusted.json I.result)]).toArray),
      ("adequacy", Json.arr (uses.filterMap fun (name, ts, _) =>
        if ts.isEmpty then none else some (Json.mkObj [
          ("claim", name), ("items", Json.arr (ts.map Trusted.json).toArray)])).toArray),
      ("realizability", Json.arr (uses.filterMap fun (name, _, cs) =>
        if cs.isEmpty then none else some (Json.mkObj [
          ("claim", name), ("items", Json.arr (cs.map Trusted.json).toArray)])).toArray)]),
    ("checked", Json.mkObj [
      ("adequate", str (uses.filterMap fun (name, ts, _) =>
        if ts.isEmpty then some name else none)),
      ("realizable", str (uses.filterMap fun (name, _, cs) =>
        if cs.isEmpty then some name else none))])]

open Lean in
/-- A completed development as JSON, for `viewer/index.html`. -/
def reportJson (X : CompletedDevelopment B T Jₚ Jᵣ C top P) (title : String) : Json :=
  Json.mkObj [
    ("schema", "dark-corners-report/5"),
    ("title", title),
    ("review", X.reviewJson),
    ("phenomena", Json.arr ((phenomena Sig).map fun p => Json.mkObj [
      ("name", Sig.phenomenonName p),
      ("designation", (Sig.designation p).description)]).toArray),
    ("top", problemJson top),
    ("problem", problemJson P),
    ("added", stmtsJson stmts (keys (P.addedKnowledge top))),
    ("tree", X.development.treeJson T)]

/-- A completed development as text. -/
def report (X : CompletedDevelopment B T Jₚ Jᵣ C top P) (title : String) : String :=
  let none_ (ls : List String) := if ls.isEmpty then ["  (nothing)"] else ls
  let lines : List String :=
    [title, ""] ++ X.reviewLines ++
    ["", "Phenomena:"] ++
    ((phenomena Sig).map fun p =>
      s!"  {Sig.phenomenonName p}: {(Sig.designation p).description}") ++
    ["", s!"Start: {top.name}"] ++
    ([classesLine top] ++ stmtSection stmts "W" top.W ++ stmtSection stmts "S" top.S ++
      stmtSection stmts "R" top.R).map ("  " ++ ·) ++
    ["", s!"Result: {P.name}"] ++
    ([classesLine P] ++ stmtSection stmts "W" P.W ++ stmtSection stmts "S" P.S ++
      stmtSection stmts "R" P.R).map ("  " ++ ·) ++
    ["", s!"Added domain knowledge: in {P.name}, not in {top.name}"] ++
    none_ ((keys (P.addedKnowledge top)).flatMap fun k => (stmtLines stmts k).map ("  " ++ ·)) ++
    ["", "Development:"] ++
    (X.development.tree T).lines.map ("  " ++ ·)
  "\n".intercalate lines ++ "\n"

end CompletedDevelopment

end
