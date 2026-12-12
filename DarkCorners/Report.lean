import DarkCorners.Core
import DarkCorners.Problems
import DarkCorners.Evidence
import DarkCorners.Trace
import DarkCorners.ContractVerifier
import Lean.Data.Json

/-!
# Reports

`d.report title` is a development as text, for a reviewer.
`d.reportJson title` is the same data as JSON, for `viewer/index.html`, which
shows the tree with levels that open and close. A report has:

- the phenomena;
- the problem at which the development starts, the problem that it proves,
  and the domain knowledge that the second has and the first does not have;
- the tree of the development: each cut, and each claim with its `W`, `S` and
  `R`, and its evidence;
- what the development trusts.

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

/-! ## The report of a development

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

open Report Lean in
/-- A development as JSON, for `viewer/index.html`. -/
def Development.reportJson {top P : Problem stmts} (d : Development B Jₚ Jᵣ top P) (title : String) :
    Json :=
  Json.mkObj [
    ("schema", "dark-corners-report/4"),
    ("title", title),
    ("phenomena", Json.arr ((phenomena Sig).map fun p => Json.mkObj [
      ("name", Sig.phenomenonName p),
      ("designation", (Sig.designation p).description)]).toArray),
    ("top", problemJson top),
    ("problem", problemJson P),
    ("added", stmtsJson stmts (keys (P.addedKnowledge top))),
    ("tree", d.treeJson T),
    ("trusted", Json.mkObj [
      ("adequacy", Json.arr ((keys (d.trusted T)).map Trusted.json).toArray),
      ("realizability", Json.arr ((keys d.trustedRealizable).map Trusted.json).toArray)])]

open Report in
/-- A development as text. -/
def Development.report {top P : Problem stmts} (d : Development B Jₚ Jᵣ top P) (title : String) :
    String :=
  let trustedₚ := keys (d.trusted T)
  let trustedᵣ := keys d.trustedRealizable
  let none_ (ls : List String) := if ls.isEmpty then ["  (nothing)"] else ls
  let lines : List String :=
    [title, "", "Phenomena:"] ++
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
    (d.tree T).lines.map ("  " ++ ·) ++
    ["", "Trusted for adequacy:"] ++
    none_ (trustedₚ.flatMap fun t => (Trusted.lines t).map ("  " ++ ·)) ++
    ["", "Trusted for realizability:"] ++
    none_ (trustedᵣ.flatMap fun c => (Trusted.lines c).map ("  " ++ ·))
  "\n".intercalate lines ++ "\n"

end
