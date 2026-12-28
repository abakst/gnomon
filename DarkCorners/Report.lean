module

public import DarkCorners.Core
public import DarkCorners.Problems
public import DarkCorners.Evidence
public import DarkCorners.Trace
public import DarkCorners.ContractVerifier
public import Lean.Data.Json
public import DarkCorners.Report.Diagram

/-!
# Reports

`X.doc title` is the report of a completed development: one document
(`Report.Doc`) that has all the headings, the notes and the order of the
parts. Two functions show it, and they add no words:

- `X.report title` is the document as text;
- `X.reportJson title` is the document as JSON, for `viewer/index.html`,
  which shows it with levels that open and close.

So a change of the report is one change, in `doc`, and the two forms get it.

A diagram (`Report.Diagram`) is a graph. The text form has its edges, and the
JSON has a picture of it in SVG, which the viewer shows as it is.

Three parts of a document are widgets: a trusted item, the readings of a
certificate, and the tree of the development. A widget has its text form and
its data. The viewer shows the data with its own code, because it has
behavior there: the two views of the tree, for example.

A formula is printed with the usual symbols (`DarkCorners.IR.pretty`). The
JSON also has each formula in the form for tools, in the field `sexpr`.

A formula can name definitions of Lean, such as the update of a ghost. The
report shows the content of each one below the formula ("with the
definitions"), and JSON has them in the field `definitions`. The content is
text for a reader: nothing proves that it has the meaning of the definition.

A statement has the name of its key (`DarkCorners.KeyName`). A list of keys
is printed in its order: the order in which a person wrote it. A set of
domains or of phenomena is printed in the order in which the set was made;
two equal sets can have two orders.

If a development has more than one context, the report gives each one a number:
its position in `Development.contexts`. The part "Context" shows each context,
and what each domain and phenomenon of the context before it became. The lists
of the claim are in groups, one for each context.

The report does not name the theorems that prove the claims. For that, a
program must read the Lean terms.
-/

public section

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

/-- The definitions that a formula names, each one with its content as
text. Nothing proves that the text and the definition of Lean have the same
meaning. -/
def definitionTexts {A : Type} [Render A] (a : A) : List String :=
  (Render.ir a).definitions.map (·.definitionText width)

/-- The lines of a report for the definitions of a formula, below the
formula. -/
def definitionBlock (defs : List String) : List String :=
  if defs.isEmpty then []
  else "with the definitions" :: (defs.flatMap (·.splitOn "\n")).map ("  " ++ ·)

instance {Sig : Signature} : Render (Ltl Sig) where
  ir := fun φ => φ.term Sig.phenomenonName

instance {Sig : Signature} : Render (Temporal Sig) where
  ir := fun φ => φ.term Sig.phenomenonName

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

/-! ## Documents

A report is a document. The text form and the JSON form are made from it. -/

/-- A part of a report. -/
inductive Doc where
  /-- A part with a title. The viewer shows `tag` as a label and `count` after
  the title, and it opens the part at the start if `opened` is true. -/
  | part (title subtitle tag : String) (count : Option Nat) (opened : Bool) (body : List Doc)
  | note (text : String)
  | statement (tag name text formula : String) (definitions : List String)
  /-- Rows of a name and a text. -/
  | table (rows : List (String × String))
  /-- What became of each item of one context in a second context: the item
  with its images. An item with no image is dropped. `new` has the items of
  the second context that are the image of no item. -/
  | mapping (rows : List (String × List String)) (new : List String)
  /-- The class of each phenomenon. -/
  | classes (items : List (String × String))
  /-- A part that the viewer shows with its own code: `kind` selects the
  code, `lines` is the text form, and `data` is what the viewer gets. -/
  | widget (kind : String) (lines : List String) (data : Json)
  /-- A picture of a graph. The text form has its edges. -/
  | diagram (d : Diagram)

/-- A document as lines of text. A part at depth 0, 1 or 2 has an empty line
before it. -/
partial def Doc.lines (depth : Nat) : Doc → List String
  | .part title subtitle _ _ _ body =>
    let head := if subtitle.isEmpty then title else s!"{title}: {subtitle}"
    let below := (body.flatMap (Doc.lines (depth + 1))).map fun l =>
      if l.isEmpty then l else "  " ++ l
    (if depth ≤ 2 then [""] else []) ++ head :: below
  | .note text => [text]
  | .statement _ name text formula definitions =>
    (if text.isEmpty then name else s!"{name}: {text}") ::
      (formula.splitOn "\n" ++ definitionBlock definitions).map ("    " ++ ·)
  | .table rows => rows.map fun (a, b) => s!"{a}: {b}"
  | .mapping rows new =>
    (rows.map fun (a, images) =>
      if images.isEmpty then s!"{a} ↦ (dropped)" else s!"{a} ↦ {", ".intercalate images}") ++
    (if new.isEmpty then [] else [s!"(new): {", ".intercalate new}"])
  | .classes items =>
    ["phenomena: " ++ ", ".intercalate (items.map fun (p, c) => s!"{p} {c}")]
  | .widget _ lines _ => lines
  | .diagram d => d.lines

/-- A document as JSON. The field `t` has the kind of the part. -/
partial def Doc.json : Doc → Json
  | .part title subtitle tag count opened body => Json.mkObj [
      ("t", "part"), ("title", title), ("subtitle", subtitle), ("tag", tag),
      ("count", match count with
        | some n => (n : Json)
        | none => Json.null),
      ("open", opened), ("body", Json.arr (body.map Doc.json).toArray)]
  | .note text => Json.mkObj [("t", "note"), ("text", text)]
  | .statement tag name text formula definitions => Json.mkObj [
      ("t", "statement"), ("tag", tag), ("name", name), ("text", text), ("formula", formula),
      ("definitions", Json.arr (definitions.map Json.str).toArray)]
  | .table rows => Json.mkObj [
      ("t", "table"),
      ("rows", Json.arr (rows.map fun (a, b) => Json.arr #[(a : Json), (b : Json)]).toArray)]
  | .mapping rows new => Json.mkObj [
      ("t", "mapping"),
      ("rows", Json.arr (rows.map fun (a, images) =>
        Json.arr #[(a : Json), Json.arr (images.map Json.str).toArray]).toArray),
      ("new", Json.arr (new.map Json.str).toArray)]
  | .classes items => Json.mkObj [
      ("t", "classes"),
      ("items", Json.arr (items.map fun (p, c) =>
        Json.mkObj [("phenomenon", p), ("class", c)]).toArray)]
  | .widget kind _ data => Json.mkObj [("t", "widget"), ("kind", kind), ("data", data)]
  | .diagram d => d.json.mergeObj (Json.mkObj [("t", "diagram")])

/-! ## Parts of a report -/

unsafe def phenomenaImpl (Sig : Signature) : List Sig.Phenomenon :=
  Quot.unquot (Finset.univ : Finset Sig.Phenomenon).val

/-- The phenomena of a signature, as a list. A program can calculate it. A
proof cannot use it. -/
@[implemented_by phenomenaImpl]
opaque phenomena (Sig : Signature) : List Sig.Phenomenon

unsafe def keysImpl {K : Type} (ks : Finset K) : List K :=
  Quot.unquot ks.val

/-- The elements of a set of domains or of phenomena, as a list, in the order
in which the set was made. A program can calculate it. A proof cannot use it.
The lists of statements do not need it. -/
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

/-- A certificate that a report can show in detail: its parts as JSON, and
as lines of text. It gets the function that shows a statement of a key, or
its name. The default is no detail. -/
class Detailed (C : Type → Type) where
  detail : {K : Type} → (K → Json) → C K → Json
  lines : {K : Type} → (K → String) → C K → List String := fun _ _ => []

instance (priority := low) {C : Type → Type} : Detailed C where
  detail := fun _ _ => Json.null

/-- A source of evidence that a report can describe: as one line of text, and
as JSON. The JSON has the field `source`. -/
class Described {X : Type} (J : Justification X) where
  describe : {x : X} → J x → String
  json : {x : X} → J x → Json

/-- A type of trusted items that a report can show: as a name on one line, as
lines of text, and as JSON. -/
class Trusted (T : Type) where
  name : T → String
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
  name := fun t =>
    match t with
    | .inl t₁ => Trusted.name t₁
    | .inr t₂ => Trusted.name t₂
  lines := fun t =>
    match t with
    | .inl t₁ => Trusted.lines t₁
    | .inr t₂ => Trusted.lines t₂
  json := fun t =>
    match t with
    | .inl t₁ => Trusted.json t₁
    | .inr t₂ => Trusted.json t₂

/-- The names of a list of statements. -/
def names {K : Type} [KeyName K] (ks : List K) : String :=
  "[" ++ ", ".intercalate (ks.map KeyName.name) ++ "]"

section
variable {F : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Render (F S)]
variable (Γ : Context F)

/-- The text that a report shows beside the name of a statement. An informal
statement has no text there: its sentence is its body. -/
def stmtHead (k : Γ.K) : String :=
  match (Γ.stmts k).statement with
  | .atom (.informal _) => ""
  | _ => (Γ.stmts k).text

/-- The body of a statement in a report: its formula, or the sentence of an
informal statement. -/
def stmtBody (k : Γ.K) : String :=
  match (Γ.stmts k).statement with
  | .atom (.informal _) => (Γ.stmts k).text
  | _ => pretty (Γ.stmts k).statement

/-- The definitions that the formula of a statement names, each one with its
content. -/
def stmtDefinitions (k : Γ.K) : List String :=
  match (Γ.stmts k).statement with
  | .atom (.informal _) => []
  | _ => definitionTexts (Γ.stmts k).statement

/-- A statement: its name and text, then its body. -/
def stmtLines (k : Γ.K) : List String :=
  let head := stmtHead Γ k
  (if head.isEmpty then KeyName.name k else s!"{KeyName.name k}: {head}") ::
    ((stmtBody Γ k).splitOn "\n" ++ definitionBlock (stmtDefinitions Γ k)).map ("    " ++ ·)

/-- A list of statements with a title. -/
def stmtSection (title : String) (ks : List Γ.K) : List String :=
  if ks.isEmpty then [s!"{title}: (none)"]
  else s!"{title}:" :: ks.flatMap fun k => (stmtLines Γ k).map ("  " ++ ·)

variable {Γ}

/-- A problem with a solution on one line. -/
def sequent (P : Problem Γ) (S : Solution Γ.K) : String :=
  if S.S = ∅ then s!"{names P.W} ⊢ {names P.R}"
  else s!"{names P.W}, {names S.S} ⊢ {names P.R}"

/-- The machine of a problem: the names of its domains. -/
def machineNames (P : Problem Γ) : String :=
  ", ".intercalate ((keys P.machine).map KeyName.name)

/-- The machine of a problem. -/
def machineLine (P : Problem Γ) : String :=
  "machine: " ++ machineNames P

/-- The phenomena that a domain controls, each with its designation. The
name is that of the phenomenon in its domain. -/
def domainRows (ctx : ContextDiagram) (d : ctx.Dom) : List (String × String) :=
  ((phenomena ctx.signature).filter fun p => p.1 = d).map fun p =>
    ((ctx.domain p.1).phenomenonName p.2, (ctx.signature.designation p).description)

/-- The domains of a context. Each domain opens to its phenomena. -/
def domainsDoc (ctx : ContextDiagram) : Doc :=
  let ds := keys (Finset.univ : Finset ctx.Dom)
  .part "Domains" "" "" (some ds.length) true (ds.map fun d =>
    let rows := domainRows ctx d
    .part (KeyName.name d) "" "" (some rows.length) true
      (if rows.isEmpty then [.note "(no phenomena)"] else [.table rows]))

/-- The interfaces of a context: the domains that each one connects and the
phenomena that they share. -/
def interfaceRows (ctx : ContextDiagram) : List (String × String) :=
  ctx.interfaces.map fun I =>
    (" — ".intercalate ((keys I.domains).map KeyName.name),
      ", ".intercalate ((keys I.phenomena).map fun p => ctx.signature.phenomenonName p))

/-- The context as a diagram, in the notation of problem frames. Each domain
is a box. The domains of `machine` are one box, with two lines on its left
side and the label `machine: {d1, d2, ...}`. An interface between two domains
of the machine is not in the diagram. Each other interface is a line with its
phenomena: `d!p` says that the domain `d` controls `p`. If `requirement` has a
set of phenomena, the diagram has an oval for the requirement, with a dashed
line to each box that has one of those phenomena. -/
def contextDiagram (ctx : ContextDiagram) (machine : Finset ctx.Dom)
    (requirement : Option (PhenSet ctx.signature)) : Diagram :=
  let short (p : ctx.Phenomenon) : String := (ctx.domain p.1).phenomenonName p.2
  let all := keys (Finset.univ : Finset ctx.Dom)
  -- The box of a domain: its own, or the one box of the machine.
  let box (d : ctx.Dom) : String := if d ∈ machine then "machine" else KeyName.name d
  let inMachine := keys machine
  let machineBox : List Diagram.Node :=
    if inMachine.isEmpty then [] else
      [{ id := "machine",
         label := "machine: {" ++ ", ".intercalate (inMachine.map KeyName.name) ++ "}",
         shape := .striped }]
  let domains : List Diagram.Node := machineBox ++
    (all.filter (· ∉ machine)).map fun d =>
      { id := KeyName.name d, label := KeyName.name d, shape := .box }
  let interfaces : List (List Diagram.Node × List Diagram.Edge) :=
    ctx.interfaces.zipIdx.map fun (I, i) =>
      let labels := (keys I.phenomena).map fun p => s!"{KeyName.name p.1}!{short p}"
      match ((keys I.domains).map box).eraseDups with
      | [] | [_] => ([], [])  -- inside the machine
      | [a, b] => ([], [{ source := a, target := b, labels := labels }])
      | ds =>
        -- An interface of three boxes or more has a point in the middle.
        let id := s!"interface {i}"
        ([{ id := id, label := "", shape := .point }],
          ds.zipIdx.map fun (d, j) =>
            { source := d, target := id, labels := if j = 0 then labels else [] })
  let reads : List (List Diagram.Node × List Diagram.Edge) :=
    match requirement with
    | none => []
    | some scope =>
      let ps := keys scope
      [([{ id := "requirement", label := "requirement", shape := .oval }],
        (domains.map (·.id)).filterMap fun b =>
          match ps.filter fun p => box p.1 = b with
          | [] => none
          | here => some { source := b, target := "requirement",
                           labels := here.map short, dashed := true, ranks := false })]
  let parts := interfaces ++ reads
  { nodes := domains ++ parts.flatMap (·.1), edges := parts.flatMap (·.2) }

/-- The diagram of a problem: the context with the machine of the problem,
and the requirement with the phenomena that it reads. -/
def problemDiagram (P : Problem Γ) : Diagram :=
  contextDiagram Γ.diagram P.machine
    (some (P.R.foldl (fun s k => s ∪ Scope.scope (Γ.stmts k)) ∅))

/-- The class of each phenomenon in a problem. -/
def classesLine (P : Problem Γ) : String :=
  "phenomena: " ++ ", ".intercalate ((phenomena Γ.signature).map fun p =>
    s!"{Γ.signature.phenomenonName p} {className (P.phenomenonClass p)}")

/-! ### Parts of a document -/

variable (Γ) in
/-- A statement, with a label for the viewer. -/
def stmtDoc (tag : String) (k : Γ.K) : Doc :=
  .statement tag (KeyName.name k) (stmtHead Γ k) (stmtBody Γ k) (stmtDefinitions Γ k)

variable (Γ) in
/-- A list of statements with a title. `empty` is the text for an empty
list. -/
def stmtsDoc (title subtitle tag : String) (opened : Bool) (ks : List Γ.K)
    (empty : String := "(none)") (before : List Doc := []) : Doc :=
  let list := ks
  .part title subtitle tag (some list.length) opened
    (before ++ if list.isEmpty then [.note empty] else list.map (stmtDoc Γ ""))

/-- The class of each phenomenon in a problem. -/
def classesDoc (P : Problem Γ) : Doc :=
  .classes ((phenomena Γ.signature).map fun p =>
    (Γ.signature.phenomenonName p, className (P.phenomenonClass p)))

/-! ### JSON -/

variable (Γ) in
def stmtJson (k : Γ.K) : Json :=
  Json.mkObj [
    ("name", KeyName.name k),
    ("text", stmtHead Γ k),
    ("formula", stmtBody Γ k),
    ("definitions", Json.arr ((stmtDefinitions Γ k).map Json.str).toArray),
    ("sexpr", (Render.ir (Γ.stmts k).statement).render)]

variable (Γ) in
def stmtsJson (ks : List Γ.K) : Json :=
  Json.arr (ks.map (stmtJson Γ)).toArray

def problemJson (P : Problem Γ) (S : Solution Γ.K) : Json :=
  Json.mkObj [
    ("name", P.name),
    ("machine", Json.arr ((keys P.machine).map fun d => Json.str (KeyName.name d)).toArray),
    ("classes", Json.arr ((phenomena Γ.signature).map fun p => Json.mkObj [
      ("phenomenon", Γ.signature.phenomenonName p),
      ("class", className (P.phenomenonClass p))]).toArray),
    ("W", stmtsJson Γ P.W),
    ("S", stmtsJson Γ S.S),
    ("R", stmtsJson Γ P.R)]

/-! ### The sentence of a claim -/

/-- The words of the operators and the quantifiers of a behavior type, for the
sentence of a claim in a report. The words of a quantifier come before the
set of behaviors: "`words`: `set`". -/
class SentenceWords (F B : Signature → Type) [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)]
    [Restrict B] [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] where
  op : {Γ : Context F} → Vocabulary.Op B Γ → String
  quantifier : {Γ : Context F} → Vocabulary.Quant B Γ → String

/-- The names of a set of domains. -/
def domainNames {C : ContextDiagram} (M : Finset C.Dom) : String :=
  names (keys M)

/-- The words of the operator and the quantifiers of traces. -/
instance [∀ S, Models (Trace S) (F S)] [Subst F Trace] : SentenceWords F Trace where
  op := fun {_} (o : TraceOp) =>
    match o with
    | .fromInit => "fromInit"
  quantifier := fun {Γ} (q : GameQuantifier Γ) =>
    let side : Γ.Side → String
      | .machine M => s!"the machine {domainNames M}"
      | .env M => s!"the environment of the machine {domainNames M}"
    match q with
    | .realizable s => s!"{side s} has a strategy for"
    | .receptive s => s!"receptive for {side s}"
    | .hasPlay s => s!"{side s} has a play in"
    | .stutterClosed => "closed under stuttering"

/-- A set of behaviors as text. `⇒` binds less than `∧`. -/
def propertyText {Sig : Signature} {K O : Type} [KeyName K] (op : O → String) :
    Property Sig K O → (prec : Nat := 0) → String
  | .stmts ks, _ => names ks
  | .imp p q, prec =>
    let text := s!"{propertyText op p 2} ⇒ {propertyText op q 1}"
    if prec > 1 then s!"({text})" else text
  | .and p q, prec =>
    let text := s!"{propertyText op p 3} ∧ {propertyText op q 2}"
    if prec > 2 then s!"({text})" else text
  | .keeping same p, _ =>
    let shown := ", ".intercalate ((keys same).map Sig.phenomenonName)
    s!"keeping \{{shown}} ({propertyText op p 0})"
  | .op o p, _ => s!"{op o}({propertyText op p 0})"

/-- The parts of a formula that `and` joins. -/
def conjuncts {A : Type} : Formula A → List (Formula A)
  | .and a b => conjuncts a ++ conjuncts b
  | f => [f]

/-- A formula as text, from the text of an atom. -/
def formulaText {A : Type} (atom : A → String) : Formula A → String
  | .atom a => atom a
  | .tt => "true"
  | .not p => s!"not ({formulaText atom p})"
  | .implies a b => s!"if ({formulaText atom a}) then ({formulaText atom b})"
  | .and a b => s!"({formulaText atom a}) and ({formulaText atom b})"
  | .or a b => s!"({formulaText atom a}) or ({formulaText atom b})"

section
variable {B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (F S)]
variable [Subst F B] [Vocabulary F B] [SentenceWords F B]

/-- A quantifier with a set of behaviors, as text. -/
def atomText (a : Judgment.Atom Γ.signature Γ.K (Vocabulary.Op B Γ) (Vocabulary.Quant B Γ)) :
    String :=
  let words := match a.quantifier with
    | .all => "in each behavior"
    | .some => "in some behavior"
    | .other q => SentenceWords.quantifier q
  s!"{words}: {propertyText SentenceWords.op a.property}"

/-- The sentence of a claim: one text for each part that `and` joins. -/
def sentenceParts (j : Γ.Sentence B) : List String :=
  (conjuncts j).map (formulaText atomText)

/-- The sentence of a claim as one text. -/
def sentenceText (j : Γ.Sentence B) : String :=
  match sentenceParts j with
  | [one] => one
  | parts => " and ".intercalate (parts.map fun t => s!"({t})")

/-- The sentence of a claim as lines of a report. -/
def sentenceLines (j : Γ.Sentence B) : List String :=
  match sentenceParts j with
  | [] => []
  | first :: rest => s!"    sentence: {first}" :: rest.map fun t => s!"      and {t}"

end

/-! ### Evidence and trusted items over a table -/

section
variable {B : Signature → Type} [∀ S, Behavior S (B S)] [Restrict B] [∀ S, Models (B S) (F S)]
variable [Subst F B] [Vocabulary F B] [Report.SentenceWords F B] {N : ConsistencyNotion F B}

instance {C : Type → Type} [Certificate C] [Detailed C] :
    Described (ByCertificate (B := B) (Γ := Γ) C) where
  describe := fun j => "certificate: " ++ Certificate.describe j.certificate
  json := fun j =>
    Json.mkObj [
      ("source", "certificate"),
      ("description", Certificate.describe j.certificate),
      ("complete", Certificate.complete j.certificate),
      ("assumed", stmtsJson Γ (Certificate.assumed j.certificate)),
      ("proved", stmtsJson Γ (Certificate.proved j.certificate)),
      ("detail", Detailed.detail (stmtJson Γ) j.certificate)]

/-- The result of a tool: what it assumed and what it proved, by name. -/
instance {C : Type → Type} [Certificate C] : Trusted (ToolResult Γ C) where
  name := fun r => Certificate.describe r.certificate
  lines := fun r => [
    s!"result of the tool: {Certificate.describe r.certificate}",
    s!"    {names (Certificate.assumed r.certificate)} ⊢ {names (Certificate.proved r.certificate)}"]
  json := fun r =>
    Json.mkObj [
      ("kind", "tool-result"),
      ("description", Certificate.describe r.certificate),
      ("complete", Certificate.complete r.certificate),
      ("assumed", stmtsJson Γ (Certificate.assumed r.certificate)),
      ("proved", stmtsJson Γ (Certificate.proved r.certificate))]

/-- The name of a claim: its label on one line. -/
def claimName (c : Claim B Γ) : String :=
  if c.subject.isEmpty then s!"{c.kind}: {c.problem.name}"
  else s!"{c.kind}: {c.problem.name}: {names c.subject}"

/-- A claim: its label, its sentence, and each statement that the sentence
names, in full. The form is the same for each claim. -/
instance : Trusted (Claim B Γ) where
  name := claimName
  lines := fun c => claimName c :: sentenceLines c.sentence ++
    c.keys.flatMap fun k => (stmtLines Γ k).map ("    " ++ ·)
  json := fun c =>
    Json.mkObj ([("kind", (c.kind : Json)), ("problem", (c.problem.name : Json))] ++
      [("subject", Json.arr (c.subject.map fun k => Json.str (KeyName.name k)).toArray),
       ("sentence", (sentenceText c.sentence : Json)), ("statements", stmtsJson Γ c.keys)])

end

/-- An item that is true in each behavior: shown as the item. -/
instance {T : Type} [Trusted T] : Trusted (InEachBehavior T) where
  name := fun t => Trusted.name t.item
  lines := fun t => Trusted.lines t.item
  json := fun t => Trusted.json t.item

/-- The certificate of a contract verifier, with the readings of each
function. -/
instance : Detailed VerifierCertificate where
  detail := fun {K} stmt c =>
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
        Json.mkObj [("label", label), ("statement", stmt k)]).toArray),
      ("given", list c.given)]
  lines := fun {K} name c =>
    let list (ks : List K) : String := "[" ++ ", ".intercalate (ks.map name) ++ "]"
    (c.entry_proved.map fun r =>
      s!"{r.function} (the tool proved its body): assumed at its call {list r.atCall}, proved at its return {list r.afterCall}") ++
    (c.extern_assumed.map fun r =>
      s!"{r.function} (no body: the tool used its contract): proved at each call {list r.atCall}, assumed at its return {list r.afterCall}") ++
    (c.other.map fun (label, k) => s!"{label}: assumed {name k}") ++
    (if c.context.isEmpty then [] else [s!"assumed about the platform: {list c.context}"]) ++
    (if c.given.isEmpty then [] else [s!"given by the platform, with no tool: {list c.given}"])

end

end Report

/-! ## The tree of a development

`T` is the type of the items that the evidence trusts. -/

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] [Report.SentenceWords F B] {N : ConsistencyNotion F B} {Γ : Context F}
variable {J : Justification (Claim B Γ)}
variable [∀ S, Report.Render (F S)] [Report.Described J]
variable (T : Type) [DecidableEq T] [Models (Interpretation Γ.signature (B Γ.signature)) T] [Report.Trusted T]
variable [Justifies (B := Interpretation Γ.signature (B Γ.signature)) T J]

namespace Report

/-- A problem with a solution, in full. -/
def leafLines (P : Problem Γ) (S : Solution Γ.K) : List String :=
  [machineLine P, classesLine P] ++ stmtSection Γ "W" P.W ++ stmtSection Γ "S" S.S ++
    stmtSection Γ "R" P.R

/-- The obligations of a node as text. Each claim has its label, its
evidence, its sentence, the statements that the sentence names, and the names
of the items that the evidence trusts. The part `Assumptions` of a report has
each trusted item in full. A statement is in full one time in a node: `shown`
has the statements that the node shows before its obligations. -/
def obligationLines {os : List (Claim B Γ)} (e : Evidence J os)
    (shown : List Γ.K := []) : List String :=
  (e.toList.foldl
    (fun (acc : List String × List Γ.K) ⟨o, j⟩ =>
      let trusted := (Justifies.trusted (B := Interpretation Γ.signature (B Γ.signature)) (T := T) j)
      let new := o.keys.filter (· ∉ acc.2)
      let lines :=
        s!"{Trusted.name o}: {Described.describe j}" :: sentenceLines o.sentence ++
        (new.flatMap fun k => (stmtLines Γ k).map ("    " ++ ·)) ++
        (if trusted.isEmpty then [] else
          "  trusts:" :: trusted.map fun t => "    " ++ Trusted.name t)
      (acc.1 ++ lines, acc.2 ++ new))
    ([], shown)).1

/-- The part `Obligations` of a node: the claims that the rule or the open
problem needs, apart from the problem. -/
def obligationSection (lines : List String) : List String :=
  if lines.isEmpty then ["Obligations: (none)"]
  else "Obligations:" :: lines.map ("  " ++ ·)

open Lean in
/-- The obligations of a node, each as JSON. -/
def obligationsJson {os : List (Claim B Γ)} (e : Evidence J os) : List Json :=
  e.toList.map fun ⟨o, j⟩ =>
    Json.mkObj [
      ("claim", Trusted.json o),
      ("name", Trusted.name o),
      ("evidence", Described.json j),
      ("trusted", Json.arr ((
        (Justifies.trusted (B := Interpretation Γ.signature (B Γ.signature)) (T := T) j)).map
          Trusted.json).toArray)]

/-- Each obligation with its name and the items that its evidence trusts. -/
def obligationUses (T : Context F → Type) [DecidableEq (T Γ)] [Models (Γ.Interp B) (T Γ)]
    [Justifies (B := Γ.Interp B) (T Γ) J] {os : List (Claim B Γ)} (e : Evidence J os) :
    List (String × List (Σ Γ, T Γ)) :=
  e.toList.map fun ⟨o, j⟩ =>
    (Trusted.name o,
      ((Justifies.trusted (B := Γ.Interp B) (T := T Γ) j)).map fun t => ⟨Γ, t⟩)

end Report

end

/-! ### The numbers of the contexts -/

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] [Report.SentenceWords F B] {N : ConsistencyNotion F B}

/-- The place of a node in the list of contexts: the number of its context,
and the number of the first context below it. -/
structure Report.Place where
  here : Nat := 1
  next : Nat := 2

/-- The place of the subproblem `j` of a rule. -/
def Report.Place.below {Γ : Context F} (at_ : Report.Place) (r : Rule N Γ)
    (subs : ∀ j, Development N (r.subproblem j)) (j : Fin r.arity) : Report.Place :=
  let size (k : Fin r.arity) := ((r.link k).contexts (subs k).otherContexts).length
  let next := at_.next + (((List.finRange r.arity).take j).map size).sum
  match r.link j with
  | .same => ⟨at_.here, next⟩
  | .to .. => ⟨next, next + 1⟩

/-- How a report names a context. -/
def Report.contextName (n : Nat) : String := s!"context {n}"

/-- What became of each domain and each phenomenon of the context `a`, in the
context `b`: each one with its images, or dropped, and the new ones. In one
context there is nothing to show. -/
def Report.stepDocs {Γ : Context F} (a b : Nat) (rule : String) : Link B Γ → List Doc
  | .same => []
  | .to Γ' _ _ machine phenomenon =>
    let domains := (keys (Finset.univ : Finset Γ.diagram.Dom)).map fun d =>
      (KeyName.name d, (keys (machine {d})).map KeyName.name)
    let newDomains := (keys (Finset.univ : Finset Γ'.diagram.Dom)).filter (· ∉ machine Finset.univ)
    let phens := (phenomena Γ.signature).map fun p =>
      (Γ.signature.phenomenonName p,
        ((phenomena Γ'.signature).filter (phenomenon p)).map Γ'.signature.phenomenonName)
    let newPhens := (phenomena Γ'.signature).filter fun q =>
      (phenomena Γ.signature).all fun p => !phenomenon p q
    [.part s!"From {contextName a} to {contextName b}" "" "" none true [
      .note s!"Rule: {rule}. The end-to-end claim is about interpretations and behaviors of the two contexts that agree along this step.",
      .part "Domains" "" "" none true [.mapping domains (newDomains.map KeyName.name)],
      .part "Phenomena" "" "" none true
        [.mapping phens (newPhens.map Γ'.signature.phenomenonName)]]]

/-- For each context after the first: its number, and the step that goes to
it. -/
def Development.steps : {Γ : Context F} → {P : Problem Γ} → Development N P →
    (at_ : Report.Place := {}) → List (Nat × Report.Doc)
  | _, _, .leaf _ _, _ => []
  | _, _, .apply r subs, at_ => (List.finRange r.arity).flatMap fun j =>
      let below := at_.below r subs j
      (Report.stepDocs at_.here below.here r.name (r.link j)).map (below.here, ·) ++
        (subs j).steps below

end

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] [Report.SentenceWords F B] {N : ConsistencyNotion F B}
variable {J : ∀ Γ : Context F, Justification (Claim B Γ)}
variable [∀ S, Report.Render (F S)] [∀ Γ, Report.Described (J Γ)]
variable (T : Context F → Type) [∀ Γ, DecidableEq (T Γ)] [∀ Γ : Context F, Models (Γ.Interp B) (T Γ)]
variable [∀ Γ, Report.Trusted (T Γ)] [∀ Γ : Context F, Justifies (B := Γ.Interp B) (T Γ) (J Γ)]

open Report in
/-- The tree of a development with its solutions and its evidence. Each node
has two parts. The first is the problem: the name of the rule and its goal in
full. The second is `Obligations`: each claim that the rule or the open
problem needs, with its evidence. The form is the same for each rule. A rule that goes to another context also has what became of the
domains and the phenomena. -/
def Development.tree : {Γ : Context F} → {P : Problem Γ} →
    (D : Development N P) → (s : D.Solutions) → D.Evidence J s → (at_ : Place := {}) → Tree
  | Γ, _, .leaf P _, s, e, at_ =>
    .node s!"open {P.name} ({contextName at_.here}): {sequent P s}"
      (leafLines P s ++ obligationSection
        (obligationLines (J := J Γ) (B := B) (T Γ) e (P.W ++ s.S ++ P.R))) []
  | Γ, _, .apply r subs, s, e, at_ =>
    let solution := r.combine fun j => (subs j).solution (s j)
    .node s!"{r.name} {r.goal.name} ({contextName at_.here}): {sequent r.goal solution}"
      (leafLines r.goal solution ++
        obligationSection
          (obligationLines (B := B) (T Γ) e.1 (r.goal.W ++ solution.S ++ r.goal.R) ++
            (List.finRange r.arity).flatMap fun j =>
              let below := (at_.below r subs j).here
              let lines := obligationLines (B := B) (T _) (e.2 j).1
              if below = at_.here ∨ lines.isEmpty then lines
              else s!"in {contextName below}:" :: lines.map ("  " ++ ·)) ++
        (List.finRange r.arity).flatMap fun j =>
          (stepDocs at_.here (at_.below r subs j).here r.name (r.link j)).flatMap (Doc.lines 3))
      ((List.finRange r.arity).map fun j =>
        (subs j).tree (s j) (e.2 j).2 (at_.below r subs j))

open Report Lean in
/-- The tree of a development as JSON. Each node has the field `context`: the
name of the context of its problem. An obligation in another context than
the goal has the field `context`. A rule that goes to another context has the
field `steps`: a list of documents. -/
def Development.treeJson : {Γ : Context F} → {P : Problem Γ} →
    (D : Development N P) → (s : D.Solutions) → D.Evidence J s → (at_ : Place := {}) → Json
  | Γ, _, .leaf P _, s, e, at_ =>
    Json.mkObj [
      ("kind", "open"),
      ("context", contextName at_.here),
      ("problem", problemJson P s),
      ("obligations", Json.arr (obligationsJson (J := J Γ) (B := B) (T Γ) e).toArray),
      ("children", Json.arr #[])]
  | Γ, _, .apply r subs, s, e, at_ =>
    let steps := (List.finRange r.arity).flatMap fun j =>
      stepDocs at_.here (at_.below r subs j).here r.name (r.link j)
    Json.mkObj ([
      ("kind", (r.name : Json)),
      ("context", contextName at_.here),
      ("problem", problemJson r.goal (r.combine fun j => (subs j).solution (s j))),
      ("obligations", Json.arr (obligationsJson (B := B) (T Γ) e.1 ++
        (List.finRange r.arity).flatMap fun j =>
          let below := (at_.below r subs j).here
          (obligationsJson (B := B) (T _) (e.2 j).1).map fun o =>
            if below = at_.here then o
            else o.mergeObj (Json.mkObj [("context", contextName below)])).toArray),
      ("children", Json.arr ((List.finRange r.arity).map fun j =>
        (subs j).treeJson (s j) (e.2 j).2 (at_.below r subs j)).toArray)] ++
      if steps.isEmpty then [] else [("steps", Json.arr (steps.map Doc.json).toArray)])

/-- The obligations of a development, each with its name and the items that
its evidence trusts, and with the number of its context. -/
def Development.trustUses : {Γ : Context F} → {P : Problem Γ} →
    (D : Development N P) → (s : D.Solutions) → D.Evidence J s → (at_ : Report.Place := {}) →
      List (Nat × String × List (Σ Γ, T Γ))
  | Γ, _, .leaf _ _, _, e, at_ =>
    (Report.obligationUses (J := J Γ) (B := B) T e).map (at_.here, ·)
  | _, _, .apply r subs, s, e, at_ =>
    (Report.obligationUses (B := B) T e.1).map (at_.here, ·) ++
      (List.finRange r.arity).flatMap fun j =>
        let below := at_.below r subs j
        (Report.obligationUses (B := B) T (e.2 j).1).map (below.here, ·) ++
          (subs j).trustUses (s j) (e.2 j).2 below

end

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] [Report.SentenceWords F B] {N : ConsistencyNotion F B}

/-- Problems of one context in order, each with the domain knowledge that is
not in `seen` and that no problem before it has. The second part is `seen`
with all their domain knowledge. `n` is the number of the context. -/
def Report.newKnowledge {Γ : Context F} (n : Nat) (Ls : List (Problem Γ)) (seen : List Γ.K) :
    List (Nat × Σ Γ : Context F, Problem Γ × List Γ.K) × List Γ.K :=
  Ls.foldl (fun acc L => (acc.1 ++ [(n, ⟨Γ, L, Keys.sdiff L.W acc.2⟩)], acc.2 ∪ L.W)) ([], seen)

/-- The levels below a link. `f` gives them from the domain knowledge that the
levels before them have in the same context. In another context there are no
levels before them. -/
def Report.levelsBelow {Γ : Context F} (l : Link B Γ) {X : Type 1} (seen : List Γ.K)
    (f : List l.context.K → List X × List l.context.K) : List X × List Γ.K :=
  match l, f with
  | .same, f => f seen
  | .to .., f => ((f ∅).1, seen)

/-- The levels of a development, from the highest to the lowest, each with the
domain knowledge that no higher level in the same context has. Each statement
of `W` is thus at one level only.

For each rule: its goal, and then the levels of its subproblems. A leaf is a
level. Each level has the number of its context. -/
def Development.levelKnowledge : {Γ : Context F} → {P : Problem Γ} →
    (D : Development N P) → D.Solutions → List Γ.K → (at_ : Report.Place := {}) →
      List (Nat × Σ Γ : Context F, Problem Γ × List Γ.K) × List Γ.K
  | _, _, .leaf P _, _, seen, at_ => Report.newKnowledge at_.here [P] seen
  | _, _, .apply r subs, s, seen, at_ =>
    let here := Report.newKnowledge at_.here [r.goal] seen
    (List.finRange r.arity).foldl (fun acc j =>
      let next := Report.levelsBelow (r.link j) acc.2 fun seen =>
        (subs j).levelKnowledge (s j) seen (at_.below r subs j)
      (acc.1 ++ next.1, next.2)) here

end

/-! ## The report of a completed development -/

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] [Report.SentenceWords F B] {N : ConsistencyNotion F B} {Γ : Context F}
variable {J : ∀ Γ : Context F, Justification (Claim B Γ)}
variable [∀ S, Report.Render (F S)] [∀ Γ, Report.Described (J Γ)]
variable {T : Context F → Type} [∀ Γ, DecidableEq (T Γ)] [∀ Γ : Context F, Models (Γ.Interp B) (T Γ)]
variable [∀ Γ, Report.Trusted (T Γ)] [∀ Γ : Context F, Justifies (B := Γ.Interp B) (T Γ) (J Γ)]
variable {C : Type → Type} [Certificate C] [Report.Detailed C]
variable {P : Problem Γ}

namespace CompletedDevelopment

open Report

/-- Each group with its context and the number of the context. -/
private def numbered {Z : Context F → Type} {cs : List (Context F)} (g : Groups Z cs) :
    List (Nat × Σ Γ, Z Γ) :=
  g.toList.zipIdx.map fun (z, i) => (i + 1, z)

/-- The development has more than one context. Then a report shows the number
of the context of each list. -/
private def many (X : CompletedDevelopment N T J C P) : Bool := X.contexts.length > 1

/-- A subtitle with the number of its context, if there is more than one. -/
private def place (X : CompletedDevelopment N T J C P) (n : Nat) (text : String := "") : String :=
  if !X.many then text
  else if text.isEmpty then contextName n else s!"{text} ({contextName n})"

/-- The implementations of a completed development, each with its context. -/
private def allImplementations (X : CompletedDevelopment N T J C P) :
    List (Nat × Σ Γ : Context F, Implementation Γ C) :=
  (numbered X.implementations).flatMap fun ⟨n, Γ, Is⟩ => Is.map fun I => (n, ⟨Γ, I⟩)

/-- The names of the keys of each group. -/
private def groupNames {cs : List (Context F)} (g : Groups (fun Γ => List Γ.K) cs) :
    List (Nat × List String) :=
  (numbered g).map fun ⟨n, _, ks⟩ => (n, ks.map KeyName.name)

/-- A trusted item, as a widget. -/
private def trustedDoc {T' : Type} [Trusted T'] (t : T') : Doc :=
  .widget "trusted" (Trusted.lines t) (Trusted.json t)

/-- A list of names on one line, with a title. With more than one context,
there is a line for each context that has a name in the list. -/
private def namesDoc (X : CompletedDevelopment N T J C P) (title tag : String)
    (groups : List (Nat × List String)) : Doc :=
  let line (names : List String) := ", ".intercalate names
  let full := groups.filter fun g => !g.2.isEmpty
  .part title "" tag (some (groups.map (·.2.length)).sum) true
    (if full.isEmpty then [.note "(none)"]
      else if X.many then full.map fun (n, names) => .note s!"{contextName n}: {line names}"
      else [.note (line (full.flatMap (·.2)))])

/-- The programs implement the specification of the problem: no rule changed
it, and no rule went to another context. -/
private def sameSpecification (X : CompletedDevelopment N T J C P) : Bool :=
  X.contexts.length = 1 && X.solution.S = X.specification.head

/-- The specification in each context, with the part that no program
implements. -/
private def specificationAndOpen (X : CompletedDevelopment N T J C P) :
    Groups (fun Γ => List Γ.K × List Γ.K) X.contexts :=
  .map₂ (fun _ all open_ => (all, open_)) X.specification X.unimplemented

/-- The end-to-end claim, by name: the five artifacts of the reference model
(`W, S ⊢ R` and `M, P ⊢ S`), and what is trusted. A statement of a
specification that no program implements has the mark "(no program)".
"Not empty" is the field `consistent`, and "Not vacuous" is the field
`nonvacuous`: each is always a proof in Lean.

If a rule moved a part of the machine to the environment, the claim has two
more lines: what the rules say about the inside of the machine, and the
specification of the smaller machine, which the programs implement. The claim
also has these lines if a rule went to another context. -/
def claimDoc (X : CompletedDevelopment N T J C P) : Doc :=
  let items : List (Nat × String) :=
    ((X.allImplementations.filter fun ⟨_, _, I⟩ => !decide I.NoTool).map fun ⟨n, _, I⟩ =>
      (n, Trusted.name I.result)) ++
      (numbered X.trusted).flatMap fun ⟨n, _, ts⟩ => ts.map fun t => (n, Trusted.name t)
  let trusted := items.map fun (n, name) => if X.many then s!"{contextName n}: {name}" else name
  let mark {Γ : Context F} (open_ : List Γ.K) (k : Γ.K) : String :=
    if k ∈ open_ then s!"{KeyName.name k} (no program)" else KeyName.name k
  let introduced := groupNames X.introduced
  let assumed := groupNames X.assumed
  .part "Claim" "" "" none true ([
    X.namesDoc "Requirements" "R" [(1, P.R.map KeyName.name)],
    X.namesDoc "Environment" "W" [(1, P.W.map KeyName.name)],
    X.namesDoc "Specification" "S" [(1, X.solution.S.map (mark X.unimplemented.head))]] ++
    (if X.sameSpecification ∧ introduced.all (·.2.isEmpty) then [] else [
      X.namesDoc "Inside the machine" "" (groupNames X.inside)] ++
    (if assumed.all (·.2.isEmpty) then [] else [
      X.namesDoc "Environment, added by a rule" "W" assumed]) ++ [
      X.namesDoc (if X.many then "Specification that the programs implement"
          else "Specification of the smaller machine") "S"
        ((numbered X.specificationAndOpen).map fun ⟨n, _, all, open_⟩ =>
          (n, all.map (mark open_)))]) ++ [
    X.namesDoc "Program" "" (X.allImplementations.map fun ⟨n, _, I⟩ => (n, [I.program])),
    X.namesDoc "Platform" "" (groupNames X.platform),
    .part "Not empty" "" "" none true
      [.note (if X.many
        then "proof in Lean: one behavior for each context, which agree along each step, satisfies the result of each tool, the environment, the inside of the machine, the platform, and the part of the specification that has no program"
        else "proof in Lean: one behavior satisfies the result of each tool, the environment, the inside of the machine, the platform, and the part of the specification that has no program")],
    .part "Not vacuous" "" "" none true
      [.note "proof in Lean: one behavior satisfies the environment and not the requirements"],
    .part "Trusted" "" "trust" (some trusted.length) true
      (if trusted.isEmpty then [.note "(none)"] else trusted.map Doc.note)])

/-- **Each assumption of the end-to-end claim, in full.** The part shows each
element of the list `CompletedDevelopment.assumptionItems`, and nothing else
selects what it shows. Lean proves that the list has each assumption
(`mem_assumptionItems`) and that the requirements follow from its items
(`sound_of_items`).

After the items: what the claim needs and the development cannot have as a
value. This list is the same for each development.

The result says if the part shows each element of the list. -/
def assumptionsShown (X : CompletedDevelopment N T J C P) : Bool × Doc :=
  let items := X.assumptionItems
  let none_ (ds : List Doc) := if ds.isEmpty then [Doc.note "(none)"] else ds
  -- Statements, under the number of their context if there is more than one.
  let grouped (ps : List (Nat × Doc)) : List Doc :=
    if !X.many then ps.map (·.2)
    else (ps.splitBy (·.1 == ·.1)).filterMap fun g =>
      match g with
      | [] => none
      | (n, _) :: _ => some (.part (contextName n) "" "" (some g.length) true (g.map (·.2)))
  let part (title tag text : String) (ds : List Doc) (n : Nat) : Doc :=
    .part title "" tag (some n) true (.note text :: none_ ds)
  let trusted := items.filterMap fun
    | (n, .trusted _ t) => some (Doc.part (Trusted.name t) (X.place n) "" none true [trustedDoc t])
    | _ => none
  let tools := items.filterMap fun
    | (n, .tool Δ r) => some (Doc.part (Trusted.name r) (X.place n) "" none true
        [trustedDoc r,
         .widget "certificate" (Detailed.lines KeyName.name r.certificate)
           (Detailed.detail (stmtJson Δ) r.certificate)])
    | _ => none
  let platform := items.filterMap fun
    | (n, .platform Δ k) => some (n, stmtDoc Δ "" k)
    | _ => none
  let knowledge := items.filterMap fun
    | (_, .knowledge k) => some (stmtDoc Γ "" k)
    | _ => none
  let introduced := items.filterMap fun
    | (n, .introduced Δ k) => some (n, stmtDoc Δ "" k)
    | _ => none
  let open_ := items.filterMap fun
    | (n, .unimplemented Δ k) => some (n, stmtDoc Δ "" k)
    | _ => none
  let shown := trusted.length + tools.length + platform.length + knowledge.length +
    introduced.length + open_.length
  let complete := shown == items.length
  let source : List Doc := [
    .note s!"This part shows the {items.length} items of the list CompletedDevelopment.assumptionItems.",
    .note "Lean proves that the list has each assumption of the completed development and no other item (mem_assumptionItems)."]
  (complete, .part "Assumptions" "" "" (some shown) true ([
    .note "The end-to-end claim: if each item of this part is true, the requirements are true (CompletedDevelopment.sound_of_items).",
    .part "Environment" (X.place 1) "W" (some knowledge.length) true
      (.note "The domain knowledge of the problem." :: none_ knowledge),
    part "Introduced by a rule" ""
      "What a rule says about a part that it moved from the machine to the environment, or about the environment."
      (grouped introduced) introduced.length,
    part "Platform" ""
      "What a tool assumed about what a program runs on, and what the platform gives with no tool."
      (grouped platform) platform.length,
    part "Specification with no program" ""
      "Statements of a specification that no program implements."
      (grouped open_) open_.length,
    part "Results of tools" "trust"
      "For each result: if the statements that the tool assumed are true, the statements that it proved are true. A person wrote each reading of a function, or a program made it."
      tools tools.length,
    part "Evidence that is not a proof in Lean" "trust"
      "Claims of the development that a text or a reading supports."
      trusted trusted.length] ++ source ++
    (if complete then [] else [.note "ERROR: this part does not show each item of the list."]) ++ [
    .part "Outside the development" "" "" (some 5) true [
      .note "These are needed for the claim, and they are not values of the development.",
      .note "1. Lean: its kernel checks each proof. The axioms of a theorem are in the Lean file, after the theorem.",
      .note (if X.many then
          "2. The models of the contexts agree along each step of the development: the contexts describe one system."
        else "2. The model is a model of the system that the context describes."),
      .note "3. The designation of each phenomenon and the text of each statement say what a person means (Review, Model).",
      .note "4. Each result of a tool is from a run of the tool on the named files, and the program that runs is the program that the tool read.",
      .note "5. The program that prints this report: it must print each element of the list. Lean does not verify it."]]))

/-- Each assumption of the end-to-end claim, in full: see
`assumptionsShown`. -/
def assumptionsDoc (X : CompletedDevelopment N T J C P) : Doc := X.assumptionsShown.2

/-- The part `Assumptions` shows each element of the list of the assumptions.
A program that writes a report can stop if this is false. -/
def reportComplete (X : CompletedDevelopment N T J C P) : Bool := X.assumptionsShown.1

/-- A context: its diagram, its domains and its interfaces. -/
private def contextDocs (Γ : Context F) : List Doc := [
  .part "Diagram" "" "" none true [.diagram (contextDiagram Γ.diagram ∅ none)],
  domainsDoc Γ.diagram,
  .part "Interfaces" "" "" (some (interfaceRows Γ.diagram).length) true
    [.table (interfaceRows Γ.diagram)]]

/-- The review: each line of the claim in full, in the same order. -/
def reviewDoc (X : CompletedDevelopment N T J C P) : Doc :=
  let uses := X.development.trustUses T X.solutions X.evidence
  let none_ (ds : List Doc) := if ds.isEmpty then [Doc.note "(none)"] else ds
  let steps := X.development.steps
  let model : Doc := .part "Model" "" "" none true (
    [.part "Context" "" "" none true (
       if !X.many then contextDocs Γ
       else X.contexts.zipIdx.map fun (Γ, i) =>
         .part s!"Context {i + 1}" "" "" none true
           ((steps.filter (·.1 = i + 1)).map (·.2) ++ contextDocs Γ)),
     stmtsDoc Γ "Requirements" (X.place 1) "R" true P.R] ++
    ((X.development.levelKnowledge X.solutions ∅).1.map fun ⟨n, Γ, L, W⟩ =>
      stmtsDoc Γ "Environment" (X.place n L.name) "W" true W "(none)"
        [.note (machineLine L), classesDoc L,
         .part "Diagram" "" "" none true [.diagram (problemDiagram L)]]) ++
    -- The specification of the problem, if the programs implement a different one.
    (if X.sameSpecification then [] else
      [stmtsDoc Γ "Specification" (X.place 1 X.solution.name) "S" true X.solution.S "(none)"
        [.note (if X.many then "The specification of the problem, in the words of its context. The programs implement a specification of a problem below it." else "The specification of the problem. A rule moved a part of the machine to the environment: these statements are the requirements of the smaller machine.")]]))
  let specification : Doc :=
    .part "Specification" "" "S" (some ((groupNames X.specification).map (·.2.length)).sum) true (
      (X.allImplementations.map fun ⟨n, Γ, I⟩ =>
        stmtsDoc Γ I.program (X.place n) "" true I.specification) ++
      (numbered X.unimplemented).filterMap fun ⟨n, Γ, ks⟩ =>
        if ks.isEmpty then none
        else some (stmtsDoc Γ "No program" (X.place n) "" true ks))
  let implementation : Doc := .part "Implementation" "" "" none true (
    specification ::
    X.allImplementations.map fun ⟨n, Γ, I⟩ => .part "Program" (X.place n I.program) "" none true (
      -- The specification as the tool read it.
      (match I.reading with
        | none => []
        | some r => [.part "The specification as the tool read it" r.file "" none false (
            [.note r.origin] ++
            (if r.proved.isEmpty then
              [.note "Lean proved nothing about this text."]
            else [.part "Proved in Lean" "" "" (some r.proved.length) true (r.proved.map .note)]) ++
            (if r.fileCheck.isEmpty then [] else [.note r.fileCheck]) ++
            [.note "That this text says the statements of the specification is not proved: it is a platform statement, or the reading of the certificate.",
             .statement "" r.file "" r.text []])]) ++ [
      stmtsDoc Γ "Platform" "" "" true I.platform,
      .widget "certificate" [] (Detailed.detail (stmtJson Γ) I.certificate)]))
  let trusted : Doc := .part "Trusted" "" "" none true [
    -- An implementation with no tool has a result that is true in each
    -- behavior: it is not a trusted item.
    .part "Tools" "" "trust"
        (some (X.allImplementations.filter fun ⟨_, _, I⟩ => !decide I.NoTool).length) true
      (none_ ((X.allImplementations.filter fun ⟨_, _, I⟩ => !decide I.NoTool).map
        fun ⟨n, _, I⟩ => .part I.program (X.place n) "" none true [trustedDoc I.result])),
    .part "Claims" "" "trust" (some (uses.map fun (_, _, ts) => ts.length).sum) true
      (none_ (uses.filterMap fun (n, name, ts) =>
        if ts.isEmpty then none
        else some (.part (X.place n name) "" "" none true (ts.map fun t => trustedDoc t.2))))]
  .part "Review" "" "" none true [model, implementation, trusted]

/-- **The report of a completed development**, as a document. All the
titles and the order of the parts are here, and only here:

- `Claim`: the requirements, the environment, the specification, the
  program and the platform, by name, and what is trusted;
- `Assumptions`: each assumption of the end-to-end claim in full, and what
  is outside the development;
- `Review`: each line of the claim in full;
- `Development`: the tree of rules. -/
def doc (X : CompletedDevelopment N T J C P) : List Doc :=
  [X.claimDoc,
   X.assumptionsDoc,
   X.reviewDoc,
   .part "Development" "" "" none true
     [.widget "development" (X.development.tree T X.solutions X.evidence).lines
       (X.development.treeJson T X.solutions X.evidence)]]

open Lean in
/-- A completed development as JSON, for `viewer/index.html`. -/
def reportJson (X : CompletedDevelopment N T J C P) (title : String) : Json :=
  Json.mkObj [
    ("schema", "dark-corners-report/8"),
    ("title", title),
    ("body", Json.arr (X.doc.map Doc.json).toArray)]

/-- A completed development as text. -/
def report (X : CompletedDevelopment N T J C P) (title : String) : String :=
  "\n".intercalate (title :: X.doc.flatMap (Doc.lines 0)) ++ "\n"

end CompletedDevelopment

end

namespace Report

/-- The viewer (`viewer/index.html`) with a report inside it. -/
def viewerPage (json : Lean.Json) : IO String := do
  let template ← IO.FS.readFile "viewer/index.html"
  let slot := "<script id=\"report-data\" type=\"application/json\">null</script>"
  unless (template.splitOn slot).length == 2 do
    throw <| IO.userError "viewer/index.html does not have the place for the report data"
  let data := json.compress.replace "</" "<\\/"
  return template.replace slot
    s!"<script id=\"report-data\" type=\"application/json\">{data}</script>"

/-- Print a report, or write it to the file of the first argument. The
extension of the file name selects the form: `.json` (the data for the
viewer), `.html` (the viewer with the data inside it), or text. -/
def output (title text : String) (json : Lean.Json) : List String → IO Unit
  | [] => IO.print text
  | file :: _ => do
    let path := System.FilePath.mk file
    let out ← match path.extension with
      | some "json" => pure (json.pretty ++ "\n")
      | some "html" => viewerPage json
      | _ => pure text
    if let some dir := path.parent then
      IO.FS.createDirAll dir
    IO.FS.writeFile path out
    IO.println s!"wrote {file} ({title})"

end Report
