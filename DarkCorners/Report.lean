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
  ((Render.ir a).definitions.filter (!·.isLibrary)).map (·.definitionText width)

/-- The definitions of the library that a formula names, each one with its
content as text. -/
def libraryTexts {A : Type} [Render A] (a : A) : List String :=
  ((Render.ir a).definitions.filter (·.isLibrary)).map (·.definitionText width)

/-- The lines of a report for the definitions of a formula, below the
formula. -/
def definitionBlock (defs : List String) : List String :=
  if defs.isEmpty then []
  else "with the definitions" :: (defs.flatMap (·.splitOn "\n")).map ("  " ++ ·)

/-- The name of a definition, from its text `name x y := body`. -/
def definitionHead (text : String) : String :=
  ((text.splitOn " ").headD "").trimAscii.toString

/-- The line of a report for the definitions of the library that a formula
names: their names. The part `Vocabulary` has their content. -/
def libraryLine (library : List String) : List String :=
  if library.isEmpty then []
  else [s!"and the definitions of the library (see Vocabulary): {", ".intercalate (library.map definitionHead)}"]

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
  /-- A statement. `definitions` has the content of each definition that the
  formula names. `library` has the content of each definition of the library
  that it names: a report shows these one time, in the part `Vocabulary`,
  and only their names with the statement. -/
  | statement (tag name text formula : String) (definitions : List String)
      (library : List String := [])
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

/-- The definitions of the library that the statements of a document name,
each one time. -/
partial def Doc.library : Doc → List String
  | .part _ _ _ _ _ body => (body.flatMap Doc.library).eraseDups
  | .statement _ _ _ _ _ library => library
  | _ => []

/-- A document as lines of text. A part at depth 0, 1 or 2 has an empty line
before it. -/
partial def Doc.lines (depth : Nat) : Doc → List String
  | .part title subtitle _ count _ body =>
    let head := (if subtitle.isEmpty then title else s!"{title}: {subtitle}") ++
      match count with
      | some n => s!" ({n})"
      | none => ""
    let below := (body.flatMap (Doc.lines (depth + 1))).map fun l =>
      if l.isEmpty then l else "  " ++ l
    (if depth ≤ 2 then [""] else []) ++ head :: below
  | .note text => [text]
  | .statement _ name text formula definitions library =>
    (if text.isEmpty then name else s!"{name}: {text}") ::
      (formula.splitOn "\n" ++ definitionBlock definitions ++ libraryLine library).map ("    " ++ ·)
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
  | .statement tag name text formula definitions library => Json.mkObj [
      ("t", "statement"), ("tag", tag), ("name", name), ("text", text), ("formula", formula),
      ("definitions", Json.arr (definitions.map Json.str).toArray),
      ("library", Json.arr ((library.map definitionHead).map Json.str).toArray)]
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

/-- The definitions of the library that the formula of a statement names,
each one with its content. -/
def stmtLibrary (k : Γ.K) : List String :=
  match (Γ.stmts k).statement with
  | .atom (.informal _) => []
  | _ => libraryTexts (Γ.stmts k).statement

/-- A statement: its name and text, then its body. -/
def stmtLines (k : Γ.K) : List String :=
  let head := stmtHead Γ k
  (if head.isEmpty then KeyName.name k else s!"{KeyName.name k}: {head}") ::
    ((stmtBody Γ k).splitOn "\n" ++ definitionBlock (stmtDefinitions Γ k) ++
      libraryLine (stmtLibrary Γ k)).map ("    " ++ ·)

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
is a box. The columns are: the machine, the points of the interfaces, the
domains, the requirement. The domains of `machine` are one box, with two lines on its left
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
         shape := .striped, rank := some 0 }]
  let domains : List Diagram.Node := machineBox ++
    (all.filter (· ∉ machine)).map fun d =>
      { id := KeyName.name d, label := KeyName.name d, shape := .box, rank := some 2 }
  let interfaces : List (List Diagram.Node × List Diagram.Edge) :=
    ctx.interfaces.zipIdx.map fun (I, i) =>
      let labels := (keys I.phenomena).map fun p => s!"{KeyName.name p.1}!{short p}"
      match ((keys I.domains).map box).eraseDups with
      | [] | [_] => ([], [])  -- inside the machine
      | [a, b] => ([], [{ source := a, target := b, labels := labels }])
      | ds =>
        -- An interface of three boxes or more has a point in the middle.
        let id := s!"interface {i}"
        -- The point has the phenomena as its label.
        ([{ id := id, label := "\n".intercalate labels, shape := .point, rank := some 1 }],
          ds.map fun d => { source := d, target := id })
  let reads : List (List Diagram.Node × List Diagram.Edge) :=
    match requirement with
    | none => []
    | some scope =>
      let ps := keys scope
      [([{ id := "requirement", label := "requirement", shape := .oval, rank := some 3 }],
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

/-! ### Parts of a document -/

variable (Γ) in
/-- A statement, with a label for the viewer. -/
def stmtDoc (tag : String) (k : Γ.K) : Doc :=
  .statement tag (KeyName.name k) (stmtHead Γ k) (stmtBody Γ k) (stmtDefinitions Γ k) (stmtLibrary Γ k)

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

/-- A problem with no statements: its machine, the class of each phenomenon,
and its diagram. -/
def problemDocs (P : Problem Γ) : List Doc :=
  [.note (machineLine P), classesDoc P,
   .part "Diagram" "" "" none true [.diagram (problemDiagram P)]]

/-! ### JSON -/

variable (Γ) in
def stmtJson (k : Γ.K) : Json :=
  Json.mkObj [
    ("name", KeyName.name k),
    ("text", stmtHead Γ k),
    ("formula", stmtBody Γ k),
    ("definitions", Json.arr ((stmtDefinitions Γ k).map Json.str).toArray),
    ("library", Json.arr (((stmtLibrary Γ k).map definitionHead).map Json.str).toArray),
    ("sexpr", (Render.ir (Γ.stmts k).statement).render)]

variable (Γ) in
def stmtsJson (ks : List Γ.K) : Json :=
  Json.arr (ks.map (stmtJson Γ)).toArray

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

/-- The certificate of a contract verifier: the functions that the tool
verified, the functions that it assumed, and the statements. -/
instance : Detailed VerifierCertificate where
  detail := fun {K} stmt c =>
    let list (ks : List K) : Json := Json.arr (ks.map stmt).toArray
    Json.mkObj [
      ("kind", "contract-verifier"),
      ("context", list c.context),
      ("verified", Json.arr (c.verified.map Json.str).toArray),
      ("assumedFunctions", Json.arr (c.assumed_functions.map Json.str).toArray),
      ("proves", list c.proves),
      ("other", Json.arr (c.other.map fun (label, k) =>
        Json.mkObj [("label", label), ("statement", stmt k)]).toArray),
      ("given", list c.given)]
  lines := fun {K} name c =>
    let list (ks : List K) : String := "[" ++ ", ".intercalate (ks.map name) ++ "]"
    (if c.verified.isEmpty then [] else [s!"Verified: {", ".intercalate c.verified}"]) ++
    (if c.assumed_functions.isEmpty then [] else [s!"Assumed: {", ".intercalate c.assumed_functions}"]) ++
    (if c.proves.isEmpty then [] else [s!"Proves: {list c.proves}"]) ++
    (c.other.map fun (label, k) => s!"{label}: assumed {name k}") ++
    (if c.context.isEmpty then [] else [s!"Platform assumptions: {list c.context}"]) ++
    (if c.given.isEmpty then [] else [s!"Given by the platform, with no tool: {list c.given}"])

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

/-- The obligations of a node as parts of a document. Each claim is a part:
its label and its evidence, then its sentence, the statements that the
sentence names, and the names of the items that the evidence trusts. The
part `Result` of a report has each trusted item in full. A statement is in
full one time in a node: `shown` has the statements that the node shows
before its obligations. -/
def obligationDocs {os : List (Claim B Γ)} (e : Evidence J os)
    (shown : List Γ.K := []) : List Doc :=
  (e.toList.foldl
    (fun (acc : List Doc × List Γ.K) ⟨o, j⟩ =>
      let trusted := (Justifies.trusted (B := Interpretation Γ.signature (B Γ.signature)) (T := T) j)
      let new := o.keys.filter (· ∉ acc.2)
      let sentence := match sentenceParts o.sentence with
        | [] => []
        | first :: rest =>
          [Doc.statement "" "sentence" "" ("\n".intercalate (first :: rest.map ("and " ++ ·))) []]
      let part := Doc.part (Trusted.name o) (Described.describe j) "ev" none false
        (sentence ++ new.map (stmtDoc Γ "") ++
          (if trusted.isEmpty then [] else
            [.part "Trusts" "" "trust" (some trusted.length) true
              (trusted.map fun t => .note (Trusted.name t))]))
      (acc.1 ++ [part], acc.2 ++ new))
    ([], shown)).1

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

end

section
variable {F B : Signature → Type} [∀ S, Scope S (F S)] [∀ S, Behavior S (B S)] [Restrict B]
variable [∀ S, Models (B S) (F S)] [Subst F B] [Vocabulary F B] [Report.SentenceWords F B] {N : ConsistencyNotion F B}
variable {J : ∀ Γ : Context F, Justification (Claim B Γ)}
variable [∀ S, Report.Render (F S)] [∀ Γ, Report.Described (J Γ)]
variable (T : Context F → Type) [∀ Γ, DecidableEq (T Γ)] [∀ Γ : Context F, Models (Γ.Interp B) (T Γ)]
variable [∀ Γ, Report.Trusted (T Γ)] [∀ Γ : Context F, Justifies (B := Γ.Interp B) (T Γ) (J Γ)]

open Report in
/-- **A development as parts of a document.** Each node is a part: a rule
with its goal, or an open problem. The title has the rule, the name of the
problem and the context. The subtitle has the problem with its solution on
one line. A node has these parts, in this order:

- `Problem`: the machine, the class of each phenomenon, and the diagram;
- `Environment`, `Specification`, `Requirements`: the statements, in full;
- `Obligations`: each claim that the rule or the open problem needs, with
  its evidence. A claim in another context is in a part for that context;
- for a rule that goes to another context: what became of the domains and
  the phenomena;
- the nodes of the subproblems.

The form is the same for each rule. -/
def Development.docs : {Γ : Context F} → {P : Problem Γ} →
    (D : Development N P) → (s : D.Solutions) → D.Evidence J s → (at_ : Place := {}) → Doc
  | Γ, _, .leaf P _, s, e, at_ =>
    let os := obligationDocs (J := J Γ) (B := B) (T Γ) e (P.W ++ s.S ++ P.R)
    .part s!"open {P.name} ({contextName at_.here})" (sequent P s) "" none false [
      .part "Problem" "" "" none false (problemDocs P),
      stmtsDoc Γ "Environment" "" "W" false P.W,
      stmtsDoc Γ "Specification" "" "S" false s.S,
      stmtsDoc Γ "Requirements" "" "R" false P.R,
      .part "Obligations" "" "" (some os.length) true (if os.isEmpty then [.note "(none)"] else os)]
  | Γ, _, .apply r subs, s, e, at_ =>
    let solution := r.combine fun j => (subs j).solution (s j)
    let here := obligationDocs (B := B) (T Γ) e.1 (r.goal.W ++ solution.S ++ r.goal.R)
    let below := (List.finRange r.arity).flatMap fun j =>
      let n := (at_.below r subs j).here
      let ds := obligationDocs (B := B) (T _) (e.2 j).1
      if n = at_.here ∨ ds.isEmpty then ds
      else [.part s!"In {contextName n}" "" "" (some ds.length) true ds]
    let count := here.length + ((List.finRange r.arity).map fun j => (e.2 j).1.toList.length).sum
    .part s!"{r.name} {r.goal.name} ({contextName at_.here})" (sequent r.goal solution) "" none true (
      [.part "Problem" "" "" none false (problemDocs r.goal),
       stmtsDoc Γ "Environment" "" "W" false r.goal.W,
       stmtsDoc Γ "Specification" "" "S" false solution.S,
       stmtsDoc Γ "Requirements" "" "R" false r.goal.R,
       .part "Obligations" "" "" (some count) true
         (if here.isEmpty ∧ below.isEmpty then [.note "(none)"] else here ++ below)] ++
      ((List.finRange r.arity).flatMap fun j =>
        stepDocs at_.here (at_.below r subs j).here r.name (r.link j)) ++
      ((List.finRange r.arity).map fun j =>
        (subs j).docs (s j) (e.2 j).2 (at_.below r subs j)))

open Report in
/-- The open problems of a development. Each one has the number of its
context, the names of the statements of its specification, its name, and its
parts with no statements (`problemDocs`). -/
def Development.openProblems : {Γ : Context F} → {P : Problem Γ} →
    (D : Development N P) → D.Solutions → (at_ : Place := {}) →
      List (Nat × List String × String × List Doc)
  | _, _, .leaf P _, s, at_ => [(at_.here, s.S.map KeyName.name, P.name, problemDocs P)]
  | _, _, .apply r subs, s, at_ => (List.finRange r.arity).flatMap fun j =>
      (subs j).openProblems (s j) (at_.below r subs j)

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

/-- A trusted item, as a widget. -/
private def trustedDoc {T' : Type} [Trusted T'] (t : T') : Doc :=
  .widget "trusted" (Trusted.lines t) (Trusted.json t)

/-- **Each assumption of the result, in full, in five groups.** The part
shows each element of the list `CompletedDevelopment.assumptionItems`, and
nothing else selects what it shows. Lean proves that the list has each
assumption (`mem_assumptionItems`) and that the requirements follow from its
items (`sound_of_items`).

The groups say what an assumption is about. They do not say how the
development got it: the part `Development` shows that.

- `Environment`: the domain knowledge of the problem, and each statement
  that a rule introduced.
- `Program`: what a program must do and no tool proved: a statement of a
  specification with no program, and a platform statement that only an
  implementation with no tool has.
- `Platform`: what a tool assumed about what a program runs on.
- `Tools`: the result of each tool.
- `Readings`: each claim of the development that a text or a reading
  supports, and no proof in Lean.

The result says if the part shows each element of the list. -/
def assumptionsShown (X : CompletedDevelopment N T J C P) : Bool × Doc :=
  let items := X.assumptionItems
  let group (title tag text : String) (ds : List Doc) : Doc :=
    .part title "" tag (some ds.length) true
      (if ds.isEmpty then [.note "(none)"] else .note text :: ds)
  -- The platform statements of the implementations with a tool, by the number
  -- of the context and the name.
  let toolPlatform : List (Nat × String) := X.allImplementations.flatMap fun ⟨n, _, I⟩ =>
    if decide I.NoTool then [] else I.platform.map fun k => (n, KeyName.name k)
  let environment := items.filterMap fun
    | (_, .knowledge k) => some (stmtDoc Γ "" k)
    | (_, .introduced Δ k) => some (stmtDoc Δ "" k)
    | _ => none
  let program := items.filterMap fun
    | (_, .unimplemented Δ k) => some (stmtDoc Δ "" k)
    | (n, .platform Δ k) =>
      if (n, KeyName.name k) ∈ toolPlatform then none else some (stmtDoc Δ "" k)
    | _ => none
  let platform := items.filterMap fun
    | (n, .platform Δ k) =>
      if (n, KeyName.name k) ∈ toolPlatform then some (stmtDoc Δ "" k) else none
    | _ => none
  let tools := items.filterMap fun
    | (_, .tool _ r) => some (trustedDoc r)
    | _ => none
  let readings := items.filterMap fun
    | (_, .trusted _ t) => some (trustedDoc t)
    | _ => none
  let shown := environment.length + program.length + platform.length + tools.length +
    readings.length
  let complete := shown == items.length
  (complete, .part "Assumptions" "" "" (some shown) true ([
    .note "Complete: Lean proves that this list has each assumption of the result (mem_assumptionItems)."] ++
    (if complete then [] else [.note "ERROR: this part does not show each item of the list."]) ++ [
    group "Environment" "W"
      "What is true of the environment of the machine."
      environment,
    group "Program" "S"
      "What a program must do, and no tool proved."
      program,
    group "Platform" ""
      "What a tool assumed about what a program runs on."
      platform,
    group "Tools" "trust"
      "For each result: if the statements that the tool assumed are true, the statements that it proved are true."
      tools,
    group "Readings" "trust"
      "Claims of the development that a text or a reading supports, and no proof in Lean."
      readings]))

/-- **The result.** The first part of a report:

- the end-to-end theorem in one sentence (`sound_of_items`);
- `Requirements`: the requirements of the problem, in full;
- `Implementation`: each program;
- `Consistent`: the field `consistent`, always a proof in Lean;
- `Problem is not vacuous`: the field `nonvacuous`, always a proof in Lean;
- `Assumptions`: each assumption in full (`assumptionsShown`);
- `Also trusted`: what the result needs and the development cannot have as a
  value. This list is the same for each development. -/
def resultDoc (X : CompletedDevelopment N T J C P) : Doc :=
  let programs := (X.allImplementations.map fun ⟨_, _, I⟩ => I.program).eraseDups
  .part "Result" "" "" none true [
    .note s!"The requirements are true in each behavior in which the {X.assumptionItems.length} assumptions are true. Proof in Lean (CompletedDevelopment.sound_of_items).",
    stmtsDoc Γ "Requirements" "" "R" true P.R,
    .part "Implementation" "" "" (some programs.length) true
      (if programs.isEmpty then [.note "(none)"] else programs.map Doc.note),
    .part "Consistent" "" "" none true
      [.note (if X.many
        then "Proof in Lean: one behavior for each context, which agree along each step, satisfies all the assumptions."
        else "Proof in Lean: one behavior satisfies all the assumptions.")],
    .part "Problem is not vacuous" "" "" none true
      [.note "Proof in Lean: one behavior satisfies the environment of the problem and not the requirements."],
    X.assumptionsShown.2,
    .part "Also trusted" "" "trust" (some 5) false [
      .note "The result needs these, and they are not values of the development. The list of the assumptions does not have them.",
      .note "1. Lean: its kernel checks each proof. The axioms of a theorem are in the Lean file, after the theorem.",
      .note (if X.many then
          "2. The models of the contexts agree along each step of the development: the contexts describe one system."
        else "2. The model is a model of the system that the context describes."),
      .note "3. The designation of each phenomenon and the text of each statement say what a person means (Vocabulary).",
      .note "4. Each result of a tool is from a run of the tool on the named files, and the program that runs is the program that the tool read.",
      .note "5. The program that prints this report: it must print each element of the list. Lean does not verify it."]]

/-- The part `Assumptions` shows each element of the list of the assumptions.
A program that writes a report can stop if this is false. -/
def reportComplete (X : CompletedDevelopment N T J C P) : Bool := X.assumptionsShown.1

/-- **The vocabulary: what the words of the statements mean.** For each
context: its domains, each with its phenomena and their designations, and its
interfaces.

The problems are not here. The part `Development` has each problem with its
diagram, at its rule. -/
def vocabularyDoc (X : CompletedDevelopment N T J C P) (library : List String := []) : Doc :=
  let context (Δ : Context F) : List Doc := [
    domainsDoc Δ.diagram,
    .part "Interfaces" "" "" (some (interfaceRows Δ.diagram).length) true
      [.table (interfaceRows Δ.diagram)]]
  .part "Vocabulary" "" "" none true (
    (if !X.many then context Γ
    else X.contexts.zipIdx.map fun (Δ, i) =>
      .part s!"Context {i + 1}" "" "" none true (context Δ)) ++
    (if library.isEmpty then [] else
      [.part "Library" "" "" (some library.length) true (
        .note "The definitions of the library DarkCorners that the statements of this report name. They are the same for each development. A statement shows only their names." ::
        library.map fun text => .statement "" (definitionHead text) "" text [])]))

/-- **The implementations: what was proved about each program.** For each
one: the open problem that the program is the machine of, the statements of
the specification that the program implements, the specification as the tool
read it, and the certificate of the tool.

The open problem of an implementation is each open problem of the same
context that has a statement of the implementation in its specification.

The platform statements are not here as a list: the part `Result` has each
one, and the certificate names them. -/
def implementationDoc (X : CompletedDevelopment N T J C P) : Doc :=
  let open_ := X.development.openProblems X.solutions
  .part "Implementation" "" "" (some X.allImplementations.length) true (
    if X.allImplementations.isEmpty then [.note "(none)"] else
    X.allImplementations.map fun ⟨n, Γ, I⟩ => .part "Program" (X.place n I.program) "" none true (
      ((open_.filter fun (m, S, _, _) =>
          m == n && I.specification.any fun k => S.contains (KeyName.name k)).map
        fun (_, _, name, ds) => Doc.part "Problem" name "" none false ds) ++
      [stmtsDoc Γ "Specification" "" "S" true I.specification] ++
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
      .widget "certificate" (Detailed.lines KeyName.name I.certificate)
        (Detailed.detail (stmtJson Γ) I.certificate)]))

/-- **The report of a completed development**, as a document. All the
titles and the order of the parts are here, and only here:

- `Result`: the theorem, the requirements in full, the programs, and each
  assumption in full, in five groups;
- `Implementation`: for each program, its problem, its specification, the
  specification as the tool read it, and the certificate;
- `Development`: the tree of rules, with each problem, its diagram and its
  statements;
- `Vocabulary`: for each context, its domains, its phenomena and its
  interfaces, and each definition of the library that a statement names. -/
def doc (X : CompletedDevelopment N T J C P) : List Doc :=
  let parts := [X.resultDoc,
    X.implementationDoc,
    .part "Development" "" "" none true
      [X.development.docs T X.solutions X.evidence]]
  parts ++ [X.vocabularyDoc (parts.flatMap Doc.library).eraseDups]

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
