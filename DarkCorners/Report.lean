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
- the problem of the development;
- the tree of the development: each cut, and each claim with its `W`, `S` and
  `R`, and its evidence;
- what the development trusts.

A formula is printed with the usual symbols (`DarkCorners.IR.pretty`). The
JSON also has each formula in the form for tools, in the field `sexpr`.

The report does not name the theorems that prove the claims. For that, a
program must read the Lean terms.
-/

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

/-! ## Evidence as text -/

/-- A certificate that a report can show in detail: its parts as JSON. The
default is no detail. -/
class Detailed (C : Type) where
  detail : C → Json

instance (priority := low) {C : Type} : Detailed C where
  detail := fun _ => Json.null

/-- A source of evidence that a report can describe: as one line of text, and
as JSON. The JSON has the field `source`. -/
class Described {X : Type} (J : Justification X) where
  describe : {x : X} → J x → String
  json : {x : X} → J x → Json

instance {B X : Type} [Models B X] : Described (ByProof B (X := X)) where
  describe := fun _ => "proof in Lean"
  json := fun _ => Json.mkObj [("source", "proof")]

instance {X : Type} : Described (ByText (A := X)) where
  describe := fun {x} (j : ByText x) => "text: " ++ (show String from j)
  json := fun {x} (j : ByText x) =>
    Json.mkObj [("source", "text"), ("text", (show String from j))]

instance {Sig : Signature} {A C : Type} [Scope Sig A] [Render A]
    [Certificate (Formula (Statement Sig A)) C] [Detailed C] :
    Described (ByCertificate (Sig := Sig) (A := A) C) where
  describe := fun j => "certificate: " ++ Certificate.describe j.certificate
  json := fun j =>
    let formulas (fs : List (Formula (Statement Sig A))) : Json :=
      Json.arr (fs.map fun f => Json.str (pretty f)).toArray
    Json.mkObj [
      ("source", "certificate"),
      ("description", Certificate.describe j.certificate),
      ("complete", Certificate.complete j.certificate),
      ("assumed", formulas (Certificate.assumed j.certificate)),
      ("proved", formulas (Certificate.proved j.certificate)),
      ("detail", Detailed.detail j.certificate)]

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

/-! ## Parts of a report -/

unsafe def phenomenaImpl (Sig : Signature) : List Sig.Phenomenon :=
  Quot.unquot (Finset.univ : Finset Sig.Phenomenon).val

/-- The phenomena of a signature, as a list. A program can calculate it. A
proof cannot use it. -/
@[implemented_by phenomenaImpl]
opaque phenomena (Sig : Signature) : List Sig.Phenomenon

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

section
variable {Sig : Signature} {A : Type} [Scope Sig A] [Render A]

/-- The names of a list of statements. -/
def names (ss : List (Stmt Sig A)) : String :=
  "[" ++ ", ".intercalate (ss.map (·.name)) ++ "]"

/-- A statement: its name and text, then its formula. -/
def stmtLines (s : Stmt Sig A) : List String :=
  s!"{s.name}: {s.text}" :: ((pretty s.statement).splitOn "\n").map ("    " ++ ·)

/-- A list of statements with a title. -/
def stmtSection (title : String) (ss : List (Stmt Sig A)) : List String :=
  if ss.isEmpty then [s!"{title}: (none)"]
  else s!"{title}:" :: ss.flatMap fun s => (stmtLines s).map ("  " ++ ·)

/-- A problem on one line. -/
def sequent (P : Problem Sig A) : String :=
  s!"{names P.W}, {names P.S} ⊢ {names P.R}"

/-- The class of each phenomenon in a problem. -/
def classesLine (P : Problem Sig A) : String :=
  "phenomena: " ++ ", ".intercalate ((phenomena Sig).map fun p =>
    s!"{Sig.phenomenonName p} {className (P.phenomenonClass p)}")

/-- The first statement of each name. -/
def firstOfEachName (ss : List (Stmt Sig A)) : List (Stmt Sig A) :=
  ss.foldl (fun acc s => if acc.any (·.name == s.name) then acc else acc ++ [s]) []

/-- A realizability claim on one line. -/
def claimLine (c : RealizabilityClaim Sig A) : String :=
  s!"realizable: {c.problem.name}"

/-! ### JSON -/

def stmtJson (s : Stmt Sig A) : Json :=
  Json.mkObj [
    ("name", s.name),
    ("text", s.text),
    ("formula", pretty s.statement),
    ("sexpr", (Render.ir s.statement).render)]

def stmtsJson (ss : List (Stmt Sig A)) : Json :=
  Json.arr (ss.map stmtJson).toArray

def problemJson (P : Problem Sig A) : Json :=
  Json.mkObj [
    ("name", P.name),
    ("classes", Json.arr ((phenomena Sig).map fun p => Json.mkObj [
      ("phenomenon", Sig.phenomenonName p),
      ("class", className (P.phenomenonClass p))]).toArray),
    ("W", stmtsJson P.W),
    ("S", stmtsJson P.S),
    ("R", stmtsJson P.R)]

def claimJson (c : RealizabilityClaim Sig A) : Json :=
  Json.mkObj [("claim", "realizable"), ("problem", problemJson c.problem)]

/-- The certificate of a contract verifier, with the readings of each
function. -/
instance : Detailed (VerifierCertificate Sig A) where
  detail := fun c =>
    let reading (r : FunctionReading Sig A) : Json := Json.mkObj [
      ("function", r.function),
      ("atCall", stmtsJson r.atCall),
      ("afterCall", stmtsJson r.afterCall)]
    Json.mkObj [
      ("kind", "contract-verifier"),
      ("context", stmtsJson c.context),
      ("entryProved", Json.arr (c.entry_proved.map reading).toArray),
      ("externAssumed", Json.arr (c.extern_assumed.map reading).toArray),
      ("other", Json.arr (c.other.map fun (label, s) =>
        Json.mkObj [("label", label), ("statement", stmtJson s)]).toArray)]

end

end Report

/-! ## The report of a development -/

section
variable {Sig : Signature} {A B : Type} [Scope Sig A] [Behavior Sig B] [Models B A]
variable {Jₚ : Justification (Problem Sig A)} {Jᵣ : Justification (RealizabilityClaim Sig A)}
variable [Report.Render A] [Report.Described Jₚ] [Report.Described Jᵣ]
variable [Justifies (B := Structure Sig B) (Stmt Sig A) Jₚ]
variable [Justifies (B := Interpretation Sig B) (RealizabilityClaim Sig A) Jᵣ]

open Report in
/-- The tree of a development. Each node has the name of its problem. -/
def Development.tree {P : Problem Sig A} (d : Development B Jₚ Jᵣ P) : Tree :=
  match d with
  | Development.claim P _ _ realizable adequate =>
    let trustedₚ := Justifies.trusted (B := Structure Sig B) (T := Stmt Sig A) adequate
    let trustedᵣ :=
      Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim Sig A) realizable
    let body :=
      [classesLine P] ++
      stmtSection "W" P.W ++
      stmtSection "S" P.S ++
      stmtSection "R" P.R ++
      [s!"adequate: {Described.describe adequate}"] ++
      (if trustedₚ.isEmpty then [] else
        "  trusts:" :: trustedₚ.flatMap fun s => (stmtLines s).map ("    " ++ ·)) ++
      [s!"realizable: {Described.describe realizable}"] ++
      (if trustedᵣ.isEmpty then [] else
        "  trusts:" :: trustedᵣ.map fun c => "    " ++ claimLine c)
    .node s!"claim {P.name}: {sequent P}" body []
  | Development.expand name P₁ P₂ _ subproblem _ d₁ d₂ =>
    let P := Problem.cut name P₁ P₂ subproblem
    .node s!"cut {P.name} on {names P₁.S}: {sequent P}" [] [d₁.tree, d₂.tree]

open Report Lean in
/-- The tree of a development as JSON. -/
def Development.treeJson {P : Problem Sig A} (d : Development B Jₚ Jᵣ P) : Json :=
  match d with
  | Development.claim P _ _ realizable adequate =>
    let trustedₚ := Justifies.trusted (B := Structure Sig B) (T := Stmt Sig A) adequate
    let trustedᵣ :=
      Justifies.trusted (B := Interpretation Sig B) (T := RealizabilityClaim Sig A) realizable
    Json.mkObj [
      ("kind", "claim"),
      ("problem", problemJson P),
      ("adequate", Json.mkObj [
        ("evidence", Described.json adequate),
        ("trusted", stmtsJson trustedₚ)]),
      ("realizable", Json.mkObj [
        ("evidence", Described.json realizable),
        ("trusted", Json.arr (trustedᵣ.map claimJson).toArray)])]
  | Development.expand name P₁ P₂ _ subproblem _ d₁ d₂ =>
    Json.mkObj [
      ("kind", "cut"),
      ("on", stmtsJson P₁.S),
      ("problem", problemJson (Problem.cut name P₁ P₂ subproblem)),
      ("children", Json.arr #[d₁.treeJson, d₂.treeJson])]

open Report Lean in
/-- A development as JSON, for `viewer/index.html`. -/
def Development.reportJson {P : Problem Sig A} (d : Development B Jₚ Jᵣ P) (title : String) :
    Json :=
  Json.mkObj [
    ("schema", "dark-corners-report/2"),
    ("title", title),
    ("phenomena", Json.arr ((phenomena Sig).map fun p => Json.mkObj [
      ("name", Sig.phenomenonName p),
      ("designation", (Sig.designation p).description)]).toArray),
    ("problem", problemJson P),
    ("tree", d.treeJson),
    ("trusted", Json.mkObj [
      ("adequacy", stmtsJson (firstOfEachName d.trusted)),
      ("realizability", Json.arr (d.trustedRealizable.map claimJson).toArray)])]

open Report in
/-- A development as text. -/
def Development.report {P : Problem Sig A} (d : Development B Jₚ Jᵣ P) (title : String) :
    String :=
  let trustedₚ := firstOfEachName d.trusted
  let trustedᵣ := d.trustedRealizable
  let none_ (ls : List String) := if ls.isEmpty then ["  (nothing)"] else ls
  let lines : List String :=
    [title, "", "Phenomena:"] ++
    ((phenomena Sig).map fun p =>
      s!"  {Sig.phenomenonName p}: {(Sig.designation p).description}") ++
    ["", s!"Problem: {P.name}"] ++
    ([classesLine P] ++ stmtSection "W" P.W ++ stmtSection "S" P.S ++ stmtSection "R" P.R).map
      ("  " ++ ·) ++
    ["", "Development:"] ++
    d.tree.lines.map ("  " ++ ·) ++
    ["", "Trusted for adequacy:"] ++
    none_ (trustedₚ.flatMap fun s => (stmtLines s).map ("  " ++ ·)) ++
    ["", "Trusted for realizability:"] ++
    none_ (trustedᵣ.map fun c => "  " ++ claimLine c)
  "\n".intercalate lines ++ "\n"

end
