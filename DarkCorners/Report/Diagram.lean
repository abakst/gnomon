module

public import Lean.Data.Json

/-!
# Diagrams

A `Report.Diagram` is a graph to draw: nodes with a label and a shape, and
edges with labels. It says nothing about positions. A renderer calculates
them.

- `Diagram.lines`: the edges as text.
- `Diagram.svg`: a picture in SVG. The nodes are in columns. If each node
  has a `rank`, that is its column. If not, the node with the most edges is
  in the first column, and each other node is in the column after its
  nearest neighbor.
- `Diagram.json`: the nodes, the edges and the picture.

The picture uses `currentColor` for lines and text, and the CSS variable
`--diagram-bg` for the background of a label.
-/

@[expose] public section

namespace Report

open Lean (Json)

/-- The shape of a node. -/
inductive Diagram.Shape where
  /-- A rectangle. -/
  | box
  /-- A rectangle with two vertical lines on its left side. -/
  | striped
  /-- An ellipse with a dashed border. -/
  | oval
  /-- A small filled circle. Its label, if it has one, is on its left side,
  with one line for each line of the label. -/
  | point
  deriving DecidableEq, Repr, Inhabited

def Diagram.Shape.name : Diagram.Shape → String
  | .box => "box" | .striped => "striped" | .oval => "oval" | .point => "point"

/-- A node. An edge refers to it by `id`. -/
structure Diagram.Node where
  id : String
  label : String
  shape : Diagram.Shape := .box
  /-- The column of the node, if the diagram gives it. The renderer uses the
  columns of the diagram only if each node has one. -/
  rank : Option Nat := none
  deriving Inhabited

/-- An edge between two nodes. It has no direction. Each label is one line. -/
structure Diagram.Edge where
  source : String
  target : String
  labels : List String := []
  dashed : Bool := false
  /-- If false, a renderer does not use the edge to select the column of a
  node. -/
  ranks : Bool := true

/-- A graph to draw. -/
structure Diagram where
  nodes : List Diagram.Node
  edges : List Diagram.Edge

namespace Diagram

/-- The label of the node `id`, or `id` if there is no such node or the
label is empty. -/
def labelOf (d : Diagram) (id : String) : String :=
  match d.nodes.find? (·.id == id) with
  | some n => if n.label.isEmpty then id else n.label.replace "\n" ", "
  | none => id

/-- A diagram as text: one line for each edge. -/
def lines (d : Diagram) : List String :=
  d.edges.map fun e =>
    let link := if e.dashed then "- -" else "—"
    let head := s!"{d.labelOf e.source} {link} {d.labelOf e.target}"
    if e.labels.isEmpty then head else s!"{head}: {", ".intercalate e.labels}"

/-! ## Layout -/

/-- The edges as pairs of positions in the list of nodes. An edge to an
unknown node and an edge from a node to itself are not in the result. -/
def indexed (d : Diagram) : List (Nat × Nat × Edge) :=
  let ids := d.nodes.toArray.map (·.id)
  d.edges.filterMap fun e =>
    match ids.findIdx? (· == e.source), ids.findIdx? (· == e.target) with
    | some a, some b => if a = b then none else some (a, b, e)
    | _, _ => none

/-- The neighbors of the node `i`. -/
def neighbors (es : List (Nat × Nat)) (i : Nat) : List Nat :=
  es.filterMap fun (a, b) => if a = i then some b else if b = i then some a else none

partial def spread (es : List (Nat × Nat)) (layer : Array (Option Nat))
    (frontier : List Nat) (k : Nat) : Array (Option Nat) :=
  let next := (frontier.flatMap (neighbors es)).eraseDups.filter fun j => layer[j]!.isNone
  if next.isEmpty then layer
  else spread es (next.foldl (fun l j => l.set! j (some (k + 1))) layer) next (k + 1)

partial def assign (n : Nat) (es : List (Nat × Nat)) (layer : Array (Option Nat)) :
    Array (Option Nat) :=
  let degree (i : Nat) := (neighbors es i).length
  let free := (List.range n).filter fun i => layer[i]!.isNone && degree i > 0
  match free.foldl (fun best i =>
      match best with
      | none => some i
      | some b => if degree i > degree b then some i else some b) none with
  | none => layer
  | some root => assign n es (spread es (layer.set! root (some 0)) [root] 0)

/-- The column of each node. The node with the most edges is in column 0, and
each other node is one column after its nearest neighbor. A node with no
edge that ranks is in a last column of its own. -/
def columns (d : Diagram) : Array Nat :=
  if d.nodes.all (·.rank.isSome) then
    -- The columns of the diagram, with no empty column between.
    let ranks := d.nodes.map fun x => x.rank.getD 0
    let used := ranks.eraseDups.mergeSort
    (ranks.map fun r => (used.findIdx? (· = r)).getD 0).toArray
  else
  let n := d.nodes.length
  let es := d.indexed.filterMap fun (a, b, e) => if e.ranks then some (a, b) else none
  let layer := assign n es (Array.replicate n none)
  let last := layer.foldl (fun m l => match l with | some k => max m (k + 1) | none => m) 0
  layer.map fun l => l.getD last

/-- A node with its place: the column, the row in the column, the center and
the size. -/
structure Placed where
  node : Node
  column : Nat
  row : Nat
  cx : Int
  cy : Int
  w : Int
  h : Int

def textWidth (s : String) : Int := 7 * s.length

def size (n : Node) : Int × Int :=
  match n.shape with
  | .box => (max 70 (textWidth n.label + 24), 34)
  | .striped => (max 70 (textWidth n.label + 42), 34)
  | .oval => (textWidth n.label + 44, 40)
  | .point => (6, 6)

/-- The order of the nodes in each column: a node is near the neighbors that
it has in the columns before. The result has, for each column, the positions
of its nodes in the list of nodes. -/
def order (d : Diagram) (col : Array Nat) : List (List Nat) :=
  let n := d.nodes.length
  let es := d.indexed.map fun (a, b, _) => (a, b)
  let count := col.foldl (fun m k => max m (k + 1)) 0
  let step (acc : List (List Nat) × Array Float) (k : Nat) : List (List Nat) × Array Float :=
    let (done, pos) := acc
    let members := (List.range n).filter fun i => col[i]! = k
    let key (i : Nat) : Float :=
      let before := (neighbors es i).filter fun j => col[j]! < k
      -- a node with no edge is after the other nodes
      if (neighbors es i).isEmpty then 2.0
      else if before.isEmpty then 0.5
      else (before.foldl (fun s j => s + pos[j]!) 0.0) / before.length.toFloat
    let sorted := (members.map fun i => (key i, i)).mergeSort (fun a b => a.1 ≤ b.1)
    let m := sorted.length
    let pos := (sorted.zipIdx).foldl
      (fun p ((_, i), r) => p.set! i ((r.toFloat + 0.5) / m.toFloat)) pos
    (done ++ [sorted.map (·.2)], pos)
  ((List.range count).foldl step ([], Array.replicate n 0.5)).1

/-- The form of an edge in the picture. -/
inductive Route where
  | line (x₁ y₁ x₂ y₂ : Int)
  /-- A curve with two control points. -/
  | curve (x₁ y₁ ax ay bx «by» x₂ y₂ : Int)
  /-- Horizontal and vertical lines through the points, with round corners. -/
  | steps (points : List (Int × Int))

/-- An edge with its form and the center of its labels. -/
structure Routed where
  edge : Edge
  route : Route
  lx : Int
  ly : Int

/-- A diagram with all positions. `top` and `bottom` are the limits of the
picture in the vertical direction. -/
structure Layout where
  nodes : List Placed
  edges : List Routed
  width : Int
  top : Int
  bottom : Int

def layout (d : Diagram) : Layout :=
  let nodes := d.nodes.toArray
  let col := d.columns
  let ord := d.order col
  let es := d.indexed
  let labelWidth (e : Edge) : Int := e.labels.foldl (fun m l => max m (textWidth l)) 0
  let labelLines : Int := es.foldl (fun m (_, _, e) => max m e.labels.length) 0
  let slot : Int := 40 + max 30 (15 * labelLines + 16)
  let rowOf (i : Nat) : Nat := ((ord.getD col[i]! []).findIdx? (· = i)).getD 0
  let colWidth (k : Nat) : Int :=
    (ord.getD k []).foldl (fun m i => max m (size nodes[i]!).1) 0
  -- The space after the column `k`: for the labels of the edges that go to
  -- the next column, and for the edges of the column that go around a node.
  let gap (k : Nat) : Int :=
    es.foldl (fun m (a, b, e) =>
      let (ka, kb) := (min col[a]! col[b]!, max col[a]! col[b]!)
      -- a point of the next column has its label on its left side
      let m := (ord.getD (k + 1) []).foldl (fun m i =>
        if nodes[i]!.shape == .point ∧ !nodes[i]!.label.isEmpty then
          max m (((nodes[i]!.label.splitOn "\n").foldl (fun w l => max w (textWidth l)) 0) + 70)
        else m) m
      if ka = k ∧ kb = k + 1 then max m (labelWidth e + 44)
      -- an edge over more than one column has its labels in its last space
      else if ka < k ∧ kb = k + 1 then max m (labelWidth e + 100)
      else if ka = k ∧ kb = k ∧ (rowOf a + 1 != rowOf b ∧ rowOf b + 1 != rowOf a) then
        max m (labelWidth e + 90)
      else m) 80
  let left (k : Nat) : Int := (List.range k).foldl (fun x j => x + colWidth j + gap j) 0
  let rows : Int := ord.foldl (fun m l => max m l.length) 0
  let height : Int := rows * slot - (slot - 40)
  let place (i : Nat) : Placed :=
    let k := col[i]!
    let r := rowOf i
    let (w, h) := size nodes[i]!
    let members : Int := (ord.getD k []).length
    let offset := (height - (members * slot - (slot - 40))) / 2
    { node := nodes[i]!, column := k, row := r,
      cx := left k + colWidth k / 2, cy := offset + r * slot + 20, w := w, h := h }
  let grid := (List.range nodes.size).map place
  -- A point is at the mean height of its neighbors in the next column, so
  -- that its lines do not cross the lines of the other points. If it has no
  -- such neighbor, it is at the mean height of all its neighbors.
  let pairs := es.map fun (a, b, _) => (a, b)
  let isPoint (i : Nat) : Bool := nodes[i]!.shape == .point
  let mean (i : Nat) : Int :=
    let all := (neighbors pairs i).filter (!isPoint ·)
    let next := all.filter fun j => col[j]! = col[i]! + 1
    let use := if next.isEmpty then all else next
    if use.isEmpty then (place i).cy
    else (use.foldl (fun s j => s + (place j).cy) (0 : Int)) / use.length
  -- The lines over more than one column, between two nodes that are not points.
  let long : List (Placed × Placed) := es.filterMap fun (a, b, _) =>
    let (p, q) := (place a, place b)
    let (p, q) := if q.column < p.column then (q, p) else (p, q)
    if p.column + 1 < q.column ∧ !isPoint a ∧ !isPoint b then some (p, q) else none
  let lineY (p q : Placed) (x : Int) : Int :=
    let (x₁, x₂) := (p.cx + p.w / 2, q.cx - q.w / 2)
    p.cy + (q.cy - p.cy) * (x - x₁) / (max 1 (x₂ - x₁))
  -- A point is not on a long line and not near a point before it. If it is,
  -- it moves down.
  let settle (fixed : List Placed) (o : Placed) : Placed := Id.run do
    let mut o := o
    for _ in [0:40] do
      -- the labels of two points have room
      let room (f : Placed) : Nat :=
        7 * ((f.node.label.splitOn "\n").length + (o.node.label.splitOn "\n").length) + 6
      let bad := fixed.any (fun f => f.column = o.column ∧ (f.cy - o.cy).natAbs < room f) ||
        long.any (fun (p, q) => p.column < o.column ∧ o.column < q.column ∧
          (lineY p q o.cx - o.cy).natAbs < 14)
      if bad then o := { o with cy := o.cy + 8 } else break
    return o
  let points : List Placed :=
    (((List.range nodes.size).filter isPoint).map fun i => { place i with cy := mean i })
      |>.mergeSort (fun a b => a.cy ≤ b.cy)
      |>.foldl (fun fixed o => fixed ++ [settle fixed o]) []
  let place (i : Nat) : Placed :=
    if isPoint i then (points.find? (·.node.id == nodes[i]!.id)).getD (place i) else place i
  let placed := (List.range nodes.size).map place
  let _ := grid
  -- No node of a column between `p` and `q` is near the line from `p` to `q`.
  let clear (p q : Placed) : Bool :=
    let (x₁, x₂) := (p.cx + p.w / 2, q.cx - q.w / 2)
    placed.all fun o =>
      !(p.column < o.column ∧ o.column < q.column) ||
        (let y := p.cy + (q.cy - p.cy) * (o.cx - x₁) / (max 1 (x₂ - x₁))
         let slope := (q.cy - p.cy).natAbs * (o.w / 2 + 6) / (max 1 (x₂ - x₁)).natAbs
         (y - o.cy).natAbs > o.h / 2 + 8 + slope)
  let step (acc : List Routed × Nat × Nat) (x : Nat × Nat × Edge) : List Routed × Nat × Nat :=
    let (done, above, below) := acc
    let (a, b, e) := x
    let (p, q) := (place a, place b)
    -- `p` is in the column before, or in the row above.
    let (p, q) := if q.column < p.column ∨ (q.column = p.column ∧ q.row < p.row)
      then (q, p) else (p, q)
    if p.column = q.column then
      if p.row + 1 = q.row then
        let (y₁, y₂) := (p.cy + p.h / 2, q.cy - q.h / 2)
        (done ++ [⟨e, .line p.cx y₁ q.cx y₂, p.cx, (y₁ + y₂) / 2⟩], above, below)
      else
        let (x₁, x₂) := (p.cx + p.w / 2, q.cx + q.w / 2)
        let out := left p.column + colWidth p.column + 50
        (done ++ [⟨e, .curve x₁ p.cy out p.cy out q.cy x₂ q.cy,
          (x₁ + 6 * out + x₂) / 8, (p.cy + q.cy) / 2⟩], above, below)
    else
      let (x₁, x₂) := (p.cx + p.w / 2, q.cx - q.w / 2)
      if p.column + 1 = q.column then
        (done ++ [⟨e, .line x₁ p.cy x₂ q.cy, (x₁ + x₂) / 2, (p.cy + q.cy) / 2⟩], above, below)
      else if clear p q then
        -- No node is in the way: a line, with the labels near its end.
        (done ++ [⟨e, .line x₁ p.cy x₂ q.cy, (x₁ + 3 * x₂) / 4, (p.cy + 3 * q.cy) / 4⟩],
          above, below)
      else
        -- The edge goes around the columns between, above or below them.
        let up := decide ((p.cy + q.cy) / 2 ≤ height / 2)
        let nth : Int := if up then above else below
        let clear : Int := if up then -24 - 26 * nth else height + 24 + 26 * nth
        -- Each such edge has its own vertical lines, so that two edges do
        -- not look like one.
        let out := left p.column + colWidth p.column + 14 + 10 * nth
        let back := left q.column - 14 - 10 * nth
        (done ++ [⟨e, .steps [(x₁, p.cy), (out, p.cy), (out, clear), (back, clear),
            (back, q.cy), (x₂, q.cy)], (out + back) / 2, clear⟩],
          if up then above + 1 else above, if up then below else below + 1)
  let (routed, above, below) := es.foldl step ([], 0, 0)
  let room : Int := 8 * labelLines + 14
  { nodes := placed, edges := routed,
    width := left ord.length - (if ord.isEmpty then 0 else gap (ord.length - 1)),
    top := if above = 0 then 0 else -24 - 26 * ((above : Int) - 1) - room,
    bottom := if below = 0 then height else height + 24 + 26 * ((below : Int) - 1) + room }

/-! ## SVG -/

/-- A text with the characters that XML does not permit replaced. -/
def escape (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

def nodeSvg (p : Placed) : List String :=
  let (x, y) := (p.cx - p.w / 2, p.cy - p.h / 2)
  let frame := "fill=\"var(--diagram-bg, #fff)\" stroke=\"currentColor\" stroke-width=\"1.3\""
  let text (cx : Int) :=
    s!"<text x=\"{cx}\" y=\"{p.cy + 4}\" text-anchor=\"middle\" font-size=\"12\" fill=\"currentColor\">{escape p.node.label}</text>"
  match p.node.shape with
  | .box =>
    [s!"<rect x=\"{x}\" y=\"{y}\" width=\"{p.w}\" height=\"{p.h}\" rx=\"2\" {frame}/>", text p.cx]
  | .striped =>
    [s!"<rect x=\"{x}\" y=\"{y}\" width=\"{p.w}\" height=\"{p.h}\" rx=\"2\" {frame}/>",
     s!"<path d=\"M {x + 6} {y} V {y + p.h} M {x + 12} {y} V {y + p.h}\" stroke=\"currentColor\" stroke-width=\"1.3\"/>",
     text (p.cx + 6)]
  | .oval =>
    [s!"<ellipse cx=\"{p.cx}\" cy=\"{p.cy}\" rx=\"{p.w / 2}\" ry=\"{p.h / 2}\" stroke-dasharray=\"5 4\" {frame}/>",
     text p.cx]
  | .point =>
    s!"<circle cx=\"{p.cx}\" cy=\"{p.cy}\" r=\"3\" fill=\"currentColor\"/>" ::
    -- the label of a point is on its left side, one line for each part
    (if p.node.label.isEmpty then [] else
      let parts := p.node.label.splitOn "\n"
      let first : Int := p.cy - 7 * ((parts.length : Int) - 1) + 4
      parts.zipIdx.map fun (l, i) =>
        s!"<text x=\"{p.cx - 9}\" y=\"{first + 14 * (i : Int)}\" text-anchor=\"end\" font-size=\"11\" fill=\"currentColor\" stroke=\"var(--diagram-bg, #fff)\" stroke-width=\"5\" stroke-linejoin=\"round\" paint-order=\"stroke\">{escape l}</text>")

/-- The point at the distance `r` from `a` in the direction of `b`, for two
points on one horizontal or vertical line. -/
def toward (a b : Int × Int) (r : Int) : Int × Int :=
  let move (x y : Int) : Int := if y > x then x + min r (y - x) else x - min r (x - y)
  (move a.1 b.1, move a.2 b.2)

/-- The path through the points, with round corners. -/
def stepsPath : List (Int × Int) → String
  | [] => ""
  | first :: rest =>
    let rec go (before : Int × Int) : List (Int × Int) → List String
      | [] => []
      | [last] => [s!"L {last.1} {last.2}"]
      | corner :: next :: more =>
        let (a, b) := (toward corner before 7, toward corner next 7)
        s!"L {a.1} {a.2} Q {corner.1} {corner.2}, {b.1} {b.2}" :: go corner (next :: more)
    " ".intercalate (s!"M {first.1} {first.2}" :: go first rest)

def edgeSvg (r : Routed) : String :=
  let style := "fill=\"none\" stroke=\"currentColor\" stroke-width=\"1.2\"" ++
    (if r.edge.dashed then " stroke-dasharray=\"5 4\"" else "")
  match r.route with
  | .line x₁ y₁ x₂ y₂ => s!"<path d=\"M {x₁} {y₁} L {x₂} {y₂}\" {style}/>"
  | .curve x₁ y₁ ax ay bx «by» x₂ y₂ =>
    s!"<path d=\"M {x₁} {y₁} C {ax} {ay}, {bx} {«by»}, {x₂} {y₂}\" {style}/>"
  | .steps points => s!"<path d=\"{stepsPath points}\" {style}/>"

def labelSvg (r : Routed) : List String :=
  let first : Int := r.ly - 7 * ((r.edge.labels.length : Int) - 1) + 4
  r.edge.labels.zipIdx.map fun (l, i) =>
    s!"<text x=\"{r.lx}\" y=\"{first + 14 * (i : Int)}\" text-anchor=\"middle\" font-size=\"11\" fill=\"currentColor\" stroke=\"var(--diagram-bg, #fff)\" stroke-width=\"5\" stroke-linejoin=\"round\" paint-order=\"stroke\">{escape l}</text>"

/-- A diagram as a picture in SVG. -/
def svg (d : Diagram) : String :=
  let l := d.layout
  let pad : Int := 14
  let (w, h) := (l.width + 2 * pad, l.bottom - l.top + 2 * pad)
  "\n".intercalate (
    [s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"{-pad} {l.top - pad} {w} {h}\" width=\"{w}\" height=\"{h}\" font-family=\"system-ui, sans-serif\">"] ++
    l.edges.map edgeSvg ++ l.nodes.flatMap nodeSvg ++ l.edges.flatMap labelSvg ++ ["</svg>"])

/-- A diagram as JSON: the nodes, the edges, and the picture in `svg`. -/
def json (d : Diagram) : Json :=
  Json.mkObj [
    ("nodes", Json.arr (d.nodes.map fun n => Json.mkObj [
      ("id", n.id), ("label", n.label), ("shape", n.shape.name)]).toArray),
    ("edges", Json.arr (d.edges.map fun e => Json.mkObj [
      ("source", e.source), ("target", e.target),
      ("labels", Json.arr (e.labels.map fun (l : String) => (l : Json)).toArray),
      ("dashed", e.dashed)]).toArray),
    ("svg", d.svg)]

end Diagram

end Report
