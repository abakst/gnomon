/-!
# Terms as data

`IR` is a formula or a term as data: a tree of operators with names. A
program can print it. It has two printed forms:

- `IR.render`: with parentheses and the operator first, for tools;
- `IR.pretty`: with the usual symbols and line breaks, for a reviewer.

Nothing proves that an `IR` and the Lean term that it is made from have the
same meaning.
-/

namespace DarkCorners

/-- A term as data. -/
inductive IR where
  | var (name : String)
  /-- The value of `name` in the next state. It is printed `name'`. A check
  can find it with no calculation on the name. -/
  | primed (name : String)
  | lit (text : String)
  | app (op : String) (args : List IR)

/-- The form for tools: `(op arg₁ … argₙ)`. -/
partial def IR.render : IR → String
  | .var n => n
  | .primed n => n ++ "'"
  | .lit t => t
  | .app op [] => op
  | .app op args => "(" ++ " ".intercalate (op :: args.map IR.render) ++ ")"

open Std (Format)

/-- The elements of a list that is written with `cons` and `nil`. -/
partial def IR.listElems? : IR → Option (List IR)
  | .app "nil" [] => some []
  | .app "cons" [x, xs] => xs.listElems?.map (x :: ·)
  | _ => none

/-- The operands of a chain of one operator: `a ∧ (b ∧ c)` and `(a ∧ b) ∧ c`
give `[a, b, c]`. -/
partial def IR.operands (op : String) : IR → List IR
  | .app op' [a, b] =>
    if op' == op then a.operands op ++ b.operands op else [.app op' [a, b]]
  | e => [e]

/-- The form for a reviewer. `prec` is the precedence of the position: a term
of lower precedence gets parentheses.

The operators that it knows, from low to high precedence:

- `∀ x : T, φ`
- `φ ↔ ψ`, `φ → ψ`, `φ W ψ` (unless), `φ ∨ ψ`, `φ ∧ ψ`
- `a = b`, `a ≠ b`, `a ≤ b`, `a < b`
- `a || b`, `a && b`, `!a`, for values of `Bool`
- `a ++ b`, `a + b`, `a - b`
- `¬φ`, `□ φ` (always), `◇ φ` (eventually), `○ φ` (next)
- the application of a name to arguments, lists `[a, b]`, and structures
  `⟨a, b⟩` (the constructor `mk`)
- `if c then a else b`, and a statement with a ghost, `where $ghosts starts a,
  then b` above its body

`(as short full)` is one term in two forms: `IR.pretty` prints `short`, and a tool
reads `full`.

`b = true` is printed `b`, and `b = false` is printed `¬b`: a phenomenon
with Boolean values reads as a proposition.

It prints each other operator as an application.

A prefix operator binds more than each infix operator, as is usual for
temporal logic: `□ (a = b)` has parentheses, and `□ p ∧ □ q` has none. This
is different from Lean, where `¬a = b` is `¬(a = b)`.

A chain of `∧` or of `∨` has no inner parentheses, because the operator is
associative. It is on one line, or it has one operand on each line. -/
partial def IR.fmt (prec : Nat) (e : IR) : Format :=
  let paren (b : Bool) (f : Format) : Format := if b then Format.paren f else f
  -- `a sym b`; the line can break after the symbol
  let infixOp (p lp rp : Nat) (sym : String) (a b : IR) : Format :=
    paren (prec > p) <|
      Format.group (a.fmt lp ++ " " ++ sym ++ Format.nest 2 (Format.line ++ b.fmt rp))
  let prefixOp (sym : String) (a : IR) : Format :=
    paren (prec > 75) (sym ++ Format.nest sym.length (a.fmt 75))
  let chain (p : Nat) (sym : String) (op : String) : Format :=
    paren (prec > p) <| Format.group <|
      Format.joinSep ((e.operands op).map (IR.fmt (p + 1))) (" " ++ sym ++ Format.line)
  match e with
  | .var n => n
  | .primed n => n ++ "'"
  | .lit t => t
  | .app "forall" [.var x, body] =>
    paren (prec > 0) <|
      Format.group ("∀ " ++ x ++ "," ++ Format.nest 2 (Format.line ++ body.fmt 0))
  | .app "forall" [.var x, ty, body] =>
    paren (prec > 0) <|
      Format.group ("∀ " ++ x ++ " : " ++ ty.fmt 0 ++ "," ++
        Format.nest 2 (Format.line ++ body.fmt 0))
  | .app "iff" [a, b] => infixOp 20 21 21 "↔" a b
  | .app "=>" [a, b] => infixOp 25 26 25 "→" a b
  | .app "unless" [a, b] => infixOp 27 28 28 "W" a b
  | .app "or" [_, _] => chain 30 "∨" "or"
  | .app "and" [_, _] => chain 35 "∧" "and"
  -- a Boolean phenomenon as a proposition: `b = true` is `b`, `b = false` is `¬b`
  | .app "=" [a, .app "true" []] => a.fmt prec
  | .app "=" [a, .app "false" []] => prefixOp "¬" a
  | .app "not" [.app "=" [a, .app "true" []]] => prefixOp "¬" a
  | .app "not" [.app "=" [a, b]] => infixOp 50 51 51 "≠" a b
  | .app "not" [a] => prefixOp "¬" a
  | .app "always" [a] => prefixOp "□ " a
  | .app "eventually" [a] => prefixOp "◇ " a
  | .app "next" [a] => prefixOp "○ " a
  | .app "=" [a, b] => infixOp 50 51 51 "=" a b
  | .app "<=" [a, b] => infixOp 50 51 51 "≤" a b
  | .app "<" [a, b] => infixOp 50 51 51 "<" a b
  | .app "++" [a, b] => infixOp 65 65 66 "++" a b
  | .app "+" [a, b] => infixOp 65 65 66 "+" a b
  | .app "ite" [c, a, b] =>
    paren (prec > 0) <| Format.group <| Format.nest 2 <|
      "if " ++ c.fmt 0 ++ " then" ++ Format.line ++ a.fmt 0 ++ Format.line ++ "else " ++ b.fmt 0
  | .app "mk" args@(_ :: _) =>
    Format.group ("⟨" ++ Format.nest 1 (Format.joinSep (args.map (IR.fmt 0)) ("," ++ Format.line)) ++ "⟩")
  | .app "Bool.or" [a, b] => infixOp 30 30 31 "||" a b
  | .app "Bool.and" [a, b] => infixOp 35 35 36 "&&" a b
  | .app "Bool.not" [a] => prefixOp "!" a
  | .app "as" [short, _] => short.fmt prec
  | .app "-" [a, b] => infixOp 65 65 66 "-" a b
  | .app "ghosted" [.app "ghost" (init :: next :: _), body] =>
    paren (prec > 0) <|
      Format.group ("where $ghosts starts " ++ init.fmt 0 ++ "," ++
        Format.nest 2 (Format.line ++ "then " ++ next.fmt 0)) ++ "\n" ++ body.fmt 0
  | .app op args =>
    match e.listElems? with
    | some xs => "[" ++ Format.joinSep (xs.map (IR.fmt 0)) ", " ++ "]"
    | none =>
      if args.isEmpty then op
      else
        paren (prec > 1023) <| Format.group <| Format.nest 2 <|
          Format.joinSep ((op : Format) :: args.map (IR.fmt 1024)) Format.line

/-- The form for a reviewer, as text. A line has at most `width` characters,
if the term permits it. -/
def IR.pretty (e : IR) (width : Nat := 100) : String :=
  (e.fmt 0).pretty width

end DarkCorners
