import DarkCorners.Evidence.Text
import DarkCorners.Evidence.Proof
import DarkCorners.Evidence.Certificate
import DarkCorners.Evidence.Implementation
import DarkCorners.Evidence.Completed
import DarkCorners.Evidence.Refinement

open DarkCorners in
/-- Evidence from a text or from a certificate. The two sources trust items of
two types: a text trusts the claim itself, and a certificate trusts the
result of the tool. The evidence trusts items of the sum of the two types. -/
example {ctx : ContextDiagram} {A B K : Type} {C : Type → Type} [DecidableEq K] [DecidableEq (C K)] [Scope ctx.signature A]
    [Behavior ctx.signature B] [Models B A] [Certificate C] (stmts : Table K (Stmt ctx.signature A)) :
    Justifies (B := Interpretation ctx.signature B)
      (Claim stmts ⊕ InEachBehavior (ToolResult stmts C))
      (fun c : Claim stmts => ByText c ⊕ ByCertificate C c) :=
  inferInstance
