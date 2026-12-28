module

public import Examples.LanderSteps.Architecture.Model
public import DarkCorners.ContractVerifier.TraceHeader

/-!
# lander with steps: the headers of VeriFast, as the reading of an implementation

VeriFast reads the files `vf/gen_latch.h` and `vf/gen_filter.h`. `latch` and
`filter` are these headers as a `ToolReading`: the specification as the tool
read it. The text of each one is what `Presentation.traceHeader` prints for
`Architecture.presentation`.

The implementations of the two developments have these values
(`Reviewed.implementation`, `Naive.implementation`), so a report shows the
header with the program.

That each file has this text: `Examples/LanderSteps/Headers.lean` proves it
with the kernel of Lean, and `Examples/LanderSteps/Report.lean` compares the
two before it writes a report.
-/

@[expose] public section

open DarkCorners DarkCorners.ContractVerifier

namespace LanderSteps.Header

open Architecture

/-- The name of a design in the names of the files. -/
def designName : DesignKind → String
  | .latching => "latch"
  | .filtering => "filter"

/-- The text for the first comment of a header. -/
def about (d : DesignKind) : String :=
  s!"for the {designName d} design, from Architecture.presentation
// (Examples/LanderSteps/Gen.lean)"

/-- What checks that a header file has the printed text. -/
def fileCheck : String :=
  "That the file has this text: Examples/LanderSteps/Headers.lean proves it with the kernel of Lean, vf/verify.sh runs that proof after it writes the file, and the program that makes this report compares the two."

/-- The header of a design. -/
def reading (d : DesignKind) : ToolReading :=
  (presentation d).reading (about d) s!"Examples/LanderSteps/vf/gen_{designName d}.h"
    s!"LanderSteps.Architecture.presentation {designName d}ing" fileCheck

/-- `vf/gen_latch.h`, the header of the latching design. -/
def latch : ToolReading := reading .latching

/-- `vf/gen_filter.h`, the header of the filtering design. -/
def filter : ToolReading := reading .filtering

/-- The postcondition of an entry function, calculated with the printed
expressions on the calls of a pass, is true exactly when the machine of the
design accepts these calls and then the return of the entry function. -/
theorem postcondition (kind : DesignKind) (e : Option Unit) (g : SoftwareMemory)
    (calls : List (Driver × Bool)) :
    (presentation kind).listPassOk e ((presentation kind).values g) calls =
      (machine kind).accepts g (Presentation.passEvents calls ++ [.leave e]) :=
  (presentation kind).listPassOk_eq e g calls

end LanderSteps.Header
