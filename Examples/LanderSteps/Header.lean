module

public import Examples.LanderSteps.Architecture.Model
public import DarkCorners.ContractVerifier.TraceHeader

/-!
# lander with steps: the headers of VeriFast, as the reading of an implementation

VeriFast reads the files `vf/gen_latch.h` and `vf/gen_filter.h`. `latch` and
`filter` are these headers as a `ToolReading`: the specification as the tool
read it. The text of each one is what `Presentation.traceHeader` prints for
the presentation of the design (`Architecture.Latching.presentation`,
`Architecture.Filtering.presentation`).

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

/-- The text for the first comment of a header. `name` is the name of the
design in the names of the files (`latch`, `filter`), and `source` is the
name of its presentation. -/
def about (name source : String) : String :=
  s!"for the {name} design, from {source}
// (Examples/LanderSteps/Gen.lean)"

/-- What checks that a header file has the printed text. -/
def fileCheck : String :=
  "That the file has this text: Examples/LanderSteps/Headers.lean proves it with the kernel of Lean, vf/verify.sh runs that proof after it writes the file, and the program that makes this report compares the two."

/-- The header of a design, from its presentation. -/
def reading {m : Machine Driver Unit Bool SoftwareMemory} (p : Presentation m)
    (name source : String) : ToolReading :=
  p.reading (about name source) s!"Examples/LanderSteps/vf/gen_{name}.h"
    s!"LanderSteps.{source}" fileCheck

/-- The name of the presentation of the latching design. -/
def latchSource : String := "Architecture.Latching.presentation"

/-- The name of the presentation of the filtering design. -/
def filterSource : String := "Architecture.Filtering.presentation"

/-- `vf/gen_latch.h`, the header of the latching design. -/
def latch : ToolReading := reading Latching.presentation "latch" latchSource

/-- `vf/gen_filter.h`, the header of the filtering design. -/
def filter : ToolReading := reading Filtering.presentation "filter" filterSource

/-- The postcondition of an entry function, calculated with the printed
expressions on the calls of a pass, is true exactly when the machine of the
latching design accepts these calls and then the return of the entry
function. -/
theorem latch_postcondition (e : Option Unit) (g : SoftwareMemory) (calls : List (Driver × Bool)) :
    Latching.presentation.listPassOk e (Latching.presentation.values g) calls =
      Latching.machine.accepts g (Presentation.passEvents calls ++ [.leave e]) :=
  Latching.presentation.listPassOk_eq e g calls

/-- The same, for the filtering design. -/
theorem filter_postcondition (e : Option Unit) (g : SoftwareMemory) (calls : List (Driver × Bool)) :
    Filtering.presentation.listPassOk e (Filtering.presentation.values g) calls =
      Filtering.machine.accepts g (Presentation.passEvents calls ++ [.leave e]) :=
  Filtering.presentation.listPassOk_eq e g calls

end LanderSteps.Header
