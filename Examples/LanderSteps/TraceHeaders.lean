import Examples.LanderSteps.Gen

/-!
# The header files in the trace style are the printed headers (prototype)

VeriFast reads the files `vf/trace/gen_latch.h` and `vf/trace/gen_filter.h`.
Each theorem here says that the file, as it was when Lean compiled this
module, is the text that `Presentation.traceHeader` prints for
`Architecture.presentation`. The kernel of Lean calculates the text
(`decide +kernel`).

The last theorem says what the postcondition of an entry function in these
headers is, for the machine: `Presentation.listPassOk_eq`, for the two
designs.

Limit: the build tool does not see a change of a header file. So
`vf/trace/verify.sh` runs Lean on this module after it writes the headers.
-/

namespace LanderSteps.Gen

open LanderSteps.Architecture DarkCorners.ContractVerifier

set_option maxRecDepth 10000000 in
/-- `vf/trace/gen_latch.h` is the header of the latching design. -/
theorem latch_trace_header_file :
    (traceHeader latch).toOption = some (include_str "vf/trace/gen_latch.h") := by
  decide +kernel

set_option maxRecDepth 10000000 in
/-- `vf/trace/gen_filter.h` is the header of the filtering design. -/
theorem filter_trace_header_file :
    (traceHeader filter).toOption = some (include_str "vf/trace/gen_filter.h") := by
  decide +kernel

/-- The postcondition of an entry function, calculated with the printed
expressions on the calls of a pass, is true exactly when the machine of the
design accepts these calls and then the return of the entry function. -/
theorem trace_postcondition (kind : DesignKind) (e : Option Unit) (g : SoftwareMemory)
    (calls : List (Driver × Bool)) :
    (presentation kind).listPassOk e ((presentation kind).values g) calls =
      (machine kind).accepts g (Presentation.passEvents calls ++ [.leave e]) :=
  (presentation kind).listPassOk_eq e g calls

end LanderSteps.Gen
