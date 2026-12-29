import Examples.LanderSteps.Gen

/-!
# The header files are the printed headers

VeriFast reads the files `vf/gen_latch.h` and `vf/gen_filter.h`. Each theorem
here says that the file, as it was when Lean compiled this module, is the
text of `Header.latch` or `Header.filter`: what `Presentation.traceHeader`
prints for the presentation of the design, and what a report shows. The
kernel of Lean calculates the text (`decide +kernel`): the proof has no
axiom for a compiled program.

Limit: the build tool does not see a change of a header file. So
`vf/verify.sh` runs Lean on this module after it writes the headers.
-/

namespace LanderSteps.Gen

set_option maxRecDepth 10000000 in
/-- `vf/gen_latch.h` is the header of the latching design: the text of the
reading that a report shows. -/
theorem latch_header_file : Header.latch.text = include_str "vf/gen_latch.h" := by
  decide +kernel

set_option maxRecDepth 10000000 in
/-- `vf/gen_filter.h` is the header of the filtering design: the text of the
reading that a report shows. -/
theorem filter_header_file : Header.filter.text = include_str "vf/gen_filter.h" := by
  decide +kernel

/-- info: 'LanderSteps.Gen.latch_header_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms latch_header_file

end LanderSteps.Gen
