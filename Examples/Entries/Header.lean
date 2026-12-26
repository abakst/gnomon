import Examples.Entries

/-!
# The header file is the printed header

`vf/gen_requests.h`, as it was when Lean compiled this module, is the text
that `Presentation.header` prints for `Examples.Entries.presentation`. The
kernel of Lean calculates the text.
-/

namespace Examples.Entries

set_option maxRecDepth 10000000 in
theorem header_file :
    (presentation.header "for the example with two entry functions
// (Examples/Entries.lean)").toOption = some (include_str "vf/gen_requests.h") := by
  decide +kernel

end Examples.Entries
