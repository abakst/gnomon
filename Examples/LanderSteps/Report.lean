import DarkCorners.Report
import Examples.LanderSteps

/-!
# lander with steps: the report

Run these commands in the root directory of the project.

    lake env lean --run Examples/LanderSteps/Report.lean
    lake env lean --run Examples/LanderSteps/Report.lean reports/lander_steps.html
    lake env lean --run Examples/LanderSteps/Report.lean informal
    lake env lean --run Examples/LanderSteps/Report.lean naive

The first argument selects the development: none for the reviewed one,
`informal` for the reviewed one from the informal statements, `naive`, or
`naive_informal`.

The extension of the file name selects the form: `.txt`, `.json` (the data
for `viewer/index.html`), or `.html` (the viewer with the data inside it).
-/

open LanderSteps

def main (args : List String) : IO UInt32 := do
  -- Each report must show each assumption of its development.
  unless completed.reportComplete (some completedKeys) &&
      informalCompleted.reportComplete (some informalCompletedKeys) &&
      Naive.completed.reportComplete (some Naive.completedKeys) &&
      Naive.informalCompleted.reportComplete (some Naive.informalCompletedKeys) do
    IO.eprintln "a report does not show each assumption of its development"
    return 1
  match args with
  | "informal" :: rest =>
    let title := "lander with steps (from the informal statements)"
    Report.output title (informalCompleted.report title (some informalCompletedKeys))
      (informalCompleted.reportJson title (some informalCompletedKeys)) rest
    return 0
  | "naive" :: rest =>
    let title := "lander with steps (naive)"
    Report.output title (Naive.completed.report title (some Naive.completedKeys))
      (Naive.completed.reportJson title (some Naive.completedKeys)) rest
    return 0
  | "naive_informal" :: rest =>
    let title := "lander with steps (naive, from the informal statements)"
    Report.output title (Naive.informalCompleted.report title (some Naive.informalCompletedKeys))
      (Naive.informalCompleted.reportJson title (some Naive.informalCompletedKeys)) rest
    return 0
  | _ =>
    let title := "lander with steps"
    Report.output title (completed.report title (some completedKeys))
      (completed.reportJson title (some completedKeys)) args
    return 0
