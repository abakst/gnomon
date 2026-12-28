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
  unless Reviewed.completed.reportComplete &&
      Reviewed.informalCompleted.reportComplete &&
      Naive.completed.reportComplete &&
      Naive.informalCompleted.reportComplete do
    IO.eprintln "a report does not show each assumption of its development"
    return 1
  -- Each header file must have the text that the report shows for it.
  for r in [Header.latch, Header.filter] do
    let file ← IO.FS.readFile r.file
    unless file == r.text do
      IO.eprintln s!"{r.file} is not the text that the printer gives: run Examples/LanderSteps/vf/verify.sh"
      return 1
  match args with
  | "informal" :: rest =>
    let title := "lander with steps (from the informal statements)"
    Report.output title (Reviewed.informalCompleted.report title)
      (Reviewed.informalCompleted.reportJson title) rest
    return 0
  | "naive" :: rest =>
    let title := "lander with steps (naive)"
    Report.output title (Naive.completed.report title)
      (Naive.completed.reportJson title) rest
    return 0
  | "naive_informal" :: rest =>
    let title := "lander with steps (naive, from the informal statements)"
    Report.output title (Naive.informalCompleted.report title)
      (Naive.informalCompleted.reportJson title) rest
    return 0
  | _ =>
    let title := "lander with steps"
    Report.output title (Reviewed.completed.report title)
      (Reviewed.completed.reportJson title) args
    return 0
