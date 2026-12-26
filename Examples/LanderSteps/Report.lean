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

/-- The viewer with a report inside it. -/
def standalone (json : Lean.Json) : IO String := do
  let template ← IO.FS.readFile "viewer/index.html"
  let slot := "<script id=\"report-data\" type=\"application/json\">null</script>"
  unless (template.splitOn slot).length == 2 do
    throw <| IO.userError "viewer/index.html does not have the place for the report data"
  let data := json.compress.replace "</" "<\\/"
  return template.replace slot
    s!"<script id=\"report-data\" type=\"application/json\">{data}</script>"

def write (title : String) (text : String) (json : Lean.Json) : List String → IO Unit
  | [] => IO.print text
  | file :: _ => do
    let path := System.FilePath.mk file
    let out ← match path.extension with
      | some "json" => pure (json.pretty ++ "\n")
      | some "html" => standalone json
      | _ => pure text
    if let some dir := path.parent then
      IO.FS.createDirAll dir
    IO.FS.writeFile path out
    IO.println s!"wrote {file} ({title})"

def main (args : List String) : IO UInt32 := do
  -- Each report must show each assumption of its development.
  unless completed.reportComplete && informalCompleted.reportComplete &&
      Naive.completed.reportComplete && Naive.informalCompleted.reportComplete do
    IO.eprintln "a report does not show each assumption of its development"
    return 1
  match args with
  | "informal" :: rest =>
    let title := "lander with steps (from the informal statements)"
    write title (informalCompleted.report title) (informalCompleted.reportJson title) rest
    return 0
  | "naive" :: rest =>
    let title := "lander with steps (naive)"
    write title (Naive.completed.report title) (Naive.completed.reportJson title) rest
    return 0
  | "naive_informal" :: rest =>
    let title := "lander with steps (naive, from the informal statements)"
    write title (Naive.informalCompleted.report title)
      (Naive.informalCompleted.reportJson title) rest
    return 0
  | _ =>
    let title := "lander with steps"
    write title (completed.report title) (completed.reportJson title) args
    return 0
