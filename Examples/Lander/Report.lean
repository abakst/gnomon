import DarkCorners.Report
import Examples.Lander
import Examples.Lander.Keys

/-!
# lander: the reports

Run these commands in the root directory of the project. The first argument
selects the development: `naive`, `reviewed`, `naive_informal` or `reviewed_informal`.
The last two start from the informal statements.

    lake env lean --run Examples/Lander/Report.lean naive
    lake env lean --run Examples/Lander/Report.lean reviewed reports/lander_reviewed.html

The extension of the file name selects the form: `.txt`, `.json` (the data
for `viewer/index.html`), or `.html` (the viewer with the data inside it).
-/

open Lander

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
  match args with
  | "naive" :: rest =>
    let title := "lander (naive)"
    write title (Naive.completed.report title Lander_Naive_completed_keys) (Naive.completed.reportJson title Lander_Naive_completed_keys) rest
    return 0
  | "reviewed" :: rest =>
    let title := "lander (reviewed)"
    write title (Reviewed.completed.report title Lander_Reviewed_completed_keys) (Reviewed.completed.reportJson title Lander_Reviewed_completed_keys) rest
    return 0
  | "naive_informal" :: rest =>
    let title := "lander (naive, from the informal statements)"
    write title (Naive.informalCompleted.report title Lander_Naive_informalCompleted_keys) (Naive.informalCompleted.reportJson title Lander_Naive_informalCompleted_keys) rest
    return 0
  | "reviewed_informal" :: rest =>
    let title := "lander (reviewed, from the informal statements)"
    write title (Reviewed.informalCompleted.report title Lander_Reviewed_informalCompleted_keys) (Reviewed.informalCompleted.reportJson title Lander_Reviewed_informalCompleted_keys) rest
    return 0
  | _ =>
    IO.eprintln "usage: Report.lean (naive | reviewed | naive_informal | reviewed_informal) [file]"
    return 1
