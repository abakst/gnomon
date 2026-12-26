import DarkCorners.Report
import Examples.LanderCalls
import Examples.LanderCalls.Keys

/-!
# lander with calls: the reports

Run these commands in the root directory of the project. The first argument
selects the development: `naive` or `reviewed`.

    lake env lean --run Examples/LanderCalls/Report.lean naive
    lake env lean --run Examples/LanderCalls/Report.lean reviewed reports/lander_calls_reviewed.html

The extension of the file name selects the form: `.txt`, `.json` (the data
for `viewer/index.html`), or `.html` (the viewer with the data inside it).
-/

open LanderCalls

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
    let title := "lander with calls (naive)"
    write title (Naive.completed.report title LanderCalls_Naive_completed_keys) (Naive.completed.reportJson title LanderCalls_Naive_completed_keys) rest
    return 0
  | "reviewed" :: rest =>
    let title := "lander with calls (reviewed)"
    write title (Reviewed.completed.report title LanderCalls_Reviewed_completed_keys) (Reviewed.completed.reportJson title LanderCalls_Reviewed_completed_keys) rest
    return 0
  | _ =>
    IO.eprintln "usage: Report.lean (naive | reviewed) [file]"
    return 1
