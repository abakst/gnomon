import DarkCorners.Report
import Examples.HelloWorld

/-!
# hello_world: the report

Run these commands in the root directory of the project.

Print the report as text:

    lake env lean --run Examples/HelloWorld/Report.lean

Write it to a file. The extension of the file name selects the form:

    lake env lean --run Examples/HelloWorld/Report.lean reports/hello_world.txt
    lake env lean --run Examples/HelloWorld/Report.lean reports/hello_world.json
    lake env lean --run Examples/HelloWorld/Report.lean reports/hello_world.html

- `.json` is the data for `viewer/index.html`. Open the viewer and select the
  file, or serve the directory and add `?report=…` to the address.
- `.html` is the viewer with the data inside it. It is one file that a
  browser opens directly.
-/

open HelloWorld

/-- The viewer with a report inside it. -/
def standalone (json : Lean.Json) : IO String := do
  let template ← IO.FS.readFile "viewer/index.html"
  let slot := "<script id=\"report-data\" type=\"application/json\">null</script>"
  unless (template.splitOn slot).length == 2 do
    throw <| IO.userError "viewer/index.html does not have the place for the report data"
  -- `</` must not occur in the text of a script element.
  let data := json.compress.replace "</" "<\\/"
  return template.replace slot
    s!"<script id=\"report-data\" type=\"application/json\">{data}</script>"

def main (args : List String) : IO Unit := do
  let title := "hello_world"
  match args with
  | [] => IO.print (development.report Trust title)
  | file :: _ =>
    let path := System.FilePath.mk file
    let text ← match path.extension with
      | some "json" => pure ((development.reportJson Trust title).pretty ++ "\n")
      | some "html" => standalone (development.reportJson Trust title)
      | _ => pure (development.report Trust title)
    if let some dir := path.parent then
      IO.FS.createDirAll dir
    IO.FS.writeFile path text
    IO.println s!"wrote {file}"
