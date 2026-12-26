import DarkCorners.Report
import Examples.HelloWorld

/-!
# hello world: the report with the proved list of the assumptions

The source files of this example do not change. This file adds what the
proved list needs: a list of all keys of each type of keys (`FinEnum`), and
from these the list of all keys of each context of each completed
development (`key_lists`).

`HelloWorld/Report.lean` writes the report with no list of the keys: its part
`Assumptions` says `NOT PROVED`. This program writes the same report with the
list `CompletedDevelopment.assumptionItems`, which Lean proves complete
(`CompletedDevelopment.mem_assumptionItems`).

Run it in the root directory of the project:

    lake env lean --run Examples/HelloWorld/Assumptions.lean
    lake env lean --run Examples/HelloWorld/Assumptions.lean reports/x.html
-/

enumerate_keys HelloWorld.Terminal
enumerate_keys HelloWorld.Calls
enumerate_keys HelloWorld.Shown
enumerate_keys HelloWorld.Architecture.Platform
enumerate_keys HelloWorld.Architecture.Steps
enumerate_keys HelloWorld.Architecture.Tool

/-- A list of all keys of each context of `HelloWorld.completed`. -/
def HelloWorld_completed_keys : HelloWorld.completed.KeyLists := by key_lists

def main (args : List String) : IO UInt32 := do
  let show_ (title text : String) (json : Lean.Json) (complete : Bool) (rest : List String) :
      IO UInt32 := do
    unless complete do
      IO.eprintln "the report does not show each assumption"
      return 1
    Report.output title text json rest
    return 0
  match args with
  | rest =>
    let title := "hello_world"
    show_ title (HelloWorld.completed.report title (some HelloWorld_completed_keys))
      (HelloWorld.completed.reportJson title (some HelloWorld_completed_keys)) (HelloWorld.completed.reportComplete (some HelloWorld_completed_keys)) rest
