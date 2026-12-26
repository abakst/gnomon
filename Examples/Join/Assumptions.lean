import DarkCorners.Report
import Examples.Join

/-!
# join: the report with the proved list of the assumptions

The source files of this example do not change. This file adds what the
proved list needs: a list of all keys of each type of keys (`FinEnum`), and
from these the list of all keys of each context of each completed
development (`key_lists`).

`Join/Report.lean` writes the report with no list of the keys: its part
`Assumptions` says `NOT PROVED`. This program writes the same report with the
list `CompletedDevelopment.assumptionItems`, which Lean proves complete
(`CompletedDevelopment.mem_assumptionItems`).

Run it in the root directory of the project:

    lake env lean --run Examples/Join/Assumptions.lean
    lake env lean --run Examples/Join/Assumptions.lean reports/x.html
-/

enumerate_keys JoinExample.K

/-- A list of all keys of each context of `JoinExample.completed`. -/
def JoinExample_completed_keys : JoinExample.completed.KeyLists := by key_lists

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
    let title := "join"
    show_ title (JoinExample.completed.report title (some JoinExample_completed_keys))
      (JoinExample.completed.reportJson title (some JoinExample_completed_keys)) (JoinExample.completed.reportComplete (some JoinExample_completed_keys)) rest
