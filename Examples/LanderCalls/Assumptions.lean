import DarkCorners.Report
import Examples.LanderCalls

/-!
# lander with calls: the report with the proved list of the assumptions

The source files of this example do not change. This file adds what the
proved list needs: a list of all keys of each type of keys (`FinEnum`), and
from these the list of all keys of each context of each completed
development (`key_lists`).

`LanderCalls/Report.lean` writes the report with no list of the keys: its part
`Assumptions` says `NOT PROVED`. This program writes the same report with the
list `CompletedDevelopment.assumptionItems`, which Lean proves complete
(`CompletedDevelopment.mem_assumptionItems`).

Run it in the root directory of the project:

    lake env lean --run Examples/LanderCalls/Assumptions.lean naive
    lake env lean --run Examples/LanderCalls/Assumptions.lean reviewed
    lake env lean --run Examples/LanderCalls/Assumptions.lean naive reports/x.html
-/

enumerate_keys LanderCalls.Landing
enumerate_keys LanderCalls.Mission
enumerate_keys LanderCalls.Design
enumerate_keys LanderCalls.Architecture.Engine
enumerate_keys LanderCalls.Architecture.Clock
enumerate_keys LanderCalls.Architecture.World
enumerate_keys LanderCalls.Architecture.Function
enumerate_keys LanderCalls.Architecture.Timing
enumerate_keys LanderCalls.Architecture.Wrong
enumerate_keys LanderCalls.Architecture.Tool

/-- A list of all keys of each context of `LanderCalls.Naive.completed`. -/
def LanderCalls_Naive_completed_keys : LanderCalls.Naive.completed.KeyLists := by key_lists

/-- A list of all keys of each context of `LanderCalls.Reviewed.completed`. -/
def LanderCalls_Reviewed_completed_keys : LanderCalls.Reviewed.completed.KeyLists := by key_lists

def main (args : List String) : IO UInt32 := do
  let show_ (title text : String) (json : Lean.Json) (complete : Bool) (rest : List String) :
      IO UInt32 := do
    unless complete do
      IO.eprintln "the report does not show each assumption"
      return 1
    Report.output title text json rest
    return 0
  match args with
  | "naive" :: rest =>
    let title := "lander with calls (naive)"
    show_ title (LanderCalls.Naive.completed.report title (some LanderCalls_Naive_completed_keys))
      (LanderCalls.Naive.completed.reportJson title (some LanderCalls_Naive_completed_keys)) (LanderCalls.Naive.completed.reportComplete (some LanderCalls_Naive_completed_keys)) rest
  | "reviewed" :: rest =>
    let title := "lander with calls (reviewed)"
    show_ title (LanderCalls.Reviewed.completed.report title (some LanderCalls_Reviewed_completed_keys))
      (LanderCalls.Reviewed.completed.reportJson title (some LanderCalls_Reviewed_completed_keys)) (LanderCalls.Reviewed.completed.reportComplete (some LanderCalls_Reviewed_completed_keys)) rest
  | _ =>
    IO.eprintln "usage: Assumptions.lean (naive | reviewed) [file]"
    return 1
