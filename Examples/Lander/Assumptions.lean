import DarkCorners.Report
import Examples.Lander

/-!
# lander: the report with the proved list of the assumptions

The source files of this example do not change. This file adds what the
proved list needs: a list of all keys of each type of keys (`FinEnum`), and
from these the list of all keys of each context of each completed
development (`key_lists`).

`Lander/Report.lean` writes the report with no list of the keys: its part
`Assumptions` says `NOT PROVED`. This program writes the same report with the
list `CompletedDevelopment.assumptionItems`, which Lean proves complete
(`CompletedDevelopment.mem_assumptionItems`).

Run it in the root directory of the project:

    lake env lean --run Examples/Lander/Assumptions.lean naive
    lake env lean --run Examples/Lander/Assumptions.lean reviewed
    lake env lean --run Examples/Lander/Assumptions.lean naive reports/x.html
-/

enumerate_keys Lander.Landing
enumerate_keys Lander.Mission
enumerate_keys Lander.Latch
enumerate_keys Lander.Filter
enumerate_keys Lander.Observation
enumerate_keys Lander.Informal
enumerate_keys Lander.Architecture.Engine
enumerate_keys Lander.Architecture.Tool
enumerate_keys Lander.Architecture.Contract

/-- A list of all keys of each context of `Lander.Naive.completed`. -/
def Lander_Naive_completed_keys : Lander.Naive.completed.KeyLists := by key_lists

/-- A list of all keys of each context of `Lander.Reviewed.completed`. -/
def Lander_Reviewed_completed_keys : Lander.Reviewed.completed.KeyLists := by key_lists

/-- A list of all keys of each context of `Lander.Naive.informalCompleted`. -/
def Lander_Naive_informalCompleted_keys : Lander.Naive.informalCompleted.KeyLists := by key_lists

/-- A list of all keys of each context of `Lander.Reviewed.informalCompleted`. -/
def Lander_Reviewed_informalCompleted_keys : Lander.Reviewed.informalCompleted.KeyLists := by key_lists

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
    let title := "lander (naive)"
    show_ title (Lander.Naive.completed.report title (some Lander_Naive_completed_keys))
      (Lander.Naive.completed.reportJson title (some Lander_Naive_completed_keys)) (Lander.Naive.completed.reportComplete (some Lander_Naive_completed_keys)) rest
  | "reviewed" :: rest =>
    let title := "lander (reviewed)"
    show_ title (Lander.Reviewed.completed.report title (some Lander_Reviewed_completed_keys))
      (Lander.Reviewed.completed.reportJson title (some Lander_Reviewed_completed_keys)) (Lander.Reviewed.completed.reportComplete (some Lander_Reviewed_completed_keys)) rest
  | "naive_informal" :: rest =>
    let title := "lander (naive, from the informal statements)"
    show_ title (Lander.Naive.informalCompleted.report title (some Lander_Naive_informalCompleted_keys))
      (Lander.Naive.informalCompleted.reportJson title (some Lander_Naive_informalCompleted_keys)) (Lander.Naive.informalCompleted.reportComplete (some Lander_Naive_informalCompleted_keys)) rest
  | "reviewed_informal" :: rest =>
    let title := "lander (reviewed, from the informal statements)"
    show_ title (Lander.Reviewed.informalCompleted.report title (some Lander_Reviewed_informalCompleted_keys))
      (Lander.Reviewed.informalCompleted.reportJson title (some Lander_Reviewed_informalCompleted_keys)) (Lander.Reviewed.informalCompleted.reportComplete (some Lander_Reviewed_informalCompleted_keys)) rest
  | _ =>
    IO.eprintln "usage: Assumptions.lean (naive | reviewed | naive_informal | reviewed_informal) [file]"
    return 1
