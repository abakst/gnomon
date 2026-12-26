import DarkCorners.Evidence
import Examples.Lander

/-!
# lander: the lists of the keys

A list of all keys of each type of keys (`FinEnum`), and from these the list
of all keys of each context of each completed development (`key_lists`).
With these lists, `CompletedDevelopment.assumptionItems` is the list of the
assumptions of the end-to-end claim, and Lean proves that it has each
assumption (`CompletedDevelopment.mem_assumptionItems`). The report shows
this list.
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
