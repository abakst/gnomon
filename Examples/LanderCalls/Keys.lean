import DarkCorners.Evidence
import Examples.LanderCalls

/-!
# lander with calls: the lists of the keys

A list of all keys of each type of keys (`FinEnum`), and from these the list
of all keys of each context of each completed development (`key_lists`).
With these lists, `CompletedDevelopment.assumptionItems` is the list of the
assumptions of the end-to-end claim, and Lean proves that it has each
assumption (`CompletedDevelopment.mem_assumptionItems`). The report shows
this list.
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
