import DarkCorners.Evidence
import Examples.HelloWorld

/-!
# hello_world: the lists of the keys

A list of all keys of each type of keys (`FinEnum`), and from these the list
of all keys of each context of each completed development (`key_lists`).
With these lists, `CompletedDevelopment.assumptionItems` is the list of the
assumptions of the end-to-end claim, and Lean proves that it has each
assumption (`CompletedDevelopment.mem_assumptionItems`). The report shows
this list.
-/

enumerate_keys HelloWorld.Terminal
enumerate_keys HelloWorld.Calls
enumerate_keys HelloWorld.Shown
enumerate_keys HelloWorld.Architecture.Platform
enumerate_keys HelloWorld.Architecture.Steps
enumerate_keys HelloWorld.Architecture.Tool

/-- A list of all keys of each context of `HelloWorld.completed`. -/
def HelloWorld_completed_keys : HelloWorld.completed.KeyLists := by key_lists
