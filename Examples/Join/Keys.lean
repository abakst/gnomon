import DarkCorners.Evidence
import Examples.Join

/-!
# join: the lists of the keys

A list of all keys of each type of keys (`FinEnum`), and from these the list
of all keys of each context of each completed development (`key_lists`).
With these lists, `CompletedDevelopment.assumptionItems` is the list of the
assumptions of the end-to-end claim, and Lean proves that it has each
assumption (`CompletedDevelopment.mem_assumptionItems`). The report shows
this list.
-/

enumerate_keys JoinExample.K

/-- A list of all keys of each context of `JoinExample.completed`. -/
def JoinExample_completed_keys : JoinExample.completed.KeyLists := by key_lists
