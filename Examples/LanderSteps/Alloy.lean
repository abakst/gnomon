import Examples.LanderSteps.Alloy.Modules

/-!
# lander with steps: export to Alloy

Run this command in the root directory of the project. It writes Alloy 6
modules for the system level and for two parts of the architecture level to
the directory `alloy/lander_steps`, or to
the directory that you give:

    lake env lean --run Examples/LanderSteps/Alloy.lean
    java -jar alloy.jar exec -f -o alloy/lander_steps/out alloy/lander_steps/latch_reviewed.als

This command runs Alloy on each module and writes
`Examples/LanderSteps/Findings/AlloyWitnesses.lean` and
`AlloyWitnessesArchitecture.lean`: each behavior that Alloy found, as a lasso, with a theorem that Lean checks:

    lake env lean --run Examples/LanderSteps/Alloy.lean witnesses alloy.jar

What to look for:

- `latch_reviewed.als`: `check adequate` has a counterexample. It is the
  loss: a report of the sensor at leg deployment, and later a shutdown below
  40 m with the lander above the surface. The latching design permits it.
- `naive.als`, `reviewed.als`, `filter_naive.als`: `check adequate` has no
  counterexample within the bounds.
- `test_naive.als`: no behavior satisfies the naive `W` and the test of the
  legs. `test_reviewed.als`: a behavior satisfies the reviewed `W` and the
  test.
- `naive_vs_reviewed.als`: `only_reviewed` gives a behavior that the
  reviewed `W` permits and the naive `W` does not. `only_naive` gives the
  reverse.
- `blame_naive.als`: the test of the legs and the naive `W`. Only
  `without_reads_only_on_contact` gives a behavior: the test refutes that
  statement.
- `needs_….als`: for each statement `w` of `W`, the command `needs_w` checks
  adequacy without `w`. A counterexample shows that the design needs `w`.
- `spec_….als`: the same for each statement `s` of `S`. With the naive `W`,
  the requirements do not need `cuts_only_low`: the 40 m condition has a
  purpose only when the sensor can give a false report.
- `derived_reviewed.als`: for each statement of the reviewed `W`, the check
  that the other statements give it.

`scripts/alloy-check.sh` runs each command of each module and compares the
results with `Examples/alloy-results.txt`, which has the bounds of each
result. Each result is as this text says. `needs_reviewed.als` also shows that the adequacy of the system level does
not need `deploys_high`, `slow_descent`, `stays_landed`, `low_stays` and
`engines_run`. `deploys_high` follows from `slow_descent`
(`SlowDescent.high`). The architecture level needs the other four.

Limits ("Limits" in `DarkCorners.Alloy` has the full list):

- The modules are a tool to look at behaviors. They are not evidence.
- Alloy looks at behaviors. It can check "adequate". It cannot check the
  game form of "consistent": that claim is about strategies.
- The architecture level has two modules only: `function.als` and
  `timing.als`, the two parts of the software.
- The statements `latch_machine` and `filter_machine` of the architecture
  level are in no module. The update of their ghost runs a state machine on
  a list of events, and the export has no form for it (limit 11).
- The joined problem `software` of the architecture level is in no module.
  With the bound of 10 states, `run possible` finds nothing: the shortest
  behavior is longer. With 20 states, Alloy finds a behavior, and the three
  commands take 67 s. With 40 states, `check adequate` did not end in 15
  minutes (limit 8).
-/

open DarkCorners LanderSteps LanderSteps.AlloyModules

/-- With no argument, or with a directory: write the Alloy modules. With
`witnesses`, the jar of Alloy, and a directory or none: run Alloy and write
the two files of the instances to `Examples/LanderSteps/Findings` or to the
directory. -/
def main (args : List String) : IO UInt32 := do
  if let "witnesses" :: jar :: rest := args then
    let dir := System.FilePath.mk (rest.headD "Examples/LanderSteps/Findings")
    let a ← «example».main ctx.stmts "alloy/lander_steps" ""
      ["witnesses", jar, (dir / "AlloyWitnesses.lean").toString]
    let b ← architectureExample.main Architecture.ctx.stmts "alloy/lander_steps" ""
      ["witnesses", jar, (dir / "AlloyWitnessesArchitecture.lean").toString]
    return max a b
  let a ← «example».main ctx.stmts "alloy/lander_steps" "" args
  let b ← architectureExample.main Architecture.ctx.stmts "alloy/lander_steps" "" args
  return max a b
