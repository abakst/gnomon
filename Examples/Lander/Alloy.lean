import Examples.Lander.Alloy.Modules

/-!
# lander: export to Alloy

Run this command in the root directory of the project. It writes one Alloy 6
module for each problem, and two modules for the test of the legs, to the
directory `alloy/lander`, or to the directory that you give:

    lake env lean --run Examples/Lander/Alloy.lean
    java -jar alloy.jar exec -f -o alloy/lander/out alloy/lander/latch_reviewed.als

What to look for:

- `latch_reviewed.als`: `check adequate` has a counterexample. It is the
  loss: a false report at leg deployment is kept, and the engines stop at
  40 m above the surface.
- `naive.als`, `reviewed.als`, `filter_naive.als`: `check
  adequate` has no counterexample within the bounds.
- `test_naive.als`: no behavior satisfies the naive `W` and the test of the
  legs. `test_reviewed.als`: a behavior satisfies the reviewed `W` and the
  test.

- `naive_vs_reviewed.als`: `only_reviewed` gives a behavior that the reviewed
  `W` permits and the naive `W` does not: a report of the sensor while the
  legs deploy, without contact. `only_naive` gives the reverse.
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
results with `Examples/alloy-results.txt`.

This command runs Alloy on each module and writes
`Examples/Lander/Findings/AlloyWitnesses.lean` and
`AlloyWitnessesSoftware.lean`: each behavior that Alloy found, as a lasso,
with a theorem that Lean checks:

    lake env lean --run Examples/Lander/Alloy.lean witnesses alloy.jar

The modules are a tool to look at behaviors. A result "no behavior" is not
evidence.
-/

open Lander Lander.AlloyModules

/-- With no argument, or with a directory: write the Alloy modules. With
`witnesses`, the jar of Alloy, and a directory or none: run Alloy and write
the two files of the instances to `Examples/Lander/Findings` or to the
directory. -/
def main (args : List String) : IO UInt32 := do
  if let "witnesses" :: jar :: rest := args then
    let dir := System.FilePath.mk (rest.headD "Examples/Lander/Findings")
    let a ← «example».main ctx.stmts "alloy/lander" "" ["witnesses", jar, (dir / "AlloyWitnesses.lean").toString]
    let b ← softwareExample.main Architecture.ctx.stmts "alloy/lander" ""
      ["witnesses", jar, (dir / "AlloyWitnessesSoftware.lean").toString]
    return max a b
  let a ← «example».main ctx.stmts "alloy/lander" "" args
  let b ← softwareExample.main Architecture.ctx.stmts "alloy/lander" "" args
  return max a b
