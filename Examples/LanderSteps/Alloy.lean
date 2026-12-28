import DarkCorners.Alloy
import Examples.LanderSteps.System.Model

/-!
# lander with steps: export to Alloy

Run this command in the root directory of the project. It writes Alloy 6
modules for the system level to the directory `alloy/lander_steps`, or to
the directory that you give:

    lake env lean --run Examples/LanderSteps/Alloy.lean
    java -jar alloy.jar exec -f -o alloy/lander_steps/out alloy/lander_steps/latch_reviewed.als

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
- `needs_….als`: for each statement `w` of `W`, the command `needs_w` checks
  adequacy without `w`. A counterexample shows that the design needs `w`.

`scripts/alloy-check.sh` runs each command of each module and compares the
results with `Examples/alloy-results.txt`, which has the bounds of each
result. Each result is as this text says. `needs_reviewed.als` also shows that the adequacy of the system level does
not need `deploys_high`, `slow_descent`, `stays_landed`, `low_stays` and
`engines_run`. `deploys_high` follows from `slow_descent`
(`SlowDescent.high`). The architecture level needs the other four.

Limits:

- The modules are a tool to look at behaviors. They are not evidence.
- Alloy looks at behaviors. It can check "adequate". It cannot check the
  game form of "consistent": that claim is about strategies.
- Only the system level is exported. The statements of the architecture
  level have ghosts that are records with a function name inside, and the
  export does not know them.
-/

open LanderSteps

instance : Alloy.Typed Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩

/-- The latching design with the reviewed domain knowledge: a candidate that
is not adequate. -/
def latchReviewed : Problem ctx := { endToEnd with name := "latch_reviewed" }

/-- The filtering design with the naive domain knowledge: a candidate that
is adequate. -/
def filterNaive : Problem ctx := { Naive.endToEnd with name := "filter_naive" }

/-- The problems to export, each with the name of its file. -/
def problems : List (String × Problem ctx × Solution ctx.K) :=
  [("naive", Naive.endToEnd, Naive.design),
   ("reviewed", endToEnd, design),
   ("latch_reviewed", latchReviewed, Naive.design),
   ("filter_naive", filterNaive, design)]

def main (args : List String) : IO UInt32 := do
  let dir := System.FilePath.mk (args.headD "alloy/lander_steps")
  IO.FS.createDirAll dir
  let mut failed := false
  let modules : List (String × Except String String) :=
    problems.map (fun (name, P, S) => (name, Alloy.problem P S)) ++
    [("test_naive", Alloy.statements ctx.stmts "The naive W and the test of the legs"
        (Naive.endToEnd.W ∪ {↑Observation.deploy_test})),
     ("test_reviewed", Alloy.statements ctx.stmts "The reviewed W and the test of the legs"
        (endToEnd.W ∪ {↑Observation.deploy_test})),
     ("naive_vs_reviewed", Alloy.difference ctx.stmts "The naive W and the reviewed W"
        "naive" "reviewed" Naive.endToEnd.W endToEnd.W)] ++
    [("naive", Naive.endToEnd, Naive.design),
     ("filter_naive", filterNaive, design),
     ("reviewed", endToEnd, design)].map (fun (name, P, S) =>
      (s!"needs_{name}", Alloy.dependence P S))
  for (name, m) in modules do
    match m with
    | .ok text =>
      let file := dir / s!"{name}.als"
      IO.FS.writeFile file text
      IO.println s!"wrote {file}"
    | .error e =>
      failed := true
      IO.eprintln s!"{name}: {e}"
  return if failed then 1 else 0
