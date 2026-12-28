import DarkCorners.Alloy
import Examples.Lander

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

The modules are a tool to look at behaviors. They are not evidence.
-/

open Lander

instance : Alloy.Typed Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩
instance : Alloy.Typed Architecture.Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩

/-- The problems of the system level to export, each with the name of its
file. -/
def problems : List (String × AdequacyClaim ctx) :=
  [("naive", ⟨Naive.endToEnd, Naive.design⟩),
   ("reviewed", ⟨Reviewed.endToEnd, Reviewed.design⟩),
   ("latch_reviewed", ⟨Candidate.latchReviewed, Candidate.latchReviewed.solution⟩),
   ("filter_naive", ⟨Candidate.filterNaive, Candidate.filterNaive.solution⟩)]

/-- The problems of the architecture level to export. -/
def softwareProblems : List (String × AdequacyClaim Architecture.ctx) :=
  [("naive_software", ⟨Naive.software, Naive.software.solution⟩),
   ("reviewed_software", ⟨Reviewed.software, Reviewed.software.solution⟩)]

def main (args : List String) : IO UInt32 := do
  let dir := System.FilePath.mk (args.headD "alloy/lander")
  IO.FS.createDirAll dir
  let mut failed := false
  let modules : List (String × Except String String) :=
    problems.map (fun (name, P) => (name, Alloy.problem P.problem P.solution)) ++
    softwareProblems.map (fun (name, P) => (name, Alloy.problem P.problem P.solution)) ++
    [("test_naive", Alloy.statements ctx.stmts "The naive W and the test of the legs"
        (Naive.endToEnd.W ∪ {↑Observation.deploy_test})),
     ("test_reviewed", Alloy.statements ctx.stmts "The reviewed W and the test of the legs"
        (Reviewed.endToEnd.W ∪ {↑Observation.deploy_test})),
     ("naive_vs_reviewed", Alloy.difference ctx.stmts "The naive W and the reviewed W"
        "naive" "reviewed" Naive.endToEnd.W Reviewed.endToEnd.W),
     ("blame_naive", Alloy.blame ctx.stmts "The statement of the naive W that the test refutes"
        {↑Observation.deploy_test} Naive.endToEnd.W),
     ("derived_reviewed", Alloy.derived ctx.stmts "The statements of the reviewed W that the others give"
        Reviewed.endToEnd.W),
     ("spec_naive", Alloy.specDependence Naive.endToEnd Naive.design),
     ("spec_reviewed", Alloy.specDependence Reviewed.endToEnd Reviewed.design)] ++
    [("naive", Naive.endToEnd, Naive.design),
     ("filter_naive", Candidate.filterNaive, Candidate.filterNaive.solution),
     ("reviewed", Reviewed.endToEnd, Reviewed.design)].map (fun (name, P, S) =>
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
