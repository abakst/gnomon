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
- `naive_system.als`, `reviewed_system.als`, `filter_naive.als`: `check
  adequate` has no counterexample within the bounds.
- `test_naive.als`: no behavior satisfies the naive `W` and the test of the
  legs. `test_reviewed.als`: a behavior satisfies the reviewed `W` and the
  test.

- `naive_vs_reviewed.als`: `only_reviewed` gives a behavior that the reviewed
  `W` permits and the naive `W` does not: a report of the sensor while the
  legs deploy, without contact. `only_naive` gives the reverse.
- `needs_….als`: for each statement `w` of `W`, the command `needs_w` checks
  adequacy without `w`. A counterexample shows that the design needs `w`.

The modules are a tool to look at behaviors. They are not evidence.
-/

open Lander

instance : Alloy.Typed Sig := ⟨fun _ => inferInstanceAs (Alloy.HasTy Bool)⟩

def problems : List (AdequacyClaim stmts) :=
  [⟨Naive.system, Naive.system.solution⟩, ⟨Naive.software, Naive.software.solution⟩,
   ⟨Reviewed.system, Reviewed.system.solution⟩, ⟨Reviewed.software, Reviewed.software.solution⟩,
   ⟨Candidate.latchReviewed, Candidate.latchReviewed.solution⟩,
   ⟨Candidate.filterNaive, Candidate.filterNaive.solution⟩]

def main (args : List String) : IO UInt32 := do
  let dir := System.FilePath.mk (args.headD "alloy/lander")
  IO.FS.createDirAll dir
  let mut failed := false
  let modules : List (String × Except String String) :=
    problems.map (fun P => (P.problem.name, Alloy.problem (ctx := ctx) P.problem P.solution)) ++
    [("test_naive", Alloy.statements stmts "The naive W and the test of the legs"
        (Naive.W ∪ {↑Observation.deploy_test})),
     ("test_reviewed", Alloy.statements stmts "The reviewed W and the test of the legs"
        (Reviewed.W ∪ {↑Observation.deploy_test})),
     ("naive_vs_reviewed", Alloy.difference stmts "The naive W and the reviewed W"
        "naive" "reviewed" Naive.W Reviewed.W)] ++
    [(Naive.system, Naive.system.solution),
     (Candidate.filterNaive, Candidate.filterNaive.solution),
     (Reviewed.system, Reviewed.system.solution)].map (fun (P, S) =>
      (s!"needs_{P.name}", Alloy.dependence (ctx := ctx) P S))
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
