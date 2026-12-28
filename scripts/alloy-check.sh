#!/usr/bin/env bash
# Export each example to Alloy, run each command, and compare the results
# with the recorded results in Examples/alloy-results.txt.
#
#     ALLOY_JAR=path/to/alloy.jar scripts/alloy-check.sh          # compare
#     ALLOY_JAR=path/to/alloy.jar scripts/alloy-check.sh --record # write the file
#
# A line of the results: the module, the command, the result, the bounds.
# "instance" is a behavior within the bounds. For a `check`, an instance is a
# counterexample. "none" shows nothing outside the bounds.
#
# The script also writes the Lean files of the instances
# (`AlloyWitnesses.lean` of each example) or compares them. `lake build`
# checks them.
#
# The script fails if a module has `run possible` with the result "none":
# each `check` of that module passes for an empty reason.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${ALLOY_JAR:?give the path of the Alloy 6 jar in ALLOY_JAR}"
results=Examples/alloy-results.txt
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

lake env lean --run Examples/HelloWorld/Alloy.lean "$tmp/als" > /dev/null
lake env lean --run Examples/Lander/Alloy.lean "$tmp/als/lander" > /dev/null
lake env lean --run Examples/LanderSteps/Alloy.lean "$tmp/als/lander_steps" > /dev/null

(cd "$tmp/als" && find . -name '*.als' | sed 's|^\./||' | sort) | while read -r f; do
  java -jar "$ALLOY_JAR" exec -f -o "$tmp/out" "$tmp/als/$f" > "$tmp/log" 2>&1 ||
    { echo "Alloy failed on $f" >&2; cat "$tmp/log" >&2; exit 1; }
  # a line of Alloy: "00. run   possible   0   1/1   SAT" or "... UNSAT"
  awk -v m="${f%.als}" '
    FNR == NR { if ($1 == "run" || $1 == "check") { b = $0; sub(/^.*} /, "", b); bound[$2] = b }; next }
    $2 == "run" || $2 == "check" {
      print m, $2, $3, ($NF == "SAT" ? "instance" : "none"), "(" bound[$3] ")" }' \
    "$tmp/als/$f" "$tmp/log"
done > "$tmp/results"

[ -s "$tmp/results" ] || { echo "Alloy gave no result" >&2; exit 1; }
empty=$(awk '$3 == "possible" && $4 == "none" { print $1 }' "$tmp/results")
if [ -n "$empty" ]; then
  echo "No behavior satisfies W and S within the bounds. The checks of these modules say nothing:" >&2
  echo "$empty" >&2
  exit 1
fi

# The files of the instances: the files in the repository are the files that
# the generators write now.
mkdir -p "$tmp/w/lander" "$tmp/w/steps"
lake env lean --run Examples/HelloWorld/Alloy.lean witnesses "$ALLOY_JAR" "$tmp/w/hello.lean" > /dev/null
lake env lean --run Examples/LanderSteps/Alloy.lean witnesses "$ALLOY_JAR" "$tmp/w/steps" > /dev/null
lake env lean --run Examples/Lander/Alloy.lean witnesses "$ALLOY_JAR" "$tmp/w/lander" > /dev/null
witnesses() {
  "$1" "$tmp/w/hello.lean" Examples/HelloWorld/AlloyWitnesses.lean &&
  "$1" "$tmp/w/steps/AlloyWitnesses.lean" Examples/LanderSteps/Findings/AlloyWitnesses.lean &&
  "$1" "$tmp/w/steps/AlloyWitnessesArchitecture.lean" Examples/LanderSteps/Findings/AlloyWitnessesArchitecture.lean &&
  "$1" "$tmp/w/lander/AlloyWitnesses.lean" Examples/Lander/Findings/AlloyWitnesses.lean &&
  "$1" "$tmp/w/lander/AlloyWitnessesSoftware.lean" Examples/Lander/Findings/AlloyWitnessesSoftware.lean
}

if [ "${1:-}" = "--record" ]; then
  witnesses cp
  echo "wrote the files of the instances: run lake build to check them"
  { echo "# Results of scripts/alloy-check.sh with $(basename "$ALLOY_JAR")."
    echo "# module, command, result, bounds. Do not edit: record again."
    cat "$tmp/results"; } > "$results"
  echo "wrote $results"
else
  diff <(grep -v '^#' "$results") "$tmp/results" && echo "The results are the recorded results."
  witnesses "diff" && echo "The files of the instances are the files that the generators write."
fi
