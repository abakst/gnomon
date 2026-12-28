#!/bin/sh
# The prototype of the trace style. Print the headers in the trace style from
# Architecture.presentation, run VeriFast 26.10 on the nine programs, and
# check the header files. Set VERIFAST to the binary.
#
# Expected: latch.c, filter.c and filter_twice.c (two reads of the sensor in
# one pass) accepted. Rejected: latch_wrong.c and filter_wrong.c (no altitude
# check), latch_wrong_init.c (a wrong first value of the variable),
# filter_wrong_start.c (a call of engine_cutoff in init), filter_wrong_skip.c
# (a step that reads nothing) and filter_wrong_loop.c (a step that does not
# return).
#
# This script writes no certificate: no certificate uses these headers.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
VERIFAST=${VERIFAST:-$HOME/spec-extract/verifast/verifast-26.10/bin/verifast}
gen() { (cd "$root" && lake env lean --run Examples/LanderSteps/Gen.lean "$@"); }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

echo "== headers"
for d in latch filter; do
  gen trace-header $d > "$out/gen_$d.h"
  mv "$out/gen_$d.h" "$here/gen_$d.h"
  echo "wrote trace/gen_$d.h"
done

echo "== VeriFast"
accepted=0
rejected=0
cd "$here"
for f in latch filter filter_twice latch_wrong latch_wrong_init filter_wrong filter_wrong_start \
    filter_wrong_skip filter_wrong_loop; do
  # The header of a design names the module of its program, so VeriFast reads
  # each wrong program under the name of its design.
  d=${f%%_*}
  mkdir -p "$out/$f"
  cp $f.c "$out/$f/$d.c"
  cp gen_$d.h "$out/$f/"
  if (cd "$out/$f" && "$VERIFAST" -target Linux64 -prover z3v4.5 -c $d.c) > "$out/$f.txt" 2>&1; then
    verdict=accepted
  else
    verdict=rejected
  fi
  case $f in
    latch|filter|filter_twice) want=accepted ;;
    *) want=rejected ;;
  esac
  if [ $verdict = accepted ]; then
    note=$(grep -m1 'errors found' "$out/$f.txt")
    accepted=$((accepted + 1))
  else
    note=$(grep -m1 'error' "$out/$f.txt" | sed 's/.*error: //' | cut -c1-150)
    rejected=$((rejected + 1))
  fi
  if [ $verdict = $want ]; then
    echo "$f.c: $verdict: $note"
  else
    echo "$f.c: $verdict (EXPECTED: $want): $note"
    bad=1
  fi
done
echo "$accepted accepted, $rejected rejected"
# Stop here if a verdict is not the expected one.
if [ -n "$bad" ]; then exit 1; fi

echo "== the header files against the printed headers, in the kernel of Lean"
(cd "$root" && lake env lean Examples/LanderSteps/TraceHeaders.lean) && echo "ok: trace/gen_latch.h, trace/gen_filter.h"
