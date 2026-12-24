#!/bin/sh
# Generate the headers, run VeriFast 26.10 on the six programs, generate the
# certificates, and test the printed ghost. Set VERIFAST to the binary.
#
# Expected: latch.c and filter.c accepted. latch_wrong.c, filter_wrong.c,
# filter_wrong_start.c (a wrong first ghost) and filter_wrong_twice.c (two
# reads in one pass) rejected.
#
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
VERIFAST=${VERIFAST:-$HOME/spec-extract/verifast/verifast-26.10/bin/verifast}
gen() { (cd "$root" && lake env lean --run Examples/LanderSteps/Gen.lean "$@"); }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

echo "== the generator refuses a statement of the timing part"
gen refuse

echo "== headers"
for d in latch filter; do
  gen header $d > "$out/gen_$d.h"
  mv "$out/gen_$d.h" "$here/gen_$d.h"
  echo "wrote gen_$d.h"
done

echo "== VeriFast"
accepted=0
rejected=0
cd "$here"
for f in latch filter; do
  if "$VERIFAST" -target Linux64 -prover z3v4.5 -c -emit_vfmanifest -json $f.c > "$out/$f.json"; then
    echo "$f.c: accepted"
    accepted=$((accepted + 1))
  else
    echo "$f.c: REJECTED (expected: accepted)"
  fi
  mv -f $f.vfmanifest "$out/" 2>/dev/null || true
done
for f in latch_wrong filter_wrong filter_wrong_start filter_wrong_twice; do
  if "$VERIFAST" -target Linux64 -prover z3v4.5 -c $f.c > "$out/$f.txt" 2>&1; then
    echo "$f.c: ACCEPTED (expected: rejected)"
  else
    echo "$f.c: rejected: $(grep -m1 'error' "$out/$f.txt" | sed 's/.*error: //')"
    rejected=$((rejected + 1))
  fi
done
echo "$accepted accepted, $rejected rejected"
[ $accepted -eq 2 ] && [ $rejected -eq 4 ]

echo "== certificates"
gen certificate "$out/latch.vfmanifest" "$out/latch.json" \
  "$out/filter.vfmanifest" "$out/filter.json" > "$out/Generated.lean"
mv "$out/Generated.lean" "$root/Examples/LanderSteps/Generated.lean"
echo "wrote Examples/LanderSteps/Generated.lean"

echo "== the printed ghost against the ghost of Lean, on random traces"
for d in latch filter; do
  gen checker $d > "$out/check_$d.c"
  ${CC:-cc} -o "$out/check_$d" "$out/check_$d.c"
  gen traces $d 2027 500 | "$out/check_$d" | sed "s/^/$d: /"
done
