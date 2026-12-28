#!/bin/sh
# Print the headers from Architecture.presentation, run VeriFast 26.10 on the
# eight programs, generate the certificates, and test the printed expressions. Set VERIFAST to the binary.
#
# Expected: latch.c and filter.c accepted. Rejected: latch_wrong.c and
# filter_wrong.c (no altitude check), latch_wrong_init.c (a wrong first value
# of the variable), filter_wrong_start.c (a wrong first ghost),
# filter_wrong_twice.c (two reads in one pass) and filter_wrong_skip.c (a
# step that reads nothing).
#
# The header of a design names the module of its program (latch, filter), so
# VeriFast reads each wrong program under the name of its design.
#
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
VERIFAST=${VERIFAST:-$HOME/spec-extract/verifast/verifast-26.10/bin/verifast}
gen() { (cd "$root" && lake env lean --run Examples/LanderSteps/Gen.lean "$@"); }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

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
  # With -json, VeriFast exits with 0 for a program that it rejects also. The
  # verdict is the result in the JSON text.
  "$VERIFAST" -target Linux64 -prover z3v4.5 -c -emit_vfmanifest -json $f.c > "$out/$f.json" || true
  if grep -q '"result":\["success"' "$out/$f.json"; then
    echo "$f.c: accepted"
    accepted=$((accepted + 1))
  else
    echo "$f.c: REJECTED (expected: accepted): $(grep -o '"[^"]* [^"]*"' "$out/$f.json" | head -1)"
  fi
  mv -f $f.vfmanifest "$out/" 2>/dev/null || true
done
for f in latch_wrong latch_wrong_init filter_wrong filter_wrong_start filter_wrong_twice filter_wrong_skip; do
  d=${f%%_*}
  mkdir -p "$out/$f"
  cp $f.c "$out/$f/$d.c"
  cp gen_$d.h "$out/$f/"
  if (cd "$out/$f" && "$VERIFAST" -target Linux64 -prover z3v4.5 -c $d.c) > "$out/$f.txt" 2>&1; then
    echo "$f.c: ACCEPTED (expected: rejected)"
  else
    echo "$f.c: rejected: $(grep -m1 'error' "$out/$f.txt" | sed 's/.*error: //')"
    rejected=$((rejected + 1))
  fi
done
echo "$accepted accepted, $rejected rejected"
# Stop here if a verdict is not the expected one.
if [ $accepted -ne 2 ] || [ $rejected -ne 6 ]; then exit 1; fi

echo "== certificates"
gen certificate "$out/latch.vfmanifest" "$out/latch.json" \
  "$out/filter.vfmanifest" "$out/filter.json" > "$out/Generated.lean"
mv "$out/Generated.lean" "$root/Examples/LanderSteps/Generated.lean"
echo "wrote Examples/LanderSteps/Generated.lean"

echo "== the printed expressions against the machine of Lean, on random traces"
for d in latch filter; do
  gen checker $d > "$out/check_$d.c"
  ${CC:-cc} -o "$out/check_$d" "$out/check_$d.c"
  gen traces $d 2027 500 | "$out/check_$d" | sed "s/^/$d: /"
done

echo "== the header files against the printed headers, in the kernel of Lean"
(cd "$root" && lake env lean Examples/LanderSteps/Headers.lean) && echo "ok: gen_latch.h, gen_filter.h"
