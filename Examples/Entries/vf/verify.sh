#!/bin/sh
# Generate the header, run VeriFast 26.10 on the four programs, and test the
# printed expressions. Set VERIFAST to the binary.
#
# Expected: requests.c accepted. Rejected: requests_wrong_lost.c (request does
# not record the request), requests_wrong_idle.c (service does nothing) and
# requests_wrong_always.c (service acts with no request).
#
# The header names the module of the program (requests), so VeriFast reads
# each wrong program under that name.
#
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
VERIFAST=${VERIFAST:-$HOME/spec-extract/verifast/verifast-26.10/bin/verifast}
gen() { (cd "$root" && lake env lean --run Examples/Entries.lean "$@"); }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

echo "== header"
gen header > "$out/gen_requests.h"
mv "$out/gen_requests.h" "$here/gen_requests.h"

echo "== VeriFast"
cd "$here"
accepted=0
rejected=0
if "$VERIFAST" -target Linux64 -prover z3v4.5 -c requests.c > "$out/requests.txt" 2>&1; then
  echo "requests.c: accepted: $(tail -1 "$out/requests.txt")"
  accepted=1
else
  echo "requests.c: REJECTED (expected: accepted)"
fi
for f in requests_wrong_lost requests_wrong_idle requests_wrong_always; do
  mkdir -p "$out/$f"
  cp $f.c "$out/$f/requests.c"
  cp gen_requests.h "$out/$f/"
  if (cd "$out/$f" && "$VERIFAST" -target Linux64 -prover z3v4.5 -c requests.c) > "$out/$f.txt" 2>&1; then
    echo "$f.c: ACCEPTED (expected: rejected)"
  else
    echo "$f.c: rejected: $(grep -m1 'error' "$out/$f.txt" | sed 's/.*error: //')"
    rejected=$((rejected + 1))
  fi
done
echo "$accepted accepted, $rejected rejected"
[ $accepted -eq 1 ] && [ $rejected -eq 3 ]

echo "== the printed expressions against the machine of Lean, on random traces"
gen checker > "$out/check.c"
cc -o "$out/check" "$out/check.c"
gen traces 7 500 | "$out/check"

echo "== the header file against the printed header, in the kernel of Lean"
(cd "$root" && lake env lean Examples/Entries/Header.lean) && echo "ok: gen_requests.h"
