#!/bin/sh
# Verify both designs with VeriFast 26.10. Set VERIFAST to the binary.
set -e
cd "$(dirname "$0")"
VERIFAST=${VERIFAST:-verifast}
for f in latch.c filter.c; do
  echo "== $f"
  "$VERIFAST" -target Linux64 -prover z3v4.5 -c "$f"
done
