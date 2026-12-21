#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
cadical --version
for module in Graph Normalize Certificate; do
  lean -o "$module.olean" -c "$module.c" "$module.lean"
done
leanc -O2 -shared -fPIC Graph.c Normalize.c Certificate.c -o libProof.so
lean -o Witness.olean Witness.lean
lean -o Rotation.olean Rotation.lean

check_range() {
  local k=$1 start=$2 end=$3 rings=$4 result=$5
  for ((m=start; m<=end; ++m)); do
    echo "Checking k=$k, ring size $m, $rings ring(s)"
    python3 prove.py "$k" "$m" "$rings"
    python3 replay.py "$k" "$m" "$rings"
  done
  lean -o "$result.olean" "$result.lean"
}

check_range 7 20 24 2 Two7
check_range 8 24 31 2 Two8
check_range 9 61 80 1 Cyclic
check_range 9 31 40 2 Two9
lean -o Maxima.olean Maxima.lean
