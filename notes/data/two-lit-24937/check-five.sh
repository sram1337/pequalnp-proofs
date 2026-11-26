#!/usr/bin/env bash
# From the project's Lean environment, with LinkN2 and PermInputs built. No proof-to-numeral conversion.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?usage: check-five.sh EMPTY_OUTPUT_DIR}")
mkdir -p "$out"
[[ -z $(ls -A "$out") ]] || { echo 'output directory must be empty' >&2; exit 1; }
solver=${CADICAL:-"$(lean --print-prefix)/bin/cadical"}
checker=${LRAT_TRIM:-lrat-trim}
expect20() {
  local rc=0
  "$@" || rc=$?
  [[ $rc == 20 ]] || { echo "expected exit 20, got $rc from $1" >&2; exit 1; }
}
# Build both local imports in scratch, then check the conditional six-input theorem.
export LEAN_PATH="$out:${LEAN_PATH:?run under lake env bash}"
lean -j1 --root="$here" -o "$out/Bounds24937.olean" "$here/Bounds24937.lean"
lean -j1 --root="$here" -o "$out/Five24937.olean" "$here/Five24937.lean"
lean -j1 --root="$here" "$here/Exact24937.lean"
# Emit the same formula used by the theorem.
lean -j1 --run "$here/Five24937.lean" > "$out/five.cnf"
cd "$out"
echo 'b4dd2acde921ac05e68af477d881cfe6c3ab5eb8bb0f0ab536207f2ae80f3eaa  five.cnf' | sha256sum -c -
expect20 "$solver" -q --lrat five.cnf five.blrat >solver.log
expect20 "$checker" -S --no-trim five.cnf five.blrat >forward.log
grep -Fx 's VERIFIED' forward.log
grep '^c checked ' forward.log
sha256sum five.cnf five.blrat
