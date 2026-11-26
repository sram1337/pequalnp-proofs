#!/usr/bin/env bash
# Inside the repo's `lean/` Lake environment; generated files go in an empty directory.
set -euo pipefail
out=$(realpath "${1:?usage: replay24122.sh EMPTY_DIRECTORY [gate_bound=10]}")
bound=${2:-10}
file=$(dirname "$(realpath "$0")")/TwoLit24122.lean
mkdir -p "$out"
[[ -z $(ls -A "$out") ]] || { echo "output directory is not empty" >&2; exit 1; }
solver=${CADICAL:-cadical}
checker=${LRAT_TRIM:-lrat-trim}
generate() { lean --run "$file" "$1" "$2" "$out/$3.cnf"; }
expect() {
  local want=$1 got=0; shift
  "$@" || got=$?
  [[ $got == "$want" ]] || { echo "expected exit $want, got $got: $*" >&2; exit 1; }
}
# A padded AND; missing output=false; nullary AND=true; NOT x0; projection x0; impossible 0-gate AND.
for case in '2 2 10' '0 0 10' '1 33554431 10' '1 33554400 10' '0 31 10' '0 2 20'; do
  read -r s m code <<< "$case"
  generate "$s" "$m" "test-$s-$m"
  expect "$code" "$solver" -q "$out/test-$s-$m.cnf" > "$out/test-$s-$m.log"
done
generate "$bound" 266833 target
# Binary LRAT, checked with a separate program; only exit 20 confirms an empty clause.
expect 20 "$solver" -q --lrat "$out/target.cnf" "$out/target.lrat" > "$out/solver.log"
expect 20 "$checker" -S --no-trim "$out/target.cnf" "$out/target.lrat" > "$out/check.log"
grep -Fx 's VERIFIED' "$out/check.log"
sha256sum "$out/target.cnf" "$out/target.lrat"
