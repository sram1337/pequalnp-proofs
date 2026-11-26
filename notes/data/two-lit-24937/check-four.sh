#!/usr/bin/env bash
# Run under `lake env bash` from the pinned project, with LinkN2 and PermInputs built. The
# scratch directory is the only output; no certificate is trusted as an axiom.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mkdir -p "${1:?supply a scratch directory}" && cd "$1" && pwd)
[[ -z $(ls -A "$work") ]] || { echo 'use an empty scratch directory' >&2; exit 1; }
# Local module name Bounds24937; leave the source namespace untouched. No
# installed PEqualNP module (including an older research overlay) is imported.
export LEAN_PATH="$work:${LEAN_PATH:?run under lake env bash}"
lean --root="$here" -o "$work/Bounds24937.olean" "$here/Bounds24937.lean"
solver="$(lean --print-prefix)/bin/cadical"
rows='1,2,3,4,5,6,8,9,10,12'
fn='(x 1 && !(x 0)) || (x 2 && x 3) || (x 0 && (x 2 || x 3))'
cat > "$work/Emit.lean" <<EOF
import PEqualNP.Library.LRAT.LinkN2
open PEqualNP.Library.LRAT.LinkN
def main : IO Unit := do
  let f := enc2 4 6 (rowFun 4 (fun x => $fn)) [$rows]
  let maxVar := f.foldl (fun n c => c.foldl (fun v l => max v (l / 2)) n) 0
  IO.println s!"p cnf {maxVar} {f.length}"
  for c in f do
    IO.println <| String.intercalate " " (c.map (fun l =>
      (if l % 2 = 0 then "" else "-") ++ toString (l / 2))) ++ " 0"
EOF
lean --run "$work/Emit.lean" > "$work/four.cnf"
result=0
"$solver" -q --lrat --no-binary "$work/four.cnf" "$work/four.lrat" || result=$?
[ "$result" -eq 20 ]
python3 "$here/../lrat-link/genrow.py" "$work/four.cnf" "$work/four.lrat" \
  "$work/Generated.lean" Four24937 4 6 "$rows" "$fn" --not --seg 60000
{ echo 'import Bounds24937'; cat "$work/Generated.lean"; } > "$work/Lower24937.lean"
cat >> "$work/Lower24937.lean" <<'EOF'

namespace PEqualNP.Outside.Bounds24937
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

-- The generated total-function lower theorem alone would not suffice here.
-- Link an arbitrary circuit directly on the ten promise rows instead.
theorem fourLower (C : Circuit) (hc : FanInTwo C) (h : Fits (n := 4) C 2284) : 7 ≤ C.size := by
  by_contra! hsz
  have rowsOK : ∀ r ∈ Four24937.rows, r < 2^4 := by decide
  have rowsPair : ∀ r ∈ Four24937.rows, ∃ i j : Fin 4,
      xr 4 r = List.ofFn (pair i j) ∧ rowFun 4 Four24937.fn r = label 2284 i j := by decide
  have hv := valid_ofCirc 4 6 _ (· ∈ Four24937.rows) C hc (show C.size ≤ 6 by omega) (by
    intro r hr
    obtain ⟨i, j, hp, hv⟩ := rowsPair r hr
    exact (congrArg C.eval hp).trans ((h i j).trans hv.symm))
  obtain ⟨M, hv', nf, lex⟩ := exists_nf2 ⟨_, hv⟩
  exact Four24937.unsat ⟨_, enc2_sat rowsOK hv' nf lex⟩

theorem sixLower (C : Circuit) (hc : FanInTwo C) (h : Fits (n := 6) C 4312639) : 9 ≤ C.size := by
  by_contra! hs
  obtain ⟨D, hd, sd, fd⟩ := quotient (s := 7) hc (by omega) h
  obtain ⟨E, he, se, fe⟩ := quotientFour (s := 6) hd sd fd
  have := fourLower E he fe
  omega

#print axioms sixLower
end PEqualNP.Outside.Bounds24937
EOF
lean "$work/Lower24937.lean"
