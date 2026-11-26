# Tight-budget monotone circuit scan

[targets.csv](targets.csv) contains only `id,rows,cols,mask,budget`, sorted by ID. It projects one saved [public desk status](https://pequalnp.com/desk/status) (source SHA-256 `fdcd56744d6aed9b2b5be62c7330d530e3ac04d4edfccafb2546324b2e0b2b5f`). Selection: titles for fan-in-two AND/OR bounds on the three grids below, regardless of availability, excluding L-meta-23423. These are 719 **desk IDs**, not 719 isomorphism classes. Every tuple was matched to the full `RepSizeAtMost` proposition in the separate public catalog snapshot identified in [the transfer notes](../../live-transfer/README.md). No account or availability fields are needed for replay. A set bit at `cols * row + col` means true on that one-row, one-column input.

| Grid | Selected IDs | Tight | Other | Tight-scan prefixes | In-budget hits |
|---|---:|---:|---:|---:|---:|
| 3 × 6 | 75 | 75 | 0 | 237 | 0 |
| 4 × 5 | 259 | 215 | 44 | 399 | 0 |
| 4 × 6 | 385 | 346 | 39 | 842 | 0 |

**Interpretation.** On a nonconstant target, a row input is mandatory if its row has a 1 where another row has a 0: without that input, the first promised input is coordinatewise at most the second on the wires read, contradicting monotonicity. The column test is symmetric. Simplify constants/copies and discard gates outside the output cone. A cone with `g` binary gates and `l` distinct sources has `g+1-l` references beyond the first use of each non-output wire. When `budget ≤ mandatory`, `g ≤ l`: the cone is a formula or has at most one shared internal wire. Cutting there leaves a formula prefix and a formula remainder. The solver tries minimum formula prefix representatives, every distinct placement, and formula costs over the resulting leaves. Only in this tight case is a miss exhaustive for the general DAG problem.

This accounts computationally for **634 nonconstant targets**. The other two tight IDs, L-meta-20977 and L-meta-23097, are constant true at budget zero: a projection is not always true and an absent output reads false. **83 remain unresolved** by this scan. No Lean negative certificate or independent general-purpose solver is supplied for the scan.

## Replay offline

From this directory with Rust (`rustc -O`), Bash and Python 3.10+:

```sh
d=$(mktemp -d)
rustc -O orbit.rs -o "$d/orbit"
python3 test_orbit.py "$d/orbit"
for grid in '3 6' '4 5' '4 6'; do
  python3 orbit_scan.py "$d/orbit" targets.csv $grid --one-shared --tight
done
```

The positive controls compare every 2×3 mask with independent labeled formula enumeration and replay the found gates pointwise; a synthetic 3×6 example tests genuine sharing and relabeling. To print exactly the 83 unresolved IDs (same directory):

```sh
python3 -B - <<'PY'
from orbit_scan import goals, tight
for grid in [(3, 6), (4, 5), (4, 6)]:
    for target in goals('targets.csv', *grid):
        if not tight(target):
            print(target[0])
PY
```
