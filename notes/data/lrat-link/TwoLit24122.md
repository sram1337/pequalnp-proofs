# L-meta-24122: mask 266833 on five shared inputs

**Result:** optimum 11 by a kernel-checked upper bound and an externally verified LRAT refutation plus the normalization argument below. The unconditional lower bound actually replayed in the Lean kernel is 7.

The desk proposition asks for **at most 10 gates**. `TwoLit24122.lean` checks the supplied **11-gate sketch** on both orders and the five diagonal inputs: it witnesses the upper bound of 11, not the posted cap. As an independent lower-bound calculation, we also export DIMACS clauses directly from the project's `LinkN.enc2` definition. This encoding uses symmetry restrictions, but their completeness is already proved in Lean. `TwoLit24122.lower_of_unsat` specializes `PromiseN.promiseN_lower`: if the formula at bound `s` is unsatisfiable, **every** `FanInTwo` circuit agreeing on the singleton/pair promise has size at least `s+1`.

The import's `valid_ofCirc` covers zero/one/two sources, repeated or absent wires, NOT ignoring its second input, constants, and any output index. The normal-form existence theorem `exists_nf2` puts unused slots first as padding; no extension by live identity gates is assumed. The finite row-coverage check in `lower_of_unsat` identifies each SAT row and its label with an input constrained by the desk statement. Values on rows of weight zero or greater than two are unrestricted.

### Why the older exact-ten search also covers smaller sizes here (paper argument)

This is not needed by `lower_of_unsat`. First fold constants and aliases, redirecting references: missing wires/outputs read false; the empty operations are constants; singleton AND/OR and binary gates with repeated arguments are aliases; a double NOT is an alias. Ignore NOT's second argument and delete gates unreachable from the output. The target is true on 6 of the 15 rows, whereas a constant, projection, or negated projection is true on 0/15, 5, or 10 rows, respectively. Thus the reduced circuit contains at least one binary gate `u = a ◦ b`, where `◦` is AND or OR and `a ≠ b` as wire indices.

To add **one** gate, insert `v = u ◦ a` immediately after `u`; redirect all former uses of `u`, including the output if necessary, to `v`. Since `(a ◦ b) ◦ a = a ◦ b`, this changes no row, both new operands are distinct, and `u` remains live. It creates no double NOT. Repeat to ten gates. To enforce the old gate order, assign new wire indices greedily by choosing, among ready gates, the least `(larger source, smaller source)` (NOT repeats its one source). Every newly ready gate reads the latest index, strictly larger than the preceding maximum; previously ready gates had keys at least the chosen key. The resulting keys are nondecreasing. Sorting the two inputs of each binary gate preserves the value; the root must come last since every retained gate reaches it. Given such a program, set the one-hot operation/source selectors to its wiring, and set each argument and output variable on each of the 15 rows to its evaluated bit. The selector implications copy source bits, the operation clauses encode the gate truth tables, the unit clauses fix the final wire to the mask, and every intermediate wire has a reader. This satisfies `exact24122.py`'s CNF, so its refutation rules out the original program. The earlier UNSAT log has now been replaced by a checked certificate. This normalization argument and the exact-size CNF are **not** formalized in Lean.

## Reproduction

**Full ten-gate refusal (fastest checked route).** Use CaDiCaL 2.1.2 (included with the pinned Lean distribution) and [lrat-trim at `4231949`](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12) on `PATH`. From `notes/data/lrat-link/`:

```sh
set -e
d=$(mktemp -d)
python3 exact24122.py > "$d/exact.cnf"
rc=0; cadical -q --lrat "$d/exact.cnf" "$d/exact.lrat" || rc=$?; test "$rc" = 20
rc=0; lrat-trim -S --no-trim "$d/exact.cnf" "$d/exact.lrat" || rc=$?; test "$rc" = 20
sha256sum "$d/exact.cnf" "$d/exact.lrat"
```

The Python emitter reproduces the earlier exact-size clauses byte-for-byte. Checked CNF: `670` variables, `8758` clauses, SHA-256 `e68068410d111bbc1ac827165973afb43f92c2de30c8dfaabfed4babd22698d5`. Untrimmed binary LRAT (801,006,591 bytes) SHA-256 `d0b832d6f7b182594fb79adab3d8869e8e25b061d7c3b81c06a4e831f6580ea5`. `lrat-trim` reported `s VERIFIED`, 5,017,889 clauses checked, against independent regeneration of the original solver input. Sanity checks: `(size,mask)=(1,2),(3,2),(1,33554400)` SAT (AND, padded AND, NOT); `(1,266833)` UNSAT.

**Independent at-most encoding.** Use the pinned project and Lean toolchain. From `lean/`, with `lrat-trim` on `PATH`:

```sh
lake build PEqualNP.Library.LRAT.PromiseN
lake env lean ../notes/data/lrat-link/TwoLit24122.lean
# Creates an empty output directory; writes CNF, binary LRAT, status logs and controls there.
lake env bash ../notes/data/lrat-link/replay24122.sh "$(mktemp -d)" 9
```

`CADICAL` and `LRAT_TRIM` may be set to executable paths. Pass `6` for a fast replay. Six controls test padding, both constants, NOT, an input output, and the impossibility of computing `x₀ AND x₁` without a gate. Binary LRAT is used for the reproducer to limit disk use; the checker verifies the proof against the freshly exported CNF, not against a solver log.

## Checked results

- `upper` and `lower_of_unsat` elaborate with Lean v4.36.0. Neither theorem uses `native_decide`.
- Bound 6 was **also checked in the Lean kernel**, proving `TwoLit24122.lower_seven`: every such circuit has at least 7 gates. `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`. The generated standalone Lean file has SHA-256 `2d2bd206dc6c2b40a5ddd81ee6c2f7e21ae74d359fbb46b15ec9badadd401b98` (3.5 MiB; generated rather than tracked). Reproduce from `lean/`:
  ```sh
  set -e
  d=$(mktemp -d)
  lake env bash ../notes/data/lrat-link/replay24122.sh "$d" 6
  rc=0; lrat-trim -a "$d/target.cnf" "$d/target.lrat" "$d/trim.lrat" || rc=$?; test "$rc" = 20
  python3 ../notes/data/lrat-link/kernel24122.py "$d/target.cnf" "$d/trim.lrat" "$d/Lower7.lean"
  lake env lean -j1 "$d/Lower7.lean"
  ```
- Bound 9: directly exported CNF SHA-256 `a5777aa0acb4f687759e1a273773a817726ccbc6ad0f35a2a476445c7844efde` (`3745` DIMACS variables, `11515` clauses). CaDiCaL 2.1.2: `s UNSATISFIABLE`. drat-trim's separate `lrat-check` (source commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`): `c VERIFIED`, 1,892,488 added clauses. Text proof SHA-256 `c35e0a316f90e756a9111f81fdeb8ba264631abfbfbf08a11f533f007220e722`. The binary replay above also returned `s VERIFIED` with `lrat-trim`; binary LRAT SHA-256 `a26e8e8c29e6bc597ce267a1624c14abd3a3f684062ae1ffd6a5b39da7b4fb60`.
- Bound 10: Lean DIMACS SHA-256 `c81b109472f6b1b0853628dc8a566965e7a7527f8440698b3e0f16c8868d30b7` (`4215` DIMACS variables, `14315` clauses). A full LRAT replay for *this second encoding* was not completed; its checked refusal goes through size 9.

The external verifier checks a DIMACS refutation, not a Lean declaration. The kernel route via `lower_of_unsat` at bound 10 still requires a term of `¬ FormulaSat (TwoLit24122.formula 10 266833)`; `lower_of_unsat` accepts exactly that hypothesis.
