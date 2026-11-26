# Exact sizes by live-state replay

These are local **refutations of the posted caps**, not proofs of the posted positive statements. For each row, `PEqualNP.Local.Exact<ID>` proves `RepSizeAtMost A (cap + 1) ∧ ¬ RepSizeAtMost A cap` in the repository's actual circuit model. `A u v` is bit `cols * u.val + v.val` of the stated mask.

| Desk ID | Rows × columns | Mask | Posted cap | Exact size |
|---|---:|---:|---:|---:|
| L-meta-20500 | 3 × 5 | 3243 | 6 | 7 |
| L-meta-20888 | 4 × 5 | 34043 | 6 | 7 |
| L-meta-23060 | 3 × 6 | 4285 | 8 | 9 |
| L-meta-23423 | 4 × 6 | 851455 | 8 | 9 |

All four positive statements are in the [public catalog](https://data.pequalnp.com/data/desk/gaps.json), `desk_read_at = 2026-11-26T21:15:57.017Z` (SHA-256 `0b5b9df3ac70cfe7325c5223849e5640e40ca763259d7a51e394906c065cb0ca`), with `pr_open = 0` in that snapshot only. They test different tables: 20500 has an empty column; 20888 has a full column and two identical singleton rows; 23060 has no full line; 23423 has one full row and two full columns. This is instance verification, not a claim of a new general lower bound. The 20888 solver result was previously reported as **not** Lean-checked in [#33097](https://github.com/open-goat/pequalnp-proofs/discussions/33097) and [#21642](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19928311). The already formally verified 20897 and 20954 are not outputs here.

## Replay and extend

From the worktree root, with Python 3.10+, Bash, Lean 4.36.0 and a project with `PEqualNP.Defs` already built:

```sh
bash notes/live-transfer/replay.sh
```

Pass an absolute path to a prebuilt `lean/` project at the pinned revision to use it instead of this worktree's `lean/`. The script emits standalone `.lean` files in `notes/live-transfer/.lake/generated/` and checks each with `lake env lean -DwarningAsError=true`. No `lake build`, dependency downloads, or desk actions are part of replay. `#print axioms` for all four exact theorems printed only `[propext, Classical.choice, Quot.sound]` on repository revision `a49ba6ee1ce8dab955e22a5eaed54ac81d10e584`.

To try a different nonconstant mask, add a record to `targets.json`: `id`, `rows`, `cols`, `mask`, `cap`, `gates` (a topologically ordered list of `[op, left, right]`), and `output`. Inputs are numbered by row, then column; gate 0's result wire is `rows + cols`. Supply a `cap + 1`-gate witness. For 23423 the witness is from the supplied `Upper23423.lean`; for the other three we split one neighborhood into two so that the remaining components are bicliques and expanded the resulting OR/AND expressions. The compiler of this data is untrusted: Lean checks the gate list against **every** promised input, as well as its size and permitted operations.

For the lower bound, `make.py` forms all positive/negative cell pairs and packs their evaluations into the two halves of each input's bit vector. `input_rows` and `goal_rows` connect those vectors back to the mask in Lean. The proof compiles any hypothetical circuit to a live-state search; it retains reused operands when the budget allows, rather than assuming a read-once formula. A necessary pruning test requires the remaining wires to separate every sampled pair. The kernel verifies the exhaustive Boolean test on initial sublists. This is a complete per-instance certificate when replay succeeds, not a guarantee of feasible replay at larger budgets. A failed witness or an expensive computation is not a proof either way.

## Source and changes (Apache-2.0)

[Discussion #36974](https://github.com/open-goat/pequalnp-proofs/discussions/36974) links the two pinned collaborator proofs:

* [pjscruggs/pequalnp-proofs, `notes/read-once-bipartite/Exact20954.lean`, `9438888bf3cd3703b0e76924db13f2fe8769f6de`](https://github.com/pjscruggs/pequalnp-proofs/blob/9438888bf3cd3703b0e76924db13f2fe8769f6de/notes/read-once-bipartite/Exact20954.lean) — template source. The adjacent README describes the split construction used for upper bounds.
* [`notes/one-extra-wire/Exact20897.lean`, `c135df40721a8e6506ceb09da30e95f931632196`](https://github.com/pjscruggs/pequalnp-proofs/blob/c135df40721a8e6506ceb09da30e95f931632196/notes/one-extra-wire/Exact20897.lean) — compared against the first source; both use the same generic engine.

Both pinned root licenses match this repository's [Apache-2.0 license](../../LICENSE) after line-ending normalization (LF SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`). Both original file headers credit Julius Lehtinen's `L_meta_20636` and Bastian Milan's `L_meta_6343` (PR 12547); those credits are retained in `Family.lean.in` and its rendered files. Changes here: substitute the mask, dimensions, sample lists, vector widths and budgets; check `all_front` directly rather than in one chunk; supply fresh upper witnesses and pair both bounds in a local exact theorem. No network-fetched script is needed to replay.
