# Desk circuit research handoff

These are fixed-instance results, **not accepted desk submissions**. The Lean checks here use upstream [`a49ba6e`](https://github.com/open-goat/pequalnp-proofs/tree/a49ba6ee1ce8dab955e22a5eaed54ac81d10e584), Lean 4.36.0 and its pinned Mathlib. The public rows ask for circuits **at most** the posted caps. Proving their negations does not solve those positive proof units. An official counterclaim requires a separately assigned unit with the matching negated proposition, one correctly named file, and acceptance by the base checker ([contribution rules](../../CONTRIBUTING.md)). A fork note, issue or discussion does not confer acceptance.

| Desk ID | Posted cap | What this package establishes |
|---|---:|---|
| L-meta-20500, 20888, 23060, 23423 | 6, 6, 8, 8 | Exact monotone sizes **7, 7, 9, 9**, respectively. [Transferred Lean replay](../live-transfer/README.md) checks both bounds on the one-row, one-column promise, all shared wires permitted. For 23423, also see the separate original [one-file lower](23423/Refute23423.lean) and [nine-gate upper](23423/Upper23423.lean). |
| L-meta-24122 | 10 | Signed minimum **11**. [24122 replay](../data/lrat-link/TwoLit24122.md): kernel checks an 11-gate witness and lower bound 7. The exact lower needs the paper normalization and externally verified ten-gate LRAT. A different `enc2` formula has externally checked UNSAT through bound 9; the exact-ten proof is not a certificate for that formula. |
| L-meta-24937 | 9 | Signed minimum **10**. [24937 replay](../data/two-lit-24937/README.md): kernel checks a 10-gate witness, strict restriction and lower bound 9. Excluding size 9 uses an [externally verified five-point LRAT](../data/two-lit-24937/five-certificate.md) or the independent Rust enumeration. The Lean lower bound of 10 retains the UNSAT hypothesis. |
| 719 selected desk IDs | various | [Orbit scan and public target projection](orbit/README.md): 634 nonconstant tight cases computationally excluded plus two direct zero-gate exclusions. The other **83** are unresolved by this argument. No claim about every open row or about current desk status. |
| L-meta-25012 | 25 | [26-gate upper](25012/Upper25012_26.lean) only. It neither reaches 25 nor proves that 25 is impossible. [Existing L_meta_20279](../../lean/PEqualNP/Outside/L_meta_20279.lean) on the same mask states ≤28 and already exhibits a 26-gate list. No new best size is claimed. |

The signed cases use AND/OR/NOT, fan-in at most two, shared wires, one counted gate per NOT, and agreement only on singleton and distinct-pair inputs. Off-promise values are unrestricted. Do not mix them with the bipartite monotone model.

## Start here

Use a Linux/Bash checkout with LF line endings. From the repo root, with the pinned project dependencies available, build only the needed imports (normal Lake build output; no source changes):

```sh
(cd lean && lake build PEqualNP.Defs PEqualNP.Library.LRAT.PromiseN PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.Library.LRAT.LinkN2)
sha256sum -c notes/desk-circuit-audit/SHA256SUMS
for f in notes/desk-circuit-audit/{23423,25012}/*.lean; do
  (cd lean && lake env lean -DwarningAsError=true "../$f") || exit 1
done
bash notes/live-transfer/replay.sh
```

The linked 24122, 24937 and orbit packages give the commands for their additional checks. For 24937 the replay builds a **local** `Bounds24937` module entirely in scratch; do not add it to the project's `Outside/` directory. For 24122 allow about 0.8 GB for the untrimmed exact-ten LRAT alone. Generated Lean, solver output and proof binaries are not part of the handoff.

## Sources and integrity

* [Public desk catalog](https://data.pequalnp.com/data/desk/gaps.json); historical snapshot hash for the four transfer rows in the [replay notes](../live-transfer/README.md), separate status snapshot hash in [orbit](orbit/README.md). See the [23423 desk proposition](https://pequalnp.com/desk/row?gap=L-meta-23423) for the polarity of the claim.
* [Discussion #36974](https://github.com/open-goat/pequalnp-proofs/discussions/36974) links the two pinned source proofs for the transferred search. The [source and changes](../live-transfer/README.md#source-and-changes-apache-20) retain credits to Julius Lehtinen and Bastian Milan and identify the Apache-2.0 source revisions. The patch independently replayed before packaging had SHA-256 `bb5b5b8783a7387020df3ed913a238a3ab9fa26766b9f9e24470dec91764969e`; this handoff updates its README. [Discussion #33097](https://github.com/open-goat/pequalnp-proofs/discussions/33097) and [#21642 comment](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-19928311) give prior solver context, not evidence of acceptance. Public discussion receipts: [#36974, comment 19933492](https://github.com/open-goat/pequalnp-proofs/discussions/36974#discussioncomment-19933492) and [#37025, comment 19933914](https://github.com/open-goat/pequalnp-proofs/discussions/37025#discussioncomment-19933914).
* [Apache-2.0 license](../../LICENSE). Lean definitions and the existing `notes/data/lrat-link/genrow.py` generator are from the pinned upstream tree. `SHA256SUMS` records this package's LF file bytes (excluding the manifest itself). For the original 23423 lower, the earlier independently reviewed file hashed to `27d7d1beeb4a14342b40aba0a9909226ebae15dd5cc6740b6aa41925fc421081`; the supplied standalone source differs only by changing “two alternatives” to “two cases” in a comment. Its current digest and the unchanged upper's digest are in the manifest.
