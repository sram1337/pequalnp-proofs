# 24937: checked refutation of the five-input quotient

The six-input minimum is **10** using the project's Lean restriction and an externally verified LRAT refutation. **The refutation itself was not checked by the Lean kernel.**

`Five24937.lean` uses `LinkN.enc2 5 8 target rows`: eight slots, including padding, for signed `FanInTwo` circuits. All 15 distinct singleton/pair rows are included. The positive rows, as binary input masks, are `2,5,6,9,10,12,17`. The finite Lean checks relate them to desk mask `8668` (which instead uses `5 * min i j + max i j` as the bit index). No values outside the promise are constrained. `of_unsat` turns a refutation of **this formula** into `9 ≤ C.size` using `valid_ofCirc`, `exists_nf2` and `enc2_sat`.

`Exact24937.lean` applies the supplied `Bounds24937.quotient`: any six-input circuit of size at most 9 would supply a five-input circuit of size at most 8. Lean checked `sixLower_of_unsat` with only `propext`, `Classical.choice`, `Quot.sound` in `#print axioms`; the UNSAT premise remains explicit. `Bounds24937.upper` supplies the matching upper bound. Neither the old Rust search nor a second four-input solve is required.

## Replay

Use Lean v4.36.0, the bundled CaDiCaL 2.1.2 and [lrat-trim](https://github.com/arminbiere/lrat-trim) (tested commit `423194927df747528d5b7364806b5b77b2660c12`). From `lean/`, with the checker on `PATH`:

```sh
lake build PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.Library.LRAT.LinkN2
lake env bash ../notes/data/two-lit-24937/check-five.sh "$(mktemp -d)"
```

The output directory must be new or empty. The script builds the local `Bounds24937` and `Five24937` modules there and checks `Exact24937.lean` against them. It emits the formula from its Lean definition, checks the CNF digest, requires solver exit 20, then requires both exit 20 and `s VERIFIED` from the independent checker. It leaves the binary LRAT and logs in the output directory. Set `CADICAL` or `LRAT_TRIM` to an absolute executable path to override the defaults.

## Evidence and kernel limitation

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `five.cnf` (`p cnf 3291 9117`) | 238,053 | `b4dd2acde921ac05e68af477d881cfe6c3ab5eb8bb0f0ab536207f2ae80f3eaa` |
| `five.blrat` | 35,223,261 | `b1a5b5082e9462832faeed69411a49a4e622065d9a0e83bea8b6f443eb8c79a4` |
| `five.trim` | 27,220,378 | `0faa5e955bce5c32bbf04c94e4897a3dcdece102eb566b6148d88e1905afa18e` |

CaDiCaL took 7.39 s wall time. `lrat-trim -S --no-trim five.cnf five.blrat` forward-checked **305,341** additions and **8,896,888** resolutions, using 10 MB peak RSS. A truncated proof was rejected. Running `lrat-trim five.cnf five.blrat five.trim` separately also returned `s VERIFIED` (success exit 20); trimming kept **215,901** additions and **7,103,238** resolutions. A fresh replay reproduced both the CNF and raw proof byte-for-byte. Only the regeneration inputs are included here.

The trimmed trace still uses roughly 32 times as many resolution hints as the supplied four-input example (222,909 hints). We did not expand it into Lean numerals or attempt a monolithic kernel replay. The exact missing Lean declaration is `¬ PEqualNP.Library.LRAT.FormulaSat Five24937.formula`, not a circuit normalization or restriction lemma.
