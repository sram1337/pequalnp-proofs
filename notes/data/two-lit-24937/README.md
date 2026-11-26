# L-meta-24937: signed two-lit circuits

The mask is read at `n * min(i,j) + max(i,j)`, including the diagonal (single lit input). The desk requests **at most 9** gates. The supplied circuit has **10**, and exhaustive computation gives **10** as the minimum. The two levels of checking are distinct:

| Evidence | Six-point result |
|---|---|
| Lean kernel: explicit circuit, gate elimination, four-point LRAT certificate | `9 ≤ size`; `10` is attained |
| Add an [externally checked LRAT refutation](five-certificate.md) on the five-point restriction | `10 ≤ size`, hence exactly `10`; the Lean theorem assumes UNSAT |
| Alternatively, add independent exhaustive Rust enumeration on the five-point restriction | `10 ≤ size`, hence exactly `10` |

[Bounds24937.lean](Bounds24937.lean) checks the 10-gate upper on all 36 ordered pairs. Its reusable `pinHead` theorem restricts the first input and saves a gate if (1) flipping it can change the output and (2) the pinned function is nonconstant. It applies to the *actual total function of the circuit*, so no assumptions are made about values outside the promise. For mask 4312639, compare `(0,1)` with singleton `1`; pinning input 0 low leaves mask 8668. For the latter mask, compare `(0,4)` with singleton `0`; pinning the **last** input low leaves mask 2284. Each step removes at least one counted gate, NOT included. A five-point upper of 9 is also checked in [L_meta_21640.lean](../../../lean/PEqualNP/Outside/L_meta_21640.lean).

## Replay the Lean numerical lower

From `lean/`, with the project's pinned toolchain on PATH:

```sh
lake build PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.Library.LRAT.LinkN2
lake env bash ../notes/data/two-lit-24937/check-four.sh "$(mktemp -d)"
```

The original research source used the namespace `PEqualNP.Outside.Bounds24937`. The script builds it as a local module `Bounds24937` in scratch and prepends that directory to the Lean search path. Do **not** install it under `lean/PEqualNP/Outside/`.

The script emits the library's signed `enc2` formula on exactly the ten promised four-point rows and six gate slots. It runs bundled CaDiCaL, generates the project checker proof, and invokes Lean on `Lower24937.lean`. Only the small regeneration script is kept here, not the generated 2.5 MiB of Lean numerals. `fourLower` connects UNSAT to **agreement only on the promised rows**, via `valid_ofCirc`, `exists_nf2` and `enc2_sat`. `sixLower` applies the two strict restrictions. The pinned run produced 3,635 clauses, 11,215 retained LRAT steps and 222,909 hints. The Rust program is not part of this proof.

## Replay the five-point exhaustion

```sh
d=$(mktemp -d)   # from the directory containing check.rs
rustc -O check.rs -o "$d/check" && "$d/check"
```

Each wire is a 15-bit column on unordered promised pairs. The program checks that the target is neither constant nor an input, that every input is essential (two promised rows differ on just that input, with different outputs), and that its enumeration can find a five-gate signed positive control.

Why it suffices to enumerate this class: choose a minimum circuit computing the promise. Keep only the output cone. Missing wires read false; NOT reads only its first input (default false); nullary AND/OR yield constants, and unary AND/OR and binary gates on equal wires are copies. Propagating literal or promise-constant values through each operation gives a constant or an alias without emitting a gate. The target is nonconstant. If a new column equals an earlier column, replace its downstream uses by the earlier wire. None of these changes need preserve off-promise values. Thus the minimum has only unary NOT and binary AND/OR on distinct wires, no repeated or constant columns, and its output gate is last.

For ordering, repeatedly emit a ready gate with least operand key `(max wire, min wire)` (a NOT has both indices equal). Previously ready gates have no smaller key. Any newly ready gate uses the just-emitted wire, so its maximum index exceeds the preceding gate's maximum. This gives a nondecreasing-key ordering for **every** such DAG without changing any dependency. Ties are retained, including different operations on the same pair.

`need` tracks inputs and gate outputs not yet read. They must all be used in a minimum output cone: every input matters and every non-output gate has a consumer. A binary gate can reduce the count by at most one when adding its own output; a NOT cannot reduce it. A prefix requiring more merges than there are remaining gates cannot end with a single output. The checker tests each budget separately, **not** just exactly eight with an assumption about padding.

| Gate budget | Visited prefixes | Result |
|---:|---:|---|
| 1, 2, 3 | 1 each | UNSAT |
| 4 | 726 | UNSAT |
| 5 | 18,821 | UNSAT |
| 6 | 384,061 | UNSAT |
| 7 | 7,525,241 | UNSAT |
| 8 | 147,972,751 | UNSAT |

These counts and the completeness argument concern the enumerator; they are not a Lean proof of five-point minimality. No result relies on the earlier six-point SAT log.
