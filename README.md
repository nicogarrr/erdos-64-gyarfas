# Erdős Problem #64: cubic leaf blocks and cycle benchmarks

A computational partial result for the [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64). Every finite simple connected cubic graph with a bridge that avoids cycles of lengths 4, 8, and 16 has at least **94 vertices**. This is a bound for the bridged cubic family, not a resolution of the conjecture.

The [reproducibility ZIP](erdos64-reproduction.zip) packages the source and evidence tree; [its SHA-256 checksum](erdos64-reproduction.zip.sha256) is available separately.

## Exact search at leaf-block order 45

A cubic leaf block has one distinguished vertex of degree two and all other vertices of degree three. The bridge-block tree of a connected cubic graph with a bridge has at least two leaves, each a vertex-disjoint 2-connected leaf block. The degree sum of a leaf block is `3m - 1`, so its order `m` is odd. [De Vallibus, 1 December 2026](https://doi.org/10.5281/zenodo.24719655) ruled out leaf blocks through odd order 43 avoiding `C4`, `C8`, and `C16`. The enumeration here rules out order 45. Hence both leaf blocks have order at least 47 and the full graph has order at least `47 + 47 = 94`. No assumption about `C32` is needed for this deduction.

| Leaf-block order | Covered shards | Shard nodes | Trunk nodes | Total including root | Complete leaves | Candidates |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 45 | 3,317 / 3,317 | 66,644,049 | 3,612 | 66,647,662 | 0 | 0 |

[Deterministic depth-15 manifest](leaf-blocks/depth15.manifest) · [All order-45 receipts](leaf-blocks/m45/receipts.log) · [Reconciliation](leaf-blocks/m45/reconciliation.txt) · [Method and controls](notes/root-bfs-enumeration.md).

The original search notes describe the algorithm, rather than serve as the status ledger. The order-45 closeout is recorded here and in the reconciliation. The [order-47 folder](leaf-blocks/m47/) contains the recorded partial runs; its unfinished shard is not counted toward a bound. No order-47 exclusion is claimed in this version.

### Replay the enumeration

Requires a C++20 compiler, Python 3.10+, and a shell. Run from the repository root. The first three commands build and verify the separator and the published receipts; the next two replay all 3,317 subtrees and compare the receipts byte-for-byte:

```sh
g++ -std=c++20 -O3 leaf-blocks/src/exact.cpp -o /tmp/eg-exact
/tmp/eg-exact split 45 15 > /tmp/eg-depth15.manifest
cmp /tmp/eg-depth15.manifest leaf-blocks/depth15.manifest
python3 leaf-blocks/src/reconcile.py 45 /tmp/eg-depth15.manifest \
  leaf-blocks/m45/receipts.log --spine-nodes 3612 --combined /tmp/eg-m45-reconciled.log
/tmp/eg-exact run 45 15 /tmp/eg-depth15.manifest 0 3317 > /tmp/eg-m45-replayed.log
cmp /tmp/eg-m45-replayed.log leaf-blocks/m45/receipts.log
```

The full replay can be split into disjoint half-open shard ranges. A separate [adversarial test](leaf-blocks/src/audit.cpp) checks the incremental `C16` test against direct DFS and recomputes frontier invariants from scratch. See the [test output](leaf-blocks/audit.log) and [positive controls](leaf-blocks/controls-corrected.log). This is a computational enumeration using the same rooted-BFS approach as the cited work; the receipts let another reader audit coverage and rerun it. They are not a formal proof certificate or a second independent implementation of the enumerator.

## Degree-five lifts with monodromy A₅

The [lift census](lifts/) covers 276 specified cubic bases: the two Loupekine snarks and 274 nonbipartite bases from Markström's catalog at orders 26 and 28. No degree-five lift in this family avoids all the required cycle lengths. Across the order-26 and order-28 bases, 1 and 53 lifts, respectively, avoid all of `C4`, `C8`, and `C16`; every one has a `C32`. The [replay package](lifts/replay.zip) includes all case logs and code. Explicit order-130 and order-140 examples have edge-checked witnesses at lengths 32, 64, and 128. This computation does not cover other base graphs or covers with other monodromy groups.

## Explicit cubic graphs

`Ck` counts unoriented simple cycles of length `k`. For the 120-vertex graph the entries marked `present` are existence witnesses, not full counts.

| Order | C4 | C8 | C16 | C32 | C64 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| [60](benchmarks/n60.edges) | 0 | 0 | 23 | [201,508](benchmarks/n60-c32-witness.txt) | Does not fit |
| [62](benchmarks/n62.edges) | 0 | 0 | 12 | [229,914](benchmarks/n62-c32-witness.txt) | Does not fit |
| [120](constructions/a5-lift/best120.edges) | 0 | 0 | 0 | [Present](constructions/a5-lift/best120.report) | [Present](constructions/a5-lift/best120.report) |

The order-60 and order-62 examples extend [Fabian Arévalo's benchmark series](https://fabianarevalo.com/erdos-gyarfas), whose explicit order-56 and order-58 examples have 56 and 37 16-cycles, respectively, with no 4- or 8-cycles. These are different orders, so this is a comparison of examples, not a same-order record or optimality claim. The 120-vertex non-abelian lift is a construction seed, not a smallest-order example. None is a counterexample.

```sh
python3 benchmarks/verify.py benchmarks/n60.edges benchmarks/n62.edges
python3 benchmarks/triangle_counts.py benchmarks/n60.edges benchmarks/n62.edges
python3 constructions/a5-lift/verify_mitm.py \
  constructions/a5-lift/best120.edges constructions/a5-lift/best120.report
sha256sum -c SHA256SUMS
```

The [benchmark search archive](benchmarks/search-pilot.zip), [lift replay archive](constructions/a5-lift/replay.zip), and [3-pole pilot archive](constructions/three-pole-pilot.zip) provide construction code and logs. The 3-pole pilots contain no clean pair to splice and imply no exclusion for entire orders.
