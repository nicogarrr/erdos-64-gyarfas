# Tutte–Coxeter covers with one to six sheets

A Lean 4 proof that a cover of the Tutte–Coxeter graph in the `LocalCover`
model below contains a simple cycle of length 8 or 16 if it has between one
and six sheets. This is a restricted case of Erdős Problem #64. It does not
settle the general conjecture or assert a bound for larger covers. The proof
requires no external graph catalogue, external enumeration, search certificate
or Mathlib.

## Statement and model

The final theorem is `Erdos64.tutte_coxeter_cover_small` in
[`Erdos64Cover.lean`](Erdos64Cover.lean). Its assumptions are `0 < m`,
`m ≤ 6`, and `LocalCover TutteCoxeter.Adj adj m`. In this model:

- Each base vertex has an indexed fibre of `m` vertices, labelled by
  `Fin m`. The map from pairs of base vertices and sheet labels into the
  upper graph is injective.
- The upper graph adjacency is symmetric. For each ordered base edge and
  each sheet at its source, there is a unique neighbour in the fibre over
  its target.
- The model does not require the upper graph to consist solely of those
  vertices or to exclude additional edges elsewhere. This is enough to find
  a cycle. No adapter to an external graph-cover definition is included.

A simple cycle is recorded by an injective map from `Fin n` into the upper
graph, with an edge from each index to its successor modulo `n`.

## Proof

1. `Erdos64Small.lean`: in a simple cubic bipartite graph with at most six
   vertices per side and a vertex to start from, a vertex and its six
   nonreturning two-edge walks force a 4-cycle. Without one, all seven
   endpoints, including the starting vertex, would be distinct.
2. `Erdos64Subdivision.lean`: in a cubic bipartite multigraph, two parallel
   edges become a simple 8-cycle when each edge is subdivided into a path of
   length four. Without parallel edges, the 4-cycle above becomes a simple
   16-cycle under the same subdivision.
3. `Erdos64TutteCoxeter.lean`: in the duad–syntheme incidence model,
   the duads `12` and `13` are joined by three internally disjoint paths of
   length four, through the middle duads `45`, `46` and `56`. The proof
   checks all eleven vertices and all twelve edges of this theta subgraph.
4. `Erdos64Cover.lean`: the local lifting property and symmetry give a
   bijection of sheet labels along each base edge. Composing four such
   bijections along each theta path gives the three matchings of a cubic
   bipartite multigraph. Its length-four subdivision embeds injectively
   in the upper graph.

The graph representation follows John Baez, [“Tutte–Coxeter Graph”](https://blogs.ams.org/visualinsight/2015/08/15/tutte-coxeter-graph/),
*Visual Insight* (2015), which describes the incidence relation between
2-element subsets and partitions into three pairs. No source text, figure,
third-party code, or graph-catalogue data is bundled.

## Reproduce

Install Lean 4.12.0 (the included `lean-toolchain` selects it when using
Elan). From this directory, run:

```sh
sh replay.sh
```

Set `LEAN_BIN=/absolute/path/to/lean` to use a standalone installation.
The script compiles the four sources in order in an empty temporary directory
and removes the generated files when done. The Linux x86-64 run is recorded
in [`verification.txt`](verification.txt) and the package files are covered by
[`SHA256SUMS`](SHA256SUMS). The printed axiom audit for the final result lists
only `propext`, `Classical.choice` and `Quot.sound`; the two explicit
base-theta theorems depend on no axioms. The finite base checks use Lean's
`decide` and are checked by the kernel.
