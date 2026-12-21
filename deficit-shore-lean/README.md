# Erdős #64: the deficit-shore lemma in Lean

This is a structural lemma for the [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64). It is not a solution of the conjecture or a claim about arbitrary vertex separators.

## Exact statement

Let the ambient graph be a finite symmetric graph of minimum degree at least three that avoids a family F of simple-cycle lengths. Assume F contains 4 and every length in F is even and at least 4. Assume that no smaller nonempty finite simple graph of minimum degree at least three avoids the same family F. Partition the vertices into two disjoint, nonempty shores. Suppose one shore is bipartite, has at least two vertices, and has at most three edges to the opposite shore.

Then there are exactly three crossing edges with distinct endpoints on the bipartite shore. Those three vertices have induced degree 2 in that shore and ambient degree 3. Every other vertex of the bipartite shore has induced degree at least three. The opposite endpoints may repeat, the opposite shore need not be bipartite, and the bipartite shore need not have at most half the vertices. In particular, a cut with at most two crossing edges and such a shore is impossible under these hypotheses.

The formal input describes the partition by injective finite label maps with cover and disjointness, and supplies three potential crossing-edge slots that cover every actual cross edge. The slots may repeat or be unused in the hypothesis. The degree theorems in `Erdos64DeficitShore.lean` force distinct endpoints on the bipartite shore and the stated degrees. `Erdos64DeficitShoreAuditExact.lean` separately derives that every slot is realized by an actual edge and proves the exact cross-edge equivalence. The argument applies to a proper bipartite shore on either side of the partition.

## Proof organization and verification

- `Erdos64DeficitAccounting.lean` through `Erdos64TwoDeficit.lean` establish the degree-deficit and repair steps, including deletion of a leaf or isolated vertex when needed. The construction rules out the relevant low-deficit shore and deletions via the minimum-order assumption.
- `Erdos64DeficitShore.lean` counts actual neighbours and turns the three-slot cover into a bound on the deficit of the induced shore. Bipartiteness makes the induced relation loopless. The remaining two files of interest are `Erdos64ThreeEdgeCut.lean`, an auxiliary earlier partition result in the dependency chain, and the separate exactness audit named above.
- The packaged Lean 4.12.0 logs record an independent clean rebuild of the twelve sources and the separate exactness theorem. The reported axioms are standard Lean `propext`, `Classical.choice`, and `Quot.sound` or their subsets. No external catalogue, SAT solver, or statistical test is part of the proof.

With Lean 4.12.0 available, run:

```sh
sha256sum -c SHA256SUMS
sh rebuild.sh
```

The rebuild compiles raw source in a new temporary directory and deletes its temporary outputs. AI tools assisted research, formalization, and checking; the raw sources were independently rebuilt and audited. No general #64 result or prize is claimed.
