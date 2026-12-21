# A census of degree-five lifts with monodromy A₅

This computation tested 276 specified cubic bases. It uses five sheets with even permutations and requires the permutations to generate all of `A5` (order 60). Assignments are counted up to simultaneous relabeling of the sheets, not up to isomorphism of the resulting graphs.

| Base source | Bases | Assignments surviving the simple base-cycle screen | With C4 = C8 = C16 = 0 | Minimum C32 among those with no short cycle |
| --- | ---: | ---: | ---: | ---: |
| [Loupekine snark 1](https://houseofgraphs.org/graphs/1215) and [snark 2](https://houseofgraphs.org/graphs/1217), 22 vertices | 2 | 0 | 0 | None |
| [Markström catalog](http://abel.math.umu.se/~klasm/Data/cubicavoid.html), nonbipartite 26-vertex bases in the C4/C8-free file | 23 | 7 | 1 | 734,868 |
| [Markström catalog](http://abel.math.umu.se/~klasm/Data/cubicavoid.html), nonbipartite 28-vertex bases in the C4/C8-free file | 251 | 71 | 53 | 604,778 |

Every one of the 54 lifts avoiding `C4`, `C8`, and `C16` has a `C32`. The two examples with the smallest `C32` count in their respective groups have explicit cycles of lengths 32, 64, and 128:

- Order 130: [edge list](witnesses/n130.edges), [three cycle witnesses](witnesses/n130-cycles.jsonl).
- Order 140: [edge list](witnesses/n140.edges), [three cycle witnesses](witnesses/n140-cycles.jsonl).

See the [276-case status ledger](results/status.csv) and the cycle-count logs for [order 130](results/m26_all.counts) and [order 140](results/m28_all.counts). Each completed case records zero unresolved lift graphs. The [replay archive](replay.zip) includes C++ and Python source, normalized inputs, full case logs, and replay commands. The [method notes in Spanish](method-es.md) describe how the computation normalizes the spanning tree, screens necessary conditions on simple base cycles, and then tests projected walks. A repeated base vertex only disqualifies the lift if the corresponding walk closes and visits distinct lifted vertices; projecting to a repeated base vertex by itself is not enough.

These results exclude the tested degree-five covers with monodromy `A5` over these 276 bases. They do not exclude other bases, proper subgroups, odd permutations, other cover degrees, or general counterexamples to Erdős Problem #64. The status ledger is computational evidence, not a formal certificate.
