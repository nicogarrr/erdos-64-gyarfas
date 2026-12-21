# A conditional exclusion for a single bag spanned by a seven-cycle

**Claim.** Let `G` be a finite simple graph of minimum degree at least three. Suppose it has a tree decomposition with exactly one bag `B` of size seven, all other bags of size at most six, and a seven-cycle whose vertex set is `B`. Assuming the coverage of [Michael Devine's table of pieces](https://zenodo.org/records/25435344), `G` has a cycle of length 4, 8, 16 or 32. The seven-cycle need not be induced. There is no bound on the order of `G` in this subfamily. This does not cover all graphs of treewidth six or settle [Erdős Problem #64](https://www.erdosproblems.com/64).

## Reduction to a single piece

Root the decomposition at `B`. For a component `C` of `G−B`, the bags meeting `C` form a connected subtree: the occurrence subtrees of adjacent vertices of `C` meet, and `C` is connected. The root does not meet `C`. In the topmost bag of this subtree, every contact `a` in `A = N(C) ∩ B` is present. Indeed `a` occurs at the root and at a bag meeting `C` that covers an edge from `a` to `C`; its occurrences contain the path between them. The topmost bag contains an interior vertex and has size at most six, so `|A| ≤ 5`.

Restrict this subtree to `C ∪ A` and discard edges between contacts. The bags still cover all edges of the piece; intersecting occurrence subtrees with the connected restricted subtree retains the running-intersection property. Internal degrees are unchanged because no vertex of `C` has any neighbors outside `C ∪ A`. Thus the piece has treewidth at most five and a bag containing its contacts, as required by [Devine's definition](https://zenodo.org/records/25435344/files/erdos-gyarfas-treewidth-five.pdf). We use Devine's coverage premise that every such piece avoiding the four lengths has a record in the table, which has only 3–5 contacts. In particular a component with 0, 1 or 2 contacts is ruled out by that same premise. We did not independently replay Devine's proof of table coverage.

## Seven-cycle filter

For any two contacts, use only paths recorded with no other contact in the interior. Those paths are internally outside `B`. If their endpoints have circular distance `d ∈ {1,2,3}` on the seven-cycle, then a path of length `ℓ` gives simple cycles of lengths `ℓ+d` and `ℓ+7−d`. A placement is excluded if either length is in `{4,8,16,32}`. All lengths that can trigger this test lie within the recorded cutoff. Extra chords in `B` cannot remove these cycles.

Project the table onto its allowed-distance masks for every contact pair. Trying each injection up to cyclic rotation (fix the first contact at vertex 0) leaves no compatible position for even one piece:

| Contacts | Table rows | Distinct profiles | Injections checked | Compatible |
| --- | ---: | ---: | ---: | ---: |
| 3 | 31 | 4 | 120 | 0 |
| 4 | 3,567 | 179 | 21,480 | 0 |
| 5 | 436,305 | 10,229 | 3,682,440 | 0 |
| **Total** | **439,903** | **10,412** | **3,704,040** | **0** |

If there is no component outside `B`, a chord at circular distance three gives a four-cycle. Otherwise all chords have distance two. The degree condition requires at least four chords to touch all seven vertices, so two of their starting positions are adjacent on the circle. The chords `(i,i+2)` and `(i+1,i+3)`, together with ring edges `(i,i+1)` and `(i+2,i+3)`, give a four-cycle. An independent program also checked all 16,384 chord subsets and found no `C4`-free subset meeting the degree bound.

## Reproduce

Run in this directory with Python 3.10+:

```sh
sha256sum -c SHA256SUMS
python3 erdos64_ring_profile_replay.py --projection erdos64_ring_projected_types.tsv.gz
python3 independent_ring_audit.py
```

For a check of the projection, get `sides.txt` from [Devine's certificate ZIP on Zenodo](https://zenodo.org/records/25435344/files/erdos-gyarfas-treewidth-five-certificate.zip?download=1) and run:

```sh
python3 erdos64_ring_profile_replay.py --official-table sides.txt --projection erdos64_ring_projected_types.tsv.gz
```

The required SHA-256 of `sides.txt` is `9a525d8f8574e9f9098c86f35821ded6ac7be18ac6d699c3ba699afd35c17a6c`, as listed in Devine's preprint. A separate audit hashed the official file, reproduced the projection with a second extractor, and matched all 10,412 profile records including their multiplicities and interior-size extrema. It also enumerated all 25,928,760 labelled injections, without dividing by rotation, and found zero. The publication replay reran both placement checks and the chord check. These checks address the new filter, not the completeness of Devine's table. The 70-row assembly pilot and unrelated 312-case scaffold search are not used here.
