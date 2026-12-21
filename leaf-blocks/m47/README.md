# Leaf-block order 47: partial coverage

The depth-15 manifest is identical to the one for the order-45 run. The completed ranges contain 3,316 of its 3,317 shards and no complete leaves or candidates:

| Shards | Covered | Nodes excluding the separator trunk and root |
| --- | ---: | ---: |
| `[0, 1659)` | 1,659 | 59,001,796 |
| `[1659, 3317)`, except `3316` | 1,657 | 86,068,565 |

The remaining shard is `3316`. This is not an order-47 exclusion and does not raise the order-45 lower bound.

The TSV files and compressed evidence archives retain the individual receipts, program sources and audit materials for their respective ranges.
