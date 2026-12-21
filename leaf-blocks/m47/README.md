# Completed search at leaf-block order 47

All 3,317 depth-15 shards were completed. No full leaves or candidates were found.

| Shards | Covered | Nodes excluding the global separator trunk and root |
| --- | ---: | ---: |
| `[0, 1659)` | 1,659 | 59,001,796 |
| `[1659, 3316)` | 1,657 | 86,068,565 |
| `3316` | 1 | 4,180,174 |
| Total | 3,317 | 149,250,535 |

Adding 3,612 global trunk nodes and one root gives **149,254,148 nodes**, using the cited preprint's counting convention. See the [canonical receipts](receipts.log) and [global reconciliation](reconciliation.txt). The [depth-15 manifest](../depth15.manifest) is byte-identical to the one used at order 45.

The last shard was split into 596 depth-19 subshards. They contributed 4,179,861 nodes, and the local trunk contributed 313. No extra root is added when aggregating the last shard. The [depth-19 manifest](shard3316-depth19.manifest), [subshard receipts](shard3316-depth19.log), [nested reconciliation](shard3316-reconciliation.txt), and [final shard receipt](shard3316-final.log) document that count. The two earlier TSVs and evidence archives retain the original range logs, where shard 3316 was still pending.

From the repository root, regenerate the nested manifest and validate the subshard receipts:

```sh
g++ -std=c++20 -O3 leaf-blocks/src/subsplit.cpp -o /tmp/eg-subsplit
/tmp/eg-subsplit subsplit 47 15 leaf-blocks/depth15.manifest 3316 3317 19 \
  > /tmp/eg-m47-3316-depth19.manifest
cmp /tmp/eg-m47-3316-depth19.manifest leaf-blocks/m47/shard3316-depth19.manifest
python3 leaf-blocks/src/reconcile.py 47 /tmp/eg-m47-3316-depth19.manifest \
  leaf-blocks/m47/shard3316-depth19.log --spine-nodes 313
python3 leaf-blocks/m47/verify-evidence.py leaf-blocks/m47/replay-low.zip \
  leaf-blocks/m47/replay-high.zip leaf-blocks/m47/receipts-high.tsv \
  leaf-blocks/m47/shard3316-final.log /tmp/eg-subsplit /tmp/eg-m47-rebuilt.log
cmp /tmp/eg-m47-rebuilt.log leaf-blocks/m47/receipts.log
```
