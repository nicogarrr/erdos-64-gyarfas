#!/usr/bin/env python3
"""Strictly collect valid per-shard receipts and check an expected ID interval."""
import argparse
import hashlib
import pathlib
import re
import sys

pat = re.compile(r'shard (\d+) (\d+) nodes (\d+) leaves (\d+) solutions (\d+)')
p = argparse.ArgumentParser()
p.add_argument('order', type=int)
p.add_argument('manifest', type=pathlib.Path)
p.add_argument('logs', nargs='+', type=pathlib.Path)
p.add_argument('--start', type=int, default=0)
p.add_argument('--stop', type=int)
p.add_argument('--spine-nodes', type=int)
p.add_argument('--combined', type=pathlib.Path)
a = p.parse_args()
manifest = a.manifest.read_bytes()
ids = []
for line in manifest.splitlines():
    if not line.strip():
        continue
    f = list(map(int, line.split()))
    i, u, next_, cut, open_, edges = f[:6]
    assert i == len(ids) and len(f) == 6 + u and 1 <= u < next_ <= a.order
    assert cut >= 2 and open_ >= 0
    assert sum(m.bit_count() for m in f[6:]) == edges
    assert all(m < 1 << next_ and m & ((1 << (j + 1)) - 1) == 0
               for j, m in enumerate(f[6:]))
    ids.append(i)
want = set(range(a.start, len(ids) if a.stop is None else a.stop))
assert want <= set(ids)
receipts = {}
for name in a.logs:
    for ln in name.read_text().splitlines():
        if not ln.startswith('shard '):
            continue
        m = pat.fullmatch(ln)
        assert m, (name, repr(ln))
        n, i, nodes, leaves, sols = map(int, m.groups())
        assert n == a.order and i in ids and nodes and 0 <= sols <= leaves
        if i not in want:
            continue
        v = (nodes, leaves, sols)
        assert i not in receipts or receipts[i] == v, (name, i, v, receipts[i])
        receipts[i] = v
miss = sorted(want - receipts.keys())
print('manifest_sha256:', hashlib.sha256(manifest).hexdigest())
print(f'm={a.order} expected={len(want)} validated={len(receipts)} missing={len(miss)}')
if miss:
    print('missing:', ' '.join(map(str,miss)))
    sys.exit(3)
nodes, leaves, sols = map(sum, zip(*receipts.values()))
print(f'shard_nodes={nodes} complete_leaves={leaves} solutions={sols}')
if a.spine_nodes is not None:
    assert want == set(ids)
    print(f'spine_nodes={a.spine_nodes} total_without_root={nodes+a.spine_nodes} total_with_root={nodes+a.spine_nodes+1}')
if a.combined:
    rec = ''.join(f'shard {a.order} {i} nodes {v[0]} leaves {v[1]} solutions {v[2]}\n'
                  for i,v in sorted(receipts.items())).encode()
    a.combined.write_bytes(rec)
    print('combined_sha256:', hashlib.sha256(rec).hexdigest())
