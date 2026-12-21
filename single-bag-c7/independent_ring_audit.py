from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import gzip

p=Path('erdos64_ring_projected_types.tsv.gz')
rows=sorted(tuple(map(int,L.split())) for L in gzip.open(p, 'rt'))
assert len(set((r[0],r[1]) for r in rows))==len(rows)
print('canonical plain SHA-256:',sha256(('\n'.join(' '.join(map(str,row)) for row in rows)+'\n').encode()).hexdigest())

def placement_vectors(k):
    out=Counter()
    for positions in permutations(range(7),k):
        vector=0
        for a in range(k-1,-1,-1):
            for b in range(k-1,a,-1):
                cw=(positions[b]-positions[a])%7
                vector=8*vector+(1<<({1:0,2:1,3:2,4:2,5:1,6:0}[cw]))
        out[vector]+=1
    return out

sizes=Counter(); multiplicities=Counter(); tried=Counter(); compatible=Counter(); nonzero_fields=Counter(); brute_patterns={k:placement_vectors(k) for k in [3,4,5]}
assert any((0o777 & v)==v for v in brute_patterns[3])
assert not any((0o444 & v)==v for v in brute_patterns[3])
for k,sig,n,lo,hi in rows:
    pair_count=k*(k-1)//2
    assert 0<=sig<8**pair_count and n>0 and 0<lo<=hi
    sizes[k]+=1; multiplicities[k]+=n
    nonzero_fields[k]+=all((sig//8**i)%8 for i in range(pair_count))
    for vector,num_actual_injections in brute_patterns[k].items():
        tried[k]+=num_actual_injections
        if sig&vector==vector:
            compatible[k]+=num_actual_injections
assert compatible=={}
assert all(n%7==0 for k,n in tried.items())
assert tried=={3:840,4:150360,5:25777080}
assert all(all(m%7==0 for m in vectors.values()) for vectors in brute_patterns.values())
print('per k: rows, profiles, all-labeled injections, modulo rotations, survivors, profiles with no zero pair-mask')
for k in sorted(sizes):print(k,multiplicities[k],sizes[k],tried[k],tried[k]//7,compatible[k],nonzero_fields[k])

# Explicitly try every chord subset and find C4 by testing its three circular orders on every 4-set.
V=range(7); edge=lambda a,b: 1<<(7*min(a,b)+max(a,b))
ring=sum(edge(i,(i+1)%7) for i in V)
chords=[edge(a,b) for a,b in combinations(V,2) if not ring&edge(a,b)]
cycle4=set()
for a,b,c,d in combinations(V,4):
    for x,y,z in [(b,c,d),(b,d,c),(c,b,d)]:cycle4.add(edge(a,x)|edge(x,y)|edge(y,z)|edge(z,a))
min_degree=0; no_c4=0
incidence=[sum(edge(a,b) for b in V if a!=b) for a in V]
for subset in range(1<<len(chords)):
    E=ring|sum(c for i,c in enumerate(chords) if subset>>i&1)
    if any((E&m).bit_count()<3 for m in incidence):continue
    min_degree+=1
    no_c4+=not any((E&m)==m for m in cycle4)
assert len(chords)==14 and no_c4==0
print(f'all {1<<len(chords)} chord subsets: {min_degree} min degree >=3; {no_c4} of those C4-free')
