#!/usr/bin/env python3
from itertools import combinations, permutations
from collections import Counter
V=set(range(7))
L=tuple(map(frozenset,[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]))
assert Counter(p for l in L for p in combinations(sorted(l),2))==dict.fromkeys(combinations(range(7),2),1)
quadrilaterals={frozenset(i for i,l in enumerate(L) if z not in l) for z in V}
for F in quadrilaterals:
    I=[L[i]&L[j] for i,j in combinations(sorted(F),2)]
    assert len(set(I))==6 and all(len(t)==1 for t in I)
for F in combinations(range(7),5):
    assert any(q<=set(F) for q in quadrilaterals)
# Independent finite check of uniqueness of labelled Steiner triple systems up to renaming.
P=list(combinations(range(7),2));N={p:1<<j for j,p in enumerate(P)}
G=[(frozenset(t),sum(N[p] for p in combinations(t,2))) for t in combinations(range(7),3)]
allmask=(1<<21)-1
sols=set()
def go(taken,F):
    if taken==allmask:
        sols.add(frozenset(F));return
    left=allmask^taken; bit=left&-left
    for t,m in G:
        if m&bit and not m&taken:go(taken|m,F+[t])
go(0,[])
orbit={frozenset(frozenset(p[v] for v in l) for l in L) for p in permutations(range(7))}
assert sols==orbit and len(sols)==30
print('STS7 labelled systems=30 single orbit; nonconcurrent quadrilaterals=7; eligible five-line selections=21/21')
