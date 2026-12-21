import argparse
from collections import Counter
from itertools import combinations
from math import comb
from gadget import adjacency,circuits
from verify import load,verify

def profile(a):
    n=len(a); groups=[]; used=set()
    for u,ns in enumerate(a):
        for v,w in combinations(sorted(i for i in ns if i>u),2):
            if v not in a[w]:continue
            T={u,v,w}
            if T&used: raise ValueError('triangles overlap')
            groups.append(T);used.update(T)
    triangles=len(groups)
    groups.extend({i} for i in range(n) if i not in used)
    owner={v:i for i,g in enumerate(groups) for v in g}
    edges=[tuple(sorted((owner[u],owner[v]))) for u,ns in enumerate(a) for v in ns if v>u and owner[u]!=owner[v]]
    assert len(edges)==len(set(edges))
    core=adjacency(len(groups),edges);assert all(len(N)==3 for N in core)
    powers=[p for p in (4,8,16,32,64) if p<=n]; counts=Counter(); base=Counter()
    for cycle in circuits(core,max(powers)):
        l=len(cycle); k=sum(v<triangles for v in cycle); base[l,k]+=1
        for p in powers:
            x=p-l-k
            if 0<=x<=k:counts[p]+=comb(k,x)
    return triangles,counts

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('files',nargs='+');args=p.parse_args()
    for f in args.files:
        a=load(f);t,c=profile(a); check=verify(a)
        assert [c[L] for L in (4,8,16)]==check
        print(f,'n=',len(a),'triangles=',t,'core=',len(a)-2*t,'counts=',sorted(c.items()),flush=True)
