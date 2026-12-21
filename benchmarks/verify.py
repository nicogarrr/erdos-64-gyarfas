import argparse,json
from pathlib import Path
from collections import Counter

def load(p):
    rows=Path(p).read_text().splitlines(); n=int(rows[0]); edges=[tuple(map(int,r.split())) for r in rows[1:]]
    if len({tuple(sorted(e)) for e in edges})!=len(edges): raise ValueError('duplicate')
    a=[set() for _ in range(n)]
    for u,v in edges:
        if not 0<=u<n or not 0<=v<n or u==v: raise ValueError('edge')
        a[u].add(v); a[v].add(u)
    if any(len(N)!=3 for N in a): raise ValueError('not cubic')
    todo=[0]; visited={0}
    for v in todo:
        for u in a[v]-visited: visited.add(u);todo.append(u)
    if len(visited)!=n: raise ValueError('disconnected')
    return a

def verify(a,L=(4,8,16)):
    # A cycle has exactly one smallest vertex and one orientation with second < last.
    L=set(L); counts=Counter(); limit=max(L); masks=[1<<i for i in range(len(a))]
    for r,A in enumerate(a):
        for first in A:
            if first<=r: continue
            stack=[(first,2,masks[first]|masks[r])]
            while stack:
                v,d,seen=stack.pop()
                if d in L and v>first and r in a[v]: counts[d]+=1
                if d<limit:
                    stack.extend((w,d+1,seen|masks[w]) for w in a[v] if w>r and not (seen&masks[w]))
    return [counts[l] for l in sorted(L)]

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('graphs',nargs='+'); args=p.parse_args();
    for graph in args.graphs:
        a=load(graph); c=verify(a); print(json.dumps(dict(file=graph,n=len(a),c4=c[0],c8=c[1],c16=c[2],total=sum(c))),flush=True)
