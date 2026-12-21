"""Independent exact cycle counts by pairing internally disjoint half-paths."""
from pathlib import Path
import sys
from collections import defaultdict
from itertools import combinations
E=[tuple(sorted(map(int,row.split()))) for row in Path(sys.argv[1]).read_text().splitlines()]
assert len(E)==len(set(E))==180 and all(0<=i<j<120 for i,j in E)
G=[set() for _ in range(120)]
for i,j in E:G[i].add(j);G[j].add(i)
assert all(len(x)==3 for x in G)
queue=[0]; seen=set(queue)
for i in queue:
 for j in G[i]-seen:seen.add(j);queue.append(j)
assert len(queue)==120
for h in (2,4,8):
 total=0
 for root in range(120):
  ends=defaultdict(list)
  def go(cur,m,n):
   if n==0:
    if cur>root:ends[cur].append(m^(1<<root)^(1<<cur))
    return
   for j in G[cur]:
    if not (m>>j&1): go(j,m|(1<<j),n-1)
  go(root,1<<root,h)
  total+=sum(not(a&b) for vals in ends.values() for a,b in combinations(vals,2))
 assert total%h==0
 print('C',2*h,total//h)
for row in Path(sys.argv[2]).read_text().splitlines():
 tok=row.split()
 if len(tok)<3:continue
 ell=int(tok[0]);P=list(map(int,tok[2:]))
 assert len(P)==len(set(P))==ell and all(j in G[i] for i,j in zip(P,P[1:]+P[:1]))
 print('explicit witness',ell)
