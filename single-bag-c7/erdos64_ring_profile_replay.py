#!/usr/bin/env python3
"""Exact replay of the seven-cycle attachment test; see the accompanying note."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations, permutations
import json
from pathlib import Path
import re

SIDE_DIGEST = '9a525d8f8574e9f9098c86f35821ded6ac7be18ac6d699c3ba699afd35c17a6c'
PROJECTED_DIGEST = '04107a5f0b87cd22e4f7e7ff0cf6998d2a34a82b1b4d172b40563b77ad7b5bc9'
TARGET = (4, 8, 16, 32)
ROWS = {3: 31, 4: 3567, 5: 436305}
TYPES = {3: 4, 4: 179, 5: 10229}
BIT = {d: set(t - k for t in TARGET for k in (d, 7-d) if k < t) for d in (1, 2, 3)}
ONE_PATH = re.compile(r'([1-5])-([1-5]) m(\d+) L(\d+)\Z')

def expect(value, why):
    if not value:
        raise ValueError(why)

def digest(path):
    h = sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def project(path):
    expect(digest(path) == SIDE_DIGEST, 'unexpected SHA-256 for sides.txt')
    records = {}
    with path.open(encoding='ascii') as f:
        for line in f:
            if not line.strip() or line[0] == '#':
                continue
            head, *linkages = line.strip().split('|')
            n, *degrees = map(int, head.strip().split())
            expect(len(degrees)==5 and all(0<=v<=3 for v in degrees) and n>0, 'table row header')
            contacts = [i+1 for i,d in enumerate(degrees) if d]
            k = len(contacts)
            expect(k in ROWS, 'number of contacts')
            direct = {}
            for token in linkages:
                token=token.strip()
                # A one-path shape has exactly the three fields xy, internal-label mask, length mask.
                if len(token.split()) != 3:
                    continue
                m = ONE_PATH.fullmatch(token)
                expect(m is not None, 'bad one-path shape')
                a,b,inside,mask=map(int,m.groups())
                if inside == 0:
                    expect(a in contacts and b in contacts and a!=b, 'bad contact')
                    key=tuple(sorted((a,b)))
                    expect(key not in direct, 'duplicate unoccupied shape')
                    direct[key]=mask
            profile=0
            for place,(a,b) in enumerate(combinations(contacts,2)):
                mask=direct.get((a,b),0)
                allowed=sum(1<<(d-1) for d in (1,2,3) if not any(mask&(1<<j) for j in BIT[d]))
                profile+=allowed<<(3*place)
            stat=records.setdefault((k,profile),[0,n,n])
            stat[0]+=1
            stat[1]=min(stat[1],n)
            stat[2]=max(stat[2],n)
    return {key:tuple(val) for key,val in records.items()}

def read_projection(path):
    expect(digest(path)==PROJECTED_DIGEST, 'unexpected SHA-256 for projection')
    packets={}
    with gzip.open(path,'rt',encoding='ascii') as f:
        for ln in f:
            k,key,count,lo,hi=map(int,ln.split())
            expect(k in ROWS and 0<=key<8**(k*(k-1)//2) and 0<count and 0<lo<=hi, 'invalid type')
            expect((k,key) not in packets, 'duplicate type')
            packets[(k,key)]=(count,lo,hi)
    return packets

def geometry(k):
    work=[]
    for tail in permutations(range(1,7),k-1):
        arr=(0,*tail)
        distances=tuple(1<<(min(abs(a-b),7-abs(a-b))-1) for a,b in combinations(arr,2))
        work.append((arr,distances))
    return work

def replay(records):
    control=geometry(3)
    # All distances allowed must produce a witness; a 3-terminal star uses length 2
    # and can only use distance 3, whose allowed-distance graph along C7 is triangle-free.
    expect(any(all(b&7 for b in m) for _,m in control), 'positive distance control')
    expect(not any(all(b&4 for b in m) for _,m in control), 'negative star control')
    work={k:geometry(k) for k in ROWS}
    total_rows=Counter();total_types=Counter();tested=Counter();survivors=[]
    for (k,key),(count,lo,hi) in sorted(records.items()):
        total_types[k]+=1;total_rows[k]+=count
        sig=tuple((key>>(3*i))&7 for i in range(k*(k-1)//2))
        for pos,d in work[k]:
            tested[k]+=1
            if all(a&b for a,b in zip(sig,d)):
                survivors.append((k,key,pos,count,lo,hi))
    expect(total_rows==ROWS and total_types==TYPES, 'profile or row coverage is incomplete')
    expect(not survivors, f'injection surviving distance filter: {survivors[:3]}')
    return dict(rows=dict(total_rows),type_counts=dict(total_types),checked_injections=dict(tested),
                total_checked=sum(tested.values()),survivors=len(survivors),
                controls=['unrestricted distances admit a triple','three star terminals cannot all be distance 3'])

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--projection',type=Path)
    ap.add_argument('--official-table',type=Path)
    ns=ap.parse_args()
    expect(ns.projection or ns.official_table, 'supply a data source')
    projected=read_projection(ns.projection) if ns.projection else None
    official=project(ns.official_table) if ns.official_table else None
    if projected is not None and official is not None:
        expect(projected==official,'compact profile does not match original table')
    result=replay(official if official is not None else projected)
    print(json.dumps(result,indent=2))
