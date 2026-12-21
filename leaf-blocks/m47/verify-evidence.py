import csv, io, re, subprocess, sys
from pathlib import Path
from zipfile import ZipFile

lower, upper, uppertsv, final, binary, output = map(Path,sys.argv[1:])
root = Path(__file__).resolve().parent.parent
full = (root/'depth15.manifest').read_bytes()
source = (root/'src'/'exact.cpp').read_bytes()
a,b=ZipFile(lower),ZipFile(upper)
for archive in (a,b):
    assert archive.read('tasks47')==full and archive.read('exact.cpp')==source
assert b.read('receipts.tsv')==uppertsv.read_bytes()
pat=re.compile(r'shard 47 (\d+) nodes (\d+) leaves (\d+) solutions (\d+)')

def parse_text(blobs):
    vals={}
    for blob in blobs:
        for ln in blob.decode().splitlines():
            if not ln.startswith('shard '):continue
            m=pat.fullmatch(ln);assert m,ln
            i,n,l,s=map(int,m.groups());v=(n,l,s)
            assert n>0 and 0<=s<=l
            assert i not in vals or vals[i]==v,(i,vals[i],v)
            vals[i]=v
    return vals

def parse_tsv(data,fieldnames):
    d={}
    reader=csv.DictReader(io.StringIO(data.decode()),delimiter='\t')
    assert reader.fieldnames==fieldnames
    for row in reader:
        i=int(row['shard_id']);n=int(row['nodes']);l=int(row['leaves']);s=int(row.get('candidates',row.get('solutions')))
        assert i not in d and n>0 and 0<=s<=l
        if 'm' in row:assert row['m']=='47'
        d[i]=(n,l,s)
    return d

def coverage(ds,low,high):
    assert set(ds)==set(range(low,high)), (sorted(set(range(low,high))-ds.keys())[:10],sorted(ds.keys()-set(range(low,high)))[:10])
    return tuple(map(sum,zip(*ds.values())))

def regenerate(parent):
    p=subprocess.run([str(binary.resolve()),'subsplit','47','15',str(root/'depth15.manifest'),str(parent),str(parent+1),'20'],capture_output=True,check=True)
    m=re.fullmatch(rb'subsplit parent=(\d+) depth=20 shards=(\d+) spine_nodes=(\d+)\n',p.stderr)
    assert m, p.stderr
    i,c,n=map(int,m.groups());assert i==parent
    assert len(p.stdout.splitlines())==c
    # No full leaf can occur on the trunk before separator depth 20 at order 47.
    return p.stdout,n,c,0,0

low_fields=['shard_id','nodes','leaves','candidates']
low=parse_tsv(a.read('receipts47.tsv'),low_fields)
low_direct=parse_text([a.read(p) for p in a.namelist() if p.startswith('logs/') and p.endswith('.out')])
for i in (753,1514):
    manifest,n,c,l,s=regenerate(i)
    assert a.read(f'sub{i}/tasks20')==manifest
    direct=parse_text([a.read(p) for p in a.namelist() if p.startswith(f'sub{i}/logs/') and p.endswith('.out')])
    assert direct==parse_tsv(a.read(f'sub{i}/receipts47.tsv'),low_fields)
    sn,sl,ss=coverage(direct,0,c);t=(n+sn,l+sl,s+ss)
    assert i not in low_direct or low_direct[i]==t
    low_direct[i]=t
assert low_direct==low
assert coverage(low,0,1659)==(59001796,0,0)
print('lower depth 15 [0,1659): 1,659/1,659 IDs, 59,001,796 nodes, checks against raw logs and two regenerated subpartitions passed')

up=parse_tsv(b.read('receipts.tsv'),['m','shard_id','nodes','leaves','solutions','mode'])
assert parse_text([b.read('exhaust47-1659-3317.log')])==up
upsplits=[]
for row in csv.DictReader(io.StringIO(b.read('receipts.tsv').decode()),delimiter='\t'):
    if row['mode']=='direct':continue
    assert row['mode']=='split20',row
    i=int(row['shard_id']);upsplits.append(i)
    manifest,n,c,l,s=regenerate(i)
    assert b.read(f'subtasks-{i}')==manifest
    assert b.read(f'subsplit-{i}.log')==f'subsplit parent={i} depth=20 shards={c} spine_nodes={n}\n'.encode()
    direct=parse_text([b.read(f'parts-{i}/receipts.log')]);sn,sl,ss=coverage(direct,0,c)
    assert up[i]==(n+sn,l+sl,s+ss),(i,up[i],(n+sn,l+sl,s+ss))
assert coverage(up,1659,3316)==(86068565,0,0)
print(f'upper depth 15 [1659,3316): 1,657/1,657 IDs, 86,068,565 nodes, checked {len(upsplits)} regenerated subpartitions')
last=parse_text([final.read_bytes()]);assert coverage(last,3316,3317)==(4180174,0,0)
merged=low|up|last
assert coverage(merged,0,3317)==(149250535,0,0)
output.write_text(''.join(f'shard 47 {i} nodes {n} leaves {l} solutions {s}\n' for i,(n,l,s) in sorted(merged.items())))
