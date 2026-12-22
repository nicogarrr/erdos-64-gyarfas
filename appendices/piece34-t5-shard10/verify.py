#!/usr/bin/env python3
"""Assert replay logs match producer reference numbers exactly.

References: estrato5-ataque-20261222/INFORME.md sections 3-5 and
shard10-64.log / shard10-64.surv.txt in that directory.
"""
import argparse
import re
import sys

def parse(path):
    text = open(path).read()
    kv = {}
    for key, val in re.findall(r"([A-Za-z0-9_>=]+)=(\d+)", text):
        kv.setdefault(key, []).append(int(val))
    return text, kv

def check(name, kv, expected):
    bad = []
    for key, want in expected.items():
        got = kv.get(key)
        if got is None or want not in got:
            bad.append(f"{name} {key}: want {want}, got {got}")
    return bad

fails = []

# --- backtest t=8, all deletions (producer backtest18.log) ---
_, kv = parse("backtest18.log")
fails += check("t8", kv, {
    "graphs": 41301, "bridged": 1435, "ham": 39635, "nonham": 1666,
    "nonham_bridgeless": 231, "elig": 1051604, "elig_d>=6": 42455,
    "elig_nonham": 5755, "elig_nonham_d>=6": 359,
    "surv_nonham": 748, "surv_nonham_d>=6": 6,
})
text18 = open("backtest18.log").read()
for frag in [
    "d_hist_elig: d2=191712 d3=308679 d4=329467 d5=179291 d6=37377 "
    "d7=4687 d8=370 d9=21",
    "d_hist_surv_nonham: d2=490 d3=183 d4=49 d5=20 d6=5 d7=1",
    "marks_d6_nonham total=77220 valid=0 valid_a_ge11=0 fail "
    "C4=75720 C8=1500 C16=0 C32=0 Smax=0 Smin=0",
    "marks_lowd_nonham total=9549540 valid=0 valid_a_ge11=0 fail "
    "C4=8922536 C8=627004 C16=0 C32=0 Smax=0 Smin=0",
    # stronger than producer: marks over ALL survivors (incl. Hamiltonian
    # graphs' cores) also have zero valid
    "marks_d6 total=3951090 valid=0",
    "marks_lowd total=32561100 valid=0",
]:
    if frag not in text18:
        fails.append(f"t8 missing fragment: {frag}")

# --- backtest t=7 (producer INFORME section 3) ---
text20 = open("backtest20.log").read()
for frag in [
    "graphs=510489 bridged=12671 ham=495991 nonham=14498 "
    "nonham_bridgeless=1827",
    "elig=50693 elig_d>=6=3538",
    "surv=6348 surv_d>=6=96",
    "marks_d6 total=3055104 valid=0 valid_a_ge11=0 fail "
    "C4=2991823 C8=63281 C16=0 C32=0 Smax=0 Smin=0",
]:
    if frag not in text20:
        fails.append(f"t7 missing fragment: {frag}")

# --- shard 10/64, t=5 (producer shard10-64.log) ---
text10 = open("shard10.log").read()
for frag in [
    "graphs=3218760 bridged=49691 ham=3161601 nonham=57159 "
    "nonham_bridgeless=7468",
    "elig=231292 elig_d>=6=11730",
    "surv=134230 surv_d>=6=4104",
    "d_hist_elig: d2=93080 d3=45994 d4=54505 d5=25983 d6=8360 "
    "d7=2617 d8=658 d9=91 d10=4",
    "d_hist_surv: d2=60120 d3=28896 d4=26454 d5=14656 d6=3265 "
    "d7=710 d8=123 d9=6",
    "maxpaths=640 maxcycles=1858",
    "marks_d6 total=108074736 valid=0 valid_a_ge11=0 fail "
    "C4=107993061 C8=81675 C16=0 C32=0 Smax=0 Smin=0",
]:
    if frag not in text10:
        fails.append(f"shard10 missing fragment: {frag}")

# arithmetic identities inside shard10
assert 3161601 + 57159 == 3218760
assert 57159 - 49691 == 7468
assert 60120 + 28896 + 26454 + 14656 + 3265 + 710 + 123 + 6 == 134230
assert 3265 + 710 + 123 + 6 == 4104
assert 4104 * 26334 == 108074736
assert 107993061 + 81675 == 108074736

# --- survivor records: producer stores the cubic graph, replay the core;
# records must agree in order, ports/d/paths/cycles, and differ exactly
# by the port edge ---
def load(p):
    return [line.split() for line in open(p)]

def edges(g):
    n = ord(g[0]) - 63
    bits = []
    for ch in g[1:]:
        v = ord(ch) - 63
        bits += [(v >> k) & 1 for k in range(5, -1, -1)]
    e, idx = set(), 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                e.add((i, j))
            idx += 1
    return e

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("producer_survivors", nargs="?", help="optional producer-format graph6 register")
args = parser.parse_args()
mine = load("surv10.txt")
if len(mine) != 4104:
    fails.append(f"surv counts mine={len(mine)}")
if args.producer_survivors:
    prod = load(args.producer_survivors)
    if len(prod) != 4104:
        fails.append(f"surv counts producer={len(prod)}")
    for i, (x, y) in enumerate(zip(mine, prod), 1):
        if len(x) < 3 or len(y) < 3 or x[1:] != y[1:]:
            fails.append(f"surv record fields differ at row {i}")
            break
        port = tuple(sorted((int(y[1]), int(y[2]))))
        producer_edges = edges(y[0])
        if port not in producer_edges or edges(x[0]) != producer_edges - {port}:
            fails.append(f"surv graphs do not differ by exactly the producer port edge at row {i}")
            break

if fails:
    print("VERIFY FAIL")
    for f in fails:
        print(" -", f)
    sys.exit(1)
message = "VERIFY PASS: archived t8/t7 backtest logs, shard10/64 counters, 4104 replica survivor records"
if args.producer_survivors:
    message += "; producer and replica records agree in order (cubic vs core = port edge)"
else:
    message += "; producer register not supplied"
print(message)
