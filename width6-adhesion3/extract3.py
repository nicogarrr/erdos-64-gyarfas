#!/usr/bin/env python3
'''Read Devine's unchanged certificate ZIP and project its three-contact rows.'''
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys
from zipfile import ZipFile

ZIP_DIGEST = '18e94db3b45eb1f70ea2daee09acd8183cdbb7ba5bbf020b5cdb07b6c9c1152f'
TABLE_DIGEST = '9a525d8f8574e9f9098c86f35821ded6ac7be18ac6d699c3ba699afd35c17a6c'


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def main(path):
    h = sha256()
    with path.open('rb') as src:
        for chunk in iter(lambda: src.read(1 << 20), b''):
            h.update(chunk)
    check(h.hexdigest() == ZIP_DIGEST, 'unexpected certificate ZIP SHA-256')
    h = sha256()
    rows = Counter()
    output = []
    row = 0
    with ZipFile(path) as z, z.open('sides.txt') as table:
        for line in table:
            h.update(line)
            if not line.strip() or line.startswith(b'#'):
                continue
            head, sep, tail = line.partition(b'|')
            count, *degrees = map(int, head.split())
            check(count >= 1 and len(degrees) == 5 and all(0 <= d <= 3 for d in degrees), f'bad header at {row}')
            active = [j + 1 for j, d in enumerate(degrees) if d]
            rows[len(active)] += 1
            if len(active) == 3:
                pairs = tuple(combinations(active, 2))
                mask_by_pair = {}
                check(sep, f'missing profile at {row}')
                for entry in tail.split(b'|'):
                    fields = entry.split()
                    if len(fields) != 3 or fields[1] != b'm0':
                        continue
                    pair = tuple(map(int, fields[0].split(b'-')))
                    check(pair in pairs and pair not in mask_by_pair and fields[2].startswith(b'L'), f'bad profile at {row}')
                    mask_by_pair[pair] = int(fields[2][1:])
                ordered = [mask_by_pair[p] for p in pairs]
                check(all(0 < v < (1 << 32) and v % 4 == 0 for v in ordered), f'bad length mask at {row}')
                output.append((row, count, *(degrees[j - 1] for j in active), *ordered))
            row += 1
    check(h.hexdigest() == TABLE_DIGEST, 'unexpected sides.txt SHA-256')
    check(rows == {3: 31, 4: 3567, 5: 436305} and row == 439903 and max(x[1] for x in output) == 15, 'unexpected table coverage')
    for record in output:
        print(*record)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: python3 extract3.py PATH_TO_DEVINE_CERTIFICATE_ZIP')
    main(Path(sys.argv[1]))
