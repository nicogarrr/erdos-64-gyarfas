#!/usr/bin/env bash
# Rebuild one exact t=5 shard from the public generator and this replica.
set -euo pipefail
base=$(cd -- "$(dirname -- "$0")" && pwd)
if (( $# > 1 )); then
    printf 'Usage: %s [producer-survivor-file]\n' "$0" >&2
    exit 2
fi
producer=
if (( $# == 1 )); then
    producer=$(realpath -- "$1")
    test -r "$producer"
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
curl -fLsS https://caagt.ugent.be/minibaum/minibaum5.c -o minibaum5.c
printf '%s  minibaum5.c\n' 6f501b1cf2a286a559d3cf022c5e5788b5f5eadcd5a0d69984ae268081447f84 | sha256sum -c -
"${CC:-cc}" -O3 minibaum5.c -o minibaum5
"${CC:-cc}" -O3 "$base/replay.c" -o replay
./replay --selftest
./minibaum5 24 3 g s m 10 64 2>shard10.gen.err \
  | ./replay --n=24 --surv-out=surv10.txt >shard10.log
cat shard10.gen.err shard10.log
cmp "$base/surv10.txt" surv10.txt
cmp <(grep -v '^time_wall=' "$base/shard10.log") <(grep -v '^time_wall=' shard10.log)
cp "$base"/{backtest18.log,backtest20.log} .
if [[ -n "$producer" ]]; then
    python3 "$base/verify.py" "$producer"
else
    python3 "$base/verify.py"
fi
printf '%s\n' 'PASS: fresh shard replica matches the checked-in survivor bytes and counters.'
