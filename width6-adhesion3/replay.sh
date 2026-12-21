#!/bin/sh
set -eu
if [ "$#" -gt 1 ]; then
    printf '%s\n' 'Usage: sh replay.sh [path/to/pinned/Devine-certificate.zip]' >&2
    exit 2
fi
if [ "$#" -eq 1 ]; then
    case "$1" in /*) archive=$1 ;; *) archive=$PWD/$1 ;; esac
fi
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
if [ -z "${archive:-}" ]; then
    archive="$tmp/devine.zip"
    curl --fail --location --silent --show-error --output "$archive" \
      https://raw.githubusercontent.com/MichaelDevine/mathematics/6e6b06456f123b2779cfce5838bc222d5cf21a57/erdos-gyarfas-treewidth/erdos-gyarfas-treewidth-five-certificate.zip
fi
python3 extract3.py "$archive" > "$tmp/base.tsv"
cmp base.tsv "$tmp/base.tsv"
python3 geometry.py > "$tmp/geometry.txt"
cmp geometry.txt "$tmp/geometry.txt"
g++ -std=c++20 -O3 -Wall -Wextra audit4.cpp -o "$tmp/audit4"
"$tmp/audit4" "$tmp/base.tsv" > "$tmp/audit4.txt"
cmp audit4.txt "$tmp/audit4.txt"
g++ -std=c++20 -O3 -Wall -Wextra fano.cpp -o "$tmp/fano"
for x in 6 7; do
    if [ "$x" = 6 ]; then word=six; else word=seven; fi
    "$tmp/fano" "$tmp/base.tsv" "$x" raw > "$tmp/$word-all.txt"
    cmp "$word-all.txt" "$tmp/$word-all.txt"
done
cat "$tmp/geometry.txt" "$tmp/audit4.txt"
