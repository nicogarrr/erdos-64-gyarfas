#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
lean_bin=${LEAN_BIN:-lean}
modules='Erdos64Small Erdos64Subdivision Erdos64TutteCoxeter Erdos64Cover'

cp "$here/lean-toolchain" "$work"
for mod in $modules; do
    cp "$here/$mod.lean" "$work"
done
cd "$work"
export LEAN_PATH="$work"
version=$("$lean_bin" --version)
case "$version" in
    'Lean (version 4.12.0,'*) printf '%s\n' "$version" ;;
    *) printf 'Expected Lean 4.12.0, got: %s\n' "$version" >&2; exit 1 ;;
esac
for mod in $modules; do
    printf 'Checking %s.lean\n' "$mod"
    "$lean_bin" -o "$mod.olean" "$mod.lean"
done
