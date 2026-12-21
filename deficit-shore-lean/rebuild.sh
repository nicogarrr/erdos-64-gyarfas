#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
lean=$(command -v "${LEAN:-lean}")
(cd "$here" && sha256sum -c SHA256SUMS)
case "$($lean --version)" in
  'Lean (version 4.12.0,'*) ;;
  *) printf '%s\n' 'Expected Lean 4.12.0' >&2; exit 1 ;;
esac
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
cp "$here/"*.lean "$stage/"
cd "$stage"
export LEAN_PATH="$stage"
for src in Erdos64Small Erdos64Subdivision Erdos64Fusion Erdos64FusionPieces \
  Erdos64OneVertexUnion Erdos64ThreePortGlue Erdos64ThreeEdgeCut \
  Erdos64DeficitAccounting Erdos64DeficitDegrees Erdos64OneDefect \
  Erdos64TwoDeficit Erdos64DeficitShore Erdos64DeficitShoreAuditExact; do
  printf '\n--- %s ---\n' "$src"
  "$lean" -o "$src.olean" "$src.lean"
done
