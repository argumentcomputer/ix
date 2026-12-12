#!/usr/bin/env bash
# Prerequisites: build ix, ixcc-aiur, IxCCAiur.IxVM.Schedule and
# IxCCAiur.Compression.Refine.EndToEnd.StreamBindings.
set -euo pipefail
if (( $# != 0 && $# != 2 )); then
  echo "usage: $0 [CLOSURE.ixe EQUATIONS.json]" >&2
  exit 2
fi
if (( $# == 2 )); then
  closure=$(realpath -e "$1")
  equations=$(realpath -e "$2")
fi
cd "$(dirname "$0")/../IxCCAiur"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if (( $# == 0 )); then
  closure=$work/verify.ixe
  equations=$work/verify.eq.json
  echo 'import IxCCAiur.IxVM.Schedule' >"$work/ExportRoot.lean"
  lake env ../.lake/build/bin/ix compile --no-build "$work/ExportRoot.lean" \
    --consts IxCCAiur.IxVM.verify --equations --word-equations \
    --out "$closure" --equations-out "$equations"
fi

# Use the existing driver objects with the diagnostic entry point.
rsp=.lake/build/bin/ixcc-aiur.rsp
grep -q '/IxCCAiur/Main.c.o.export"$' < <(head -1 "$rsp")
tail -n +2 "$rsp" >"$work/link.rsp"
lake env lean -R .. -DwarningAsError=true -c "$work/dump.c" ../Scripts/CheckIxvmFir.lean
lake env leanc -O2 -o "$work/dump" "$work/dump.c" "@$work/link.rsp"
"$work/dump" "$closure" "$equations" ../tools/ixvm-c.pin.json \
  ../Scripts/CheckIxvmFir.lean.in "$work/Verify.lean"
lake env lean -DwarningAsError=true "$work/Verify.lean"
echo "Linked FIR body checks passed"
