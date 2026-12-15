#!/usr/bin/env bash
# The shipped-link gate (Scripts/CheckIxvmFir.lean): link the pinned closure as the
# shipped IxVM-C artifact is built (the PGO profile and grouping options of
# .github/actions/ensure-ixvm-c), evaluate the pinned theorem's hypotheses on that
# link, check the package against tools/ixvm-c.pin.json and tools/formal-aiur.keys,
# then kernel-check the linked binding bodies against CheckIxvmFir.lean.in.
# Build ix, ixcc-aiur and IxCCAiur.IxVM.Schedule first. The native checker
# also needs IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck,
# IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate (the gate's checks and verdict) and
# IxCCAiur.Compression.Refine.EndToEnd.StreamBindings.
set -euo pipefail
usage() {
  echo "usage: $0 [--package IXVM-C.ixa] [CLOSURE.ixe EQUATIONS.json]" >&2
  echo "  --package defaults to \$IX_IXVM_COMPILED_ARTIFACT" >&2
  exit 2
}
package=${IX_IXVM_COMPILED_ARTIFACT:-}
if (( $# >= 1 )) && [[ $1 == --package ]]; then
  (( $# >= 2 )) || usage
  package=$2
  shift 2
fi
if (( $# != 0 && $# != 2 )); then
  usage
fi
if [[ -z $package ]]; then
  echo "error: no IxVM-C package (pass --package or set IX_IXVM_COMPILED_ARTIFACT)" >&2
  exit 2
fi
package=$(realpath -e "$package")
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
# Link the checkers and their FIR templates, which are outside the production
# driver. A module already in the driver response file needs no second copy.
ir=.lake/build/ir/IxCCAiur
support=()
add_module() {
  local mod=$1
  if ! grep -Fq "/IxCCAiur/$mod.c.o.export" "$work/link.rsp"; then
    if [[ ! -f "$ir/$mod.c" ]]; then
      echo "missing $ir/$mod.c, build IxCCAiur.${mod//\//.} first" >&2
      exit 1
    fi
    support+=("$ir/$mod.c")
  fi
}
add_module ScalarGuard
for mod in StreamSlotCheck StreamSlice StreamStrings StreamUtf8 StreamScalarCheck \
  StreamWrites StreamWriterCalls StreamSliceCalls StreamTagBase StreamTagCalls \
  StreamTagWord StreamAddrCalls StreamTagEight StreamTagWide StreamCodec \
  StreamCodecCheck StreamBitVecCheck StreamBytes StreamByteCheck StreamWriterCheck \
  StreamHashCallerCheck StreamBlake StreamBlakeStack StreamBlakeWord StreamBlakeBlock \
  StreamBlakeLoop StreamBlakeRound StreamBlakeCompress StreamHashWords StreamHashChecks \
  StreamIntCalls StreamIntMore StreamIntDivision StreamIntCheck StreamSliceCheck \
  StreamTagCheck StreamCodecs StreamStringCheck StreamLinkedCheck ShippedLinkGate; do
  add_module "Compression/Refine/EndToEnd/$mod"
done
lake env lean -R .. -DwarningAsError=true -c "$work/dump.c" ../Scripts/CheckIxvmFir.lean
lake env leanc -O1 -o "$work/dump" "$work/dump.c" "${support[@]}" "@$work/link.rsp"
"$work/dump" "$closure" "$equations" ../tools/ixvm-c.pin.json \
  ../Scripts/CheckIxvmFir.lean.in "$work/Verify.lean" \
  ../tools/ixvm-c-pgo.json ../tools/ixvm-c.certified-bindings.json "$package" \
  ../tools/formal-aiur.keys
lake env lean -DwarningAsError=true "$work/Verify.lean"
echo "Linked FIR body checks passed"
