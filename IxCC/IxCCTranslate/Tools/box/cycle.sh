#!/bin/bash
# cycle.sh <tag> [data]: the whole-closure cycle. With "data": export the PureVerify closure if
# absent, rebuild the tools, re-dump the closure from the driver's source program and regenerate
# the data modules + census tables. Then regenerate the driver files and run the generator over
# every reachable function, RootUse.lean (CD3RootAgreement), and ixvm-translate-check-all.
DIR="$(cd "$(dirname "$0")" && pwd)"
W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
R="${R:-$W/ix}"
E="${E:-$W/out}"
IXE="${IXE:-$E/pureVerify.ixe}"
EQ="${EQ:-$E/pureVerify.eq.json}"
tag="$1"
C="$R/IxCC/IxCCTranslate/Closure"

mkdir -p "$W/logs" "$W/data" "$W/census" "$E"
cd "$W" || exit 1
if [ "${2:-}" = data ]; then
  if [ "${REEXPORT:-0}" = 1 ] || [ ! -f "$IXE" ] || [ ! -f "$EQ" ]; then
    bash "$DIR/export.sh" "$tag.export" || true
    grep -q "rc=0" "$W/logs/$tag.export.done" || { echo "rc=export-failed pass=0" > "$W/logs/$tag.done"; exit 1; }
  fi
  LAKE_DIR=IxCCAiur bash "$DIR/build.sh" "$tag.tools" build ixvm-translate ixvm-translate-check || true
  grep -q "rc=0" "$W/logs/$tag.tools.done" || { echo "rc=tools-failed pass=0" > "$W/logs/$tag.done"; exit 1; }
  mkdir -p "$C"
  bash "$DIR/dump.sh" "$tag.dump" ixvm-translate --all --out "$C/Data.lean" --parts 12 \
    --module IxCCTranslate.Closure.Data --ns IxccAll \
    --order "$W/data/order.tsv" --strs "$W/data/strs.tsv" --census "$W/census" || true
  grep -q "rc=0" "$W/logs/$tag.dump.done" || { echo "rc=dump-failed pass=0" > "$W/logs/$tag.done"; exit 1; }
fi
bash "$DIR/mkall.sh" "${HB:-1000000}" > /dev/null
bash "$DIR/runall.sh" "$tag"
rc=$?
python3 "$DIR/classify.py" "$W/logs/$tag.out" 90 4 > "$W/logs/$tag.classes" 2>&1 || true
exit "$rc"
