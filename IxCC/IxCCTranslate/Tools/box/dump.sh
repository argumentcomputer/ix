#!/bin/bash
# dump.sh <tag> <tool> <args...>: run a translator data tool (translate-dump | ixvm-translate)
# on the exported closure `$IXE` + `$EQ` for `$ROOT`, capped, with a log and done-marker.
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
DIR="$(cd "$(dirname "$0")" && pwd)"
source "$DIR/_run.sh"

W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
R="${R:-$W/ix}"
E="${E:-$W/out}"
IXE="${IXE:-$E/pureVerify.ixe}"
EQ="${EQ:-$E/pureVerify.eq.json}"
ROOT="${ROOT:-IxCCAiur.IxVM.verify}"
tag="$1"; tool="$2"; shift 2
case "$tool" in
  translate-dump) BIN="IxCC/.lake/build/bin/translate-dump" ;;
  ixvm-translate) BIN="IxCCAiur/.lake/build/bin/ixvm-translate" ;;
  *) echo "unknown tool $tool"; exit 2 ;;
esac
mkdir -p "$W/logs"
cd "$R" || exit 1
T0=$(date +%s)
run_capped "$BIN" --ixe "$IXE" --equations "$EQ" --root "$ROOT" "$@" > "$W/logs/$tag.out" 2>&1
rc=$?
echo "rc=$rc secs=$(( $(date +%s)-T0 ))" > "$W/logs/$tag.done"
exit "$rc"
