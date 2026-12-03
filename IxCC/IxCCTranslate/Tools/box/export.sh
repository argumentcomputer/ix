#!/bin/bash
# export.sh [tag]: build IxCCAiur.IxVM.PureVerify and root `ix`, then export the named closure
# (`$IXE`) and `ix/compile-equations/2` sidecar (`$EQ`) for `$ROOT` with word equations enabled.
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
DIR="$(cd "$(dirname "$0")" && pwd)"
source "$DIR/_run.sh"

W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
R="${R:-$W/ix}"
E="${E:-$W/out}"
IXE="${IXE:-$E/pureVerify.ixe}"
EQ="${EQ:-$E/pureVerify.eq.json}"
ROOT="${ROOT:-IxCCAiur.IxVM.verify}"
ROOT_MOD="${ROOT_MOD:-IxCCAiur.IxVM.PureVerify}"
STUB="$E/ExportRoot.lean"
tag="${1:-export}"

mkdir -p "$W/logs" "$E"
cd "$R" || exit 1
T0=$(date +%s)
run_capped lake -d IxCCAiur build "$ROOT_MOD" > "$W/logs/$tag.out" 2>&1
rc_mod=$?
if [ "$rc_mod" != 0 ]; then
  echo "rc=mod-failed($rc_mod) secs=$(( $(date +%s)-T0 ))" > "$W/logs/$tag.done"
  exit 1
fi
run_capped lake build ix >> "$W/logs/$tag.out" 2>&1
rc_ix=$?
if [ "$rc_ix" != 0 ]; then
  echo "rc=ix-failed($rc_ix) secs=$(( $(date +%s)-T0 ))" > "$W/logs/$tag.done"
  exit 1
fi
# Load the prebuilt `$ROOT_MOD.olean` verbatim via a 1-line import stub so `.match_N` and
# `_sparseCasesOn_N` constant names match `All.lean`'s `import $ROOT_MOD` identically.
printf 'import %s\n' "$ROOT_MOD" > "$STUB"
run_capped env LEAN_PATH="$R/IxCCAiur/.lake/build/lib/lean:$R/IxCC/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" \
  lake exe ix compile --no-build "$STUB" \
    --consts "$ROOT" \
    --equations --word-equations \
    --out "$IXE" \
    --equations-out "$EQ" >> "$W/logs/$tag.out" 2>&1
rc=$?
echo "rc=$rc secs=$(( $(date +%s)-T0 )) ixe=$IXE eq=$EQ" > "$W/logs/$tag.done"
exit "$rc"
