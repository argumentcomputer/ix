#!/bin/bash
# runone.sh <tag> <file under ix/> [seconds]: elaborate one generated file, capped, stopped after
# <seconds> (default 590); log and done-marker.
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
DIR="$(cd "$(dirname "$0")" && pwd)"
source "$DIR/_run.sh"

W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
R="${R:-$W/ix}"
tag="$1"; f="$2"; lim="${3:-590}"
mkdir -p "$W/logs"
cd "$R" || exit 1
T0=$(date +%s)
timeout "$lim" bash -c 'source "$1"; shift; run_capped "$@"' _ "$DIR/_run.sh" \
  lake -d IxCCAiur env lean -DmaxHeartbeats=0 "$f" > "$W/logs/$tag.out" 2>&1
rc=$?
echo "rc=$rc secs=$(( $(date +%s)-T0 ))" > "$W/logs/$tag.done"
exit "$rc"
