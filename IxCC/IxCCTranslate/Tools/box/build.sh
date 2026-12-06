#!/bin/bash
# build.sh <tag> <lake args...>: one lake invocation, capped, optionally detached by launch.sh.
# LAKE_DIR selects the package directory (default IxCC).
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
DIR="$(cd "$(dirname "$0")" && pwd)"
source "$DIR/_run.sh"

W="${W:-$HOME/runs/ixvm-con-cd3-w105b}"
R="${R:-$W/ix}"
tag="$1"; shift
mkdir -p "$W/logs"
cd "$R" || exit 1
T0=$(date +%s)
run_capped lake -d "${LAKE_DIR:-IxCC}" "$@" > "$W/logs/$tag.out" 2>&1
rc=$?
echo "rc=$rc secs=$(( $(date +%s)-T0 ))" > "$W/logs/$tag.done"
exit "$rc"
