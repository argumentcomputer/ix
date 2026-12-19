#!/usr/bin/env bash
# The measured session of the peer comparison (README.md, "Running"). Start it
# only when the host is otherwise idle: it holds ${HEAVY_LOCK:-/tmp/ix-bench-heavy.lock}
# exclusively (the lock benchmark sessions take; builds take it shared), pins every
# measured process to CPU, and gates each block on the machine being quiet.
#
#   IxCC/benchmarks/comparisons/run.sh OUT [CPU] [BLOCKS] [ENTRY_BLOCKS]
#
# OUT is a directory `bench-peers build` and `check --bench` have prepared.
# The defaults: CPU 2, 10 process blocks, 20 entry blocks.
set -euo pipefail

OUT=$(realpath "${1:?usage: run.sh OUT [CPU] [BLOCKS] [ENTRY_BLOCKS]}")
CPU=${2:-2}
BLOCKS=${3:-10}
ENTRY_BLOCKS=${4:-20}
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT=$(git -C "$SCRIPT_DIR" rev-parse --show-toplevel 2>/dev/null || (cd "$SCRIPT_DIR/../../.." && pwd))
LOCK=${HEAVY_LOCK:-/tmp/ix-bench-heavy.lock}
[ -f "$OUT/build.json" ] && [ -f "$OUT/check.json" ] || {
  echo "run.sh: $OUT has no build.json or check.json (run bench-peers build and check --bench first)" >&2
  exit 2
}

cd "$ROOT"
exec flock -x "$LOCK" nix develop --command nix-shell IxCC/benchmarks/comparisons/shell.nix --run "
  set -euo pipefail
  cd IxCC/benchmarks/runner
  B=./.lake/build/bin/bench-peers
  echo \"== session \$(date -Is) on CPU $CPU (siblings \$(cat /sys/devices/system/cpu/cpu$CPU/topology/thread_siblings_list))\"
  \$B calibrate '$OUT' --cpu $CPU
  \$B measure '$OUT' --profile process --cpu $CPU --blocks $BLOCKS --gate 2 --gate-wait 1800 --gate-attempts 5
  \$B measure '$OUT' --profile entry --cpu $CPU --blocks $ENTRY_BLOCKS --gate 2 --gate-wait 1800 --gate-attempts 5
  \$B report '$OUT'
  echo \"== done \$(date -Is)\"
"
