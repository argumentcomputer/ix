#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

E2E=/opt/dlami/nvme/ix-bench/e2e-compiled
unset MULTI_STARK_LDE_STORAGE AIUR_HOST_WORKSPACE_BYTES AIUR_TRACE_SHARD_MAX_CELLS IX_DISCHARGE_MAX_CELLS IX_WRAP_MAX_CELLS IX_FAST_DEMAND

# Clean 2.0B default (avoids 1.56B internal-join shard cascade) + CertiFRI OOM->None fallback
# + -Ctarget-cpu=native + QueryTable L1 hot_cache + auto-loaded self-adm sidecar.
ART_PATH="$E2E/ixvm-c/ixvm-c-v13.ixa" \
AGGR_PATH="$E2E/aggr-v15c/envelope.ixa" \
MAX_RAM=210 \
IX_ADMISSION_BUFFER_RATIO=1.0 \
IX_MAX_ROOT_WRAPS=1 \
MULTI_STARK_RECOMPUTE_TREE_BYTES=4294967296 \
STAGE3_RECOMPUTE_TREE_BYTES=4294967296 \
BUNDLE_DIR="$E2E/stage3/optb-u5/bundle-u5" \
OUTER_KEYS="$E2E/stage3/optb-u5/outer-keys-u5" \
bash "$E2E/run-e2e-v4.sh" \
  mathlib-v15c-s20 \
  /opt/dlami/nvme/ix-bench/mathlib.ixe \
  "$E2E/shards/mathlib-f52-s20-v12.ixes"
