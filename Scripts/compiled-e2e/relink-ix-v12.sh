#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd /home/sam/repos/ix

if [[ -z "${LIBCLANG_PATH:-}" ]]; then
  exec nix develop --command bash "$0" "$@"
fi

E2E=/opt/dlami/nvme/ix-bench/e2e-compiled
OPTU="$E2E/stage3/optb-u5"
ART_PATH=${ART_PATH:-$E2E/ixvm-c/ixvm-c-317.ixa}
AGGR_PATH=${AGGR_PATH:-$E2E/aggr-v12-fixed/envelope.ixa}
HOP1_PATH=${HOP1_PATH:-$E2E/hop1-v5-vec2/hop.ixa}
PIN_PATH="${ART_PATH}.pin.json"

for f in \
  "$ART_PATH" "$PIN_PATH" "$AGGR_PATH" "$HOP1_PATH" \
  "$OPTU/hop2-pkg/hop.ixa" "$OPTU/hop3-pkg/hop.ixa" \
  "$OPTU/hop4-pkg/hop.ixa" "$OPTU/hop5-pkg/hop.ixa" \
  "$OPTU/hop6-pkg/hop.ixa" "$OPTU/hop7-pkg/hop.ixa"; do
  if [[ ! -f "$f" ]]; then
    echo "error: missing required artifact: $f" >&2
    exit 1
  fi
done

echo "=== Relinking ix (v12: Tier-1 ixvm-c-317 + Union-PGO aggr-v12-fixed + hop1-v5-vec2 + optb-u5 Hops 2..7) ==="
read -r ART_DIGEST PIN_DIGEST <<< "$(lake env lean --stdin << LEANEOF
import Ix.Address.Pure
#eval show IO Unit from do
  let a ← IO.FS.readBinFile "$ART_PATH"
  let p ← IO.FS.readBinFile "$PIN_PATH"
  IO.println s!"{Address.blake3Pure a} {Address.blake3Pure p}"
LEANEOF
)"
echo "IXVM_ART=$ART_PATH ($ART_DIGEST)"
echo "IXVM_PIN=$PIN_PATH ($PIN_DIGEST)"
echo "AGGR_ART=$AGGR_PATH"

export LD_LIBRARY_PATH="/opt/dlami/nvme/ix-bench/cuda-driver-libs:${LD_LIBRARY_PATH:-}"
export RUSTFLAGS="${RUSTFLAGS:--Ctarget-cpu=native}"
export IX_DEV_KEYS=1
export IX_CUDA=1
export IX_FORMAL_COMPILED_TRACE=1
export MULTI_STARK_CUDA_ARCHS=120
export IX_VERIFIER_ARTIFACT=/home/sam/repos/ix/.lake/aiur/stark-export-ca4085847b95e08b5b8c5de365bc482c7e09968acf7c322f9020c81669dfb663.ixa
export IX_AGGR_ARTIFACT=/home/sam/repos/ix/.lake/aiur/stark-export-01343828c86feaa3380c85ebebeba9f2f6954ffd822904cb774dedbc50e4b0cc.ixa
export IX_IXVM_COMPILED_ARTIFACT="$ART_PATH"
export IX_IXVM_COMPILED_PIN="$PIN_PATH"
export IX_IXVM_COMPILED_PIN_DIGEST="$PIN_DIGEST"
export IX_IXVM_COMPILED_DIGEST="$ART_DIGEST"
export IX_AGGR_COMPILED_ARTIFACT="$AGGR_PATH"
export IX_HOP1_ARTIFACT="$HOP1_PATH"
export IX_FIXED_HOP2_ARTIFACT="$OPTU/hop2-pkg/hop.ixa"
export IX_FIXED_HOP3_ARTIFACT="$OPTU/hop3-pkg/hop.ixa"
export IX_FIXED_HOP4_ARTIFACT="$OPTU/hop4-pkg/hop.ixa"
export IX_FIXED_HOP5_ARTIFACT="$OPTU/hop5-pkg/hop.ixa"
export IX_FIXED_HOP6_ARTIFACT="$OPTU/hop6-pkg/hop.ixa"
unset IX_FIXED_HOP7_ARTIFACT
export IX_FIXED_HOP_FINAL_ARTIFACT="$OPTU/hop7-pkg/hop.ixa"

# Force Lake to invoke Cargo when external [patch] crate /home/sam/repos/CertiFRI changed
rm -f /home/sam/repos/ix/.lake/build/lib/libix_ffi_net.a \
      /home/sam/repos/ix/.lake/build/lib/libix_ffi_net.a.trace \
      /home/sam/repos/ix/target/ix-ffi/net/release/libix_ffi.a

/usr/bin/time -v lake build ix
