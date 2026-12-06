#!/usr/bin/env bash
# Reproducible end-to-end measurement of the real 381-bit BLS12-381 terminal
# pairing PLONK circuit (Filecoin `challenge_19` G2 anchors `[G2, tau_F * G2]`,
# bound to `nat-add-comm.ixon-proof` root claim `0x7276777b...7763`).
#
# Architecture (direct native-Fr 381-bit PLONK-SCS, `ix-aiur-scs-v1`):
#   - 5×80-bit (`4×80 + 64`) non-native BLS12-381 Fq arithmetic with 9-point
#     Toom-5 polynomial multiplication + CRT (`mod 2^560` + `mod r`),
#   - Fused Fp2/Fp6/Fp12 tower (zero intermediate Fq reductions; 6-gate
#     schoolbook Fp2),
#   - Full 381-bit G1 validation on A & B (canonical < q, canonical infinity,
#     y^2 = x^3 + 4, Bowe 2019/814 prime-order subgroup check `[x^2]P = -psi(P)`),
#   - Hardcoded normalized Filecoin G2 Miller lines + single 63-step Miller
#     loop merged with `conj(d)^{|x|}` + Hilbert-90 Fp6*-scaled final exp check
#     `conj(f_raw * conj(d)^{|x|}) * d^q * s == 1`,
#   - Exact 330-byte BLAKE3-256 `terminalClaimBindingDigest` bound to two
#     128-bit LE public inputs `[binding_lo, binding_hi]` matching
#     `contracts/plonk/src/IxPlonkVerifier.sol`,
#   - Dual-table BSB22 LogUp range checks (`u16` + quadratic-pole tagged `u8`).
#
# Replaces Tier-1's 7×55-bit Goldilocks-limb `PairingPure.lean -> ixcc-aiur ->
# plonk_export` expansion, which blew up to 4,420,747,768 SCS wires (> 2^32)
# and exceeded BLS12-381 Fr's 2^32 2-adic domain and Filecoin `challenge_19`'s
# 2^28 - 2 SRS cap.
#
# SRS PROVENANCE DISCLOSURE:
#   `native_plonk_prove --bls12-381-terminal` uses local deterministic
#   `Srs::<Bls12381>::unsafe_dev_setup` (known trapdoor DEV SRS, NOT the 72 GiB
#   Filecoin `challenge_19` ceremony file). The exported Solidity contract is
#   named `PlonkVerifier_DEV_INSECURE_DO_NOT_DEPLOY` — do NOT deploy it.
#   Filecoin `challenge_19` Cheon q-SDH security disclosure: maximal divisor
#   `D = 2^6 * 3 * 11 * 125527 = 265,113,024` yields **113.44 bits** effective
#   security (`FILECOIN_PUBLIC_MAX_DEGREE = 2^28 - 2 = 268,435,454`).
#
# Measured results (2026-11-30, 64-vCPU Xeon 6975P-C / 495 GiB RAM, release
# `--features parallel`, Foundry Prague EIP-2537):
#   - SCS wires:            2,060,096  (2,146x reduction vs 4,420,747,768)
#   - PLONK gates:          1,777,510  (pre_gates=941,361; commits=300,647)
#   - Min PLONK rows:       2,078,161  -> domain = 2^21 (2,097,152)
#   - Filecoin SRS margin:  128.0x below 2^28 - 2 (64.0x below 2^27 max trace)
#   - Build SCS / witness:  353.94 ms / 154.47 ms
#   - DEV SRS (2^22 G1):    10.28 s
#   - PLONK setup:          13.19 s
#   - PLONK prove (CPU):    29.64 s  (peak RSS 5.27 GiB across full pipeline)
#   - Rust verify (native): 5.16 ms  (749 B IXNPPR01 proof)
#   - Rust verify (Sol):    4.87 ms  (1,184 B MarshalSolidity proof)
#   - Foundry EIP-2537 gas: 366,561 raw Verify / 371,012 IxPlonkVerifier external
#                           call gas (1,184 B proof / 1,284 B ABI calldata)
#   - Negative controls:    7/7 Rust + 10/10 unit + all Foundry tamper/torsion rejected.
#
# Usage:
#   REPO=/path/to/repo OUT=/tmp/bls12381-measure [CARGO_TARGET_DIR=...] \
#     [FORGE=/path/to/forge] ./scripts/bls12_381_terminal_measure.sh
set -euo pipefail

REPO=${REPO:-"$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"}
OUT=${OUT:-/tmp/ix-bls12381-terminal-measure}
CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-"$REPO/target"}
FORGE=${FORGE:-"$(command -v forge || echo "$HOME/.foundry/bin/forge")"}
export CARGO_TARGET_DIR

mkdir -p "$OUT"
cd "$REPO"

echo "== 1. Build native_plonk_prove (--release --features parallel)"
cargo build --release -p ix-proof-compression --example native_plonk_prove --features parallel

NPP="$CARGO_TARGET_DIR/release/examples/native_plonk_prove"
echo "== 2. Real 381-bit BLS12-381 terminal pairing PLONK prove + verify + Solidity export (DEV SRS)"
/usr/bin/time -v "$NPP" --bls12-381-terminal --out "$OUT"

echo "== 3. Measurement summary ($OUT/summary.json)"
cat "$OUT/summary.json"

if [ -x "$FORGE" ]; then
  echo "== 4. Foundry Prague EIP-2537 on-chain verification & gas check"
  "$FORGE" test --root "$REPO/contracts/plonk" --match-contract IxBls12381TerminalPairingTest -vv
else
  echo "== 4. Skipping Foundry check (forge not found at $FORGE)"
fi
