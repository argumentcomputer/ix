#!/usr/bin/env bash
# Wrapper delegating to `scripts/bls12_381_terminal_measure.sh` for the direct
# native-Fr 381-bit BLS12-381 terminal pairing PLONK circuit (`domain = 2^21`,
# `2,060,096` wires, `1,777,510` gates, `29.64 s` CPU prove, `371,012` Prague
# EIP-2537 external-call gas; local DEV SRS, Filecoin `challenge_19` Cheon
# `113.44 b` security disclosure).
#
# Set `LEGACY_AIUR_7X55=1` to preserve notes on the superseded Tier-1 `7×55`-bit
# `PairingPure.lean -> ixcc-aiur -> plonk_export` path (which expanded to
# 4,420,747,768 SCS wires > 2^32 and could not fit BLS12-381 Fr or Filecoin SRS).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO=${REPO:-"$(cd "$SCRIPT_DIR/../../.." && pwd)"}
exec "$REPO/scripts/bls12_381_terminal_measure.sh" "$@"
