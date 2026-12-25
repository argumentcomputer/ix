#!/usr/bin/env bash
# Build and run the multi-threaded binary32 differential FP oracle sweep.
# Auto-detects libmpfr development headers via pkg-config / /usr/include/mpfr.h
# and falls back cleanly to IEEE-754 binary64 (-lm) reference when absent.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC="$SCRIPT_DIR/mpfr_f32_sweep.c"
CC="${CC:-gcc}"
USE_MPFR="${USE_MPFR:-auto}"

BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/ix-fp-sweep.XXXXXX")"
trap 'rm -rf "$BUILD_DIR"' EXIT
BIN="$BUILD_DIR/mpfr_f32_sweep"

MPFR_CFLAGS=()
MPFR_LIBS=()
BACKEND="binary64_fallback"

if [[ "$USE_MPFR" != "0" ]]; then
  if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists mpfr; then
    read -r -a MPFR_CFLAGS <<<"$(pkg-config --cflags mpfr)"
    read -r -a MPFR_LIBS <<<"$(pkg-config --libs mpfr)"
    MPFR_CFLAGS+=("-DHAVE_MPFR")
    BACKEND="mpfr_256"
  elif [[ -f /usr/include/mpfr.h ]]; then
    MPFR_CFLAGS+=("-DHAVE_MPFR")
    MPFR_LIBS+=("-lmpfr" "-lgmp")
    BACKEND="mpfr_256"
  elif [[ "$USE_MPFR" == "1" ]]; then
    echo "ERROR: USE_MPFR=1 requested, but mpfr.h / pkg-config mpfr not found" >&2
    exit 1
  else
    echo "INFO: mpfr.h dev headers not found; falling back to binary64_fallback (-lm)" >&2
  fi
fi

"$CC" -O2 -std=c11 -ffp-contract=off -fno-fast-math -Wall -Wextra -Werror \
  -pthread "${MPFR_CFLAGS[@]}" "$SRC" "${MPFR_LIBS[@]}" -lm -o "$BIN"

echo "INFO: built $BIN (backend=$BACKEND, cc=$CC)" >&2
exec "$BIN" "$@"
