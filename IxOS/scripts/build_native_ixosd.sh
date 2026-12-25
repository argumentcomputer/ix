#!/usr/bin/env bash
set -euo pipefail

# Build self-hosted `IxOS/.lake/build/bin/ixosd-native` with ZERO Lean C runtime!
#
# Pipeline:
#   IxOS.NativeMonitor.{nativeMonitorInit,nativeMonitorStep} + IxCC.Nat.Proof.LibEqns
#     -> `ix compile --no-build --equations` -> `IxOS/.lake/build/native/monitor.ixe`
#     -> `ixcc compile --ixos-slab --replay-only` -> `monitor_core.o` (sole undef: `ixos_slab_alloc`)
#     -> link with `native_daemon.o`, `tender_core.o` (`-DIXOS_TENDER_NO_LEAN`),
#        `blake3_mini.o`, `trampoline.o` via plain `cc -pthread`
#     -> fail-closed `ldd` check asserting zero Lean / mimalloc / GMP / libuv / libstdc++ deps.
#
# Usage:
#   IxOS/scripts/build_native_ixosd.sh [--force]

FORCE=0
for arg in "$@"; do
    case "$arg" in
        --force) FORCE=1 ;;
        -h|--help)
            echo "Usage: $0 [--force]"
            exit 0
            ;;
        *)
            echo "error: unknown option '$arg'" >&2
            exit 2
            ;;
    esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IXOS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$IXOS_DIR/.." && pwd)"
IXCC_DIR="$REPO_ROOT/IxCC"

IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IXCC_BIN="$IXCC_DIR/.lake/build/bin/ixcc"
NATIVE_MON_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/NativeMonitor.olean"
LIB_EQNS_OLEAN="$IXCC_DIR/.lake/build/lib/lean/IxCC/Nat/Proof/LibEqns.olean"

BUILD="$IXOS_DIR/.lake/build/native"
OUT_DIR="$IXOS_DIR/.lake/build/bin"
OUT_BIN="$OUT_DIR/ixosd-native"

# 1. Verify required build tools & compiled Lean modules.
if [[ ! -x "$IX_BIN" ]]; then
    echo "error: missing $IX_BIN (run 'lake build ix' from repository root)" >&2
    exit 1
fi
if [[ ! -x "$IXCC_BIN" ]]; then
    echo "error: missing $IXCC_BIN (run 'lake -d IxCC build ixcc')" >&2
    exit 1
fi
if [[ ! -f "$NATIVE_MON_OLEAN" ]]; then
    echo "error: missing $NATIVE_MON_OLEAN (run 'lake -d IxOS build' first)" >&2
    exit 1
fi
if [[ ! -f "$LIB_EQNS_OLEAN" ]]; then
    echo "=== Building missing IxCC.Nat.Proof.LibEqns ==="
    (cd "$IXCC_DIR" && lake build IxCC.Nat.Proof.LibEqns)
fi

mkdir -p "$BUILD" "$OUT_DIR"

# 2. Decide whether `monitor_core.o` needs to be regenerated from Lean -> Ixon -> IxCC.
NEED_IXCC="$FORCE"
if [[ ! -f "$BUILD/monitor_core.o" ]]; then
    NEED_IXCC=1
elif [[ "$NATIVE_MON_OLEAN" -nt "$BUILD/monitor_core.o" || \
        "$LIB_EQNS_OLEAN" -nt "$BUILD/monitor_core.o" || \
        "$IXCC_BIN" -nt "$BUILD/monitor_core.o" ]]; then
    NEED_IXCC=1
else
    while IFS= read -r -d '' olean; do
        if [[ "$olean" -nt "$BUILD/monitor_core.o" ]]; then
            NEED_IXCC=1
            break
        fi
    done < <(find "$IXOS_DIR/.lake/build/lib/lean/IxOS" -maxdepth 2 -name '*.olean' -print0)
fi

if [[ "$NEED_IXCC" -eq 1 ]]; then
    echo "=== 1. Compiling IxOS.NativeMonitor -> Ixon ($BUILD/monitor.ixe) ==="
    cat > "$BUILD/BuildMonitor.lean" <<'EOF'
import IxOS.NativeMonitor
import IxCC.Nat.Proof.LibEqns
EOF

    NAT_OPS=(
        add sub mul div mod pow beq ble blt land lor xor shiftLeft shiftRight pred
    )
    CONST_LIST=(
        IxOS.NativeMonitor.nativeMonitorInit
        IxOS.NativeMonitor.nativeMonitorStep
    )
    for op in "${NAT_OPS[@]}"; do
        CONST_LIST+=("IxCC.NatEntry.${op}" "IxCC.NatEntry.${op}_eqn")
    done
    CONST_LIST+=(
        IxCC.NatRep.toLimbs_zero_eqn
        IxCC.NatRep.toLimbs_succ_eqn
        IxCC.NatRep.ofLimbs_nil_eqn
        IxCC.NatRep.ofLimbs_cons_eqn
    )
    CONSTS="$(IFS=,; echo "${CONST_LIST[*]}")"

    BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
    IXCC_LP="$(cd "$IXCC_DIR" && lake env printenv LEAN_PATH)"
    IXOS_LP="$IXOS_DIR/.lake/build/lib/lean"
    MERGED_LP="${IXOS_LP}:${IXCC_LP}:${BASE_LP}"

    (cd "$REPO_ROOT" && lake env env "LEAN_PATH=$MERGED_LP" "$IX_BIN" compile --no-build \
        --consts "$CONSTS" \
        --equations \
        --out "$BUILD/monitor.ixe" \
        "$BUILD/BuildMonitor.lean")

    echo "=== 2. Compiling monitor.ixe -> monitor_core.o via IxCC (--ixos-slab --replay-only) ==="
    "$IXCC_BIN" compile --ixos-slab --replay-only \
        --workers "$(nproc)" \
        --max-total-bytes 100000000 \
        --max-records 200000 \
        --max-blobs 100000 \
        --max-record-bytes 1048576 \
        --root IxOS.NativeMonitor.nativeMonitorInit \
        --root IxOS.NativeMonitor.nativeMonitorStep \
        "$BUILD/monitor.ixe" \
        -o "$BUILD/monitor_core.o"
else
    echo "=== Reusing cached $BUILD/monitor_core.o (pass --force to recompile) ==="
fi

# 3. Assert `monitor_core.o` has ONLY `ixos_slab_alloc` as an undefined symbol.
UNDEFS="$(nm -u "$BUILD/monitor_core.o" | awk '{print $2}' | sort -u)"
if [[ "$UNDEFS" != "ixos_slab_alloc" ]]; then
    echo "FAIL: expected monitor_core.o undefined symbols to be ONLY 'ixos_slab_alloc', got:" >&2
    printf '%s\n' "$UNDEFS" >&2
    exit 1
fi
echo "Verified monitor_core.o undefined symbols: ixos_slab_alloc (sole extern)"

# 4. Compile zero-Lean C11 + x86-64 GAS objects.
echo "=== 3. Compiling C11/ASM runtime objects (ZERO Lean runtime) ==="
cc -DIXOS_TENDER_NO_LEAN -O2 -fPIC -Wall -Wextra -Werror -pthread \
    -I"$IXOS_DIR/tender" -c "$IXOS_DIR/tender/tender.c" -o "$BUILD/tender_core.o"
cc -O2 -fPIC -Wall -Wextra -Werror -pthread \
    -I"$IXOS_DIR/tender" -c "$IXOS_DIR/tender/native_daemon.c" -o "$BUILD/native_daemon.o"
cc -O2 -fPIC -Wall -Wextra -Werror \
    -c "$IXOS_DIR/tender/blake3_mini.c" -o "$BUILD/blake3_mini.o"
cc -fPIC \
    -c "$IXOS_DIR/tender/trampoline.S" -o "$BUILD/trampoline.o"

# 5. Link standalone `ixosd-native` binary with plain `cc -pthread`.
echo "=== 4. Linking $OUT_BIN ==="
cc -pthread \
    "$BUILD/native_daemon.o" \
    "$BUILD/monitor_core.o" \
    "$BUILD/tender_core.o" \
    "$BUILD/blake3_mini.o" \
    "$BUILD/trampoline.o" \
    -o "$OUT_BIN"

# 6. Fail-closed dynamic linkage check (ZERO Lean / mimalloc / GMP / libuv / libstdc++!).
echo "=== 5. Verifying zero Lean runtime dependencies (ldd) ==="
LDD_OUT="$(ldd "$OUT_BIN")"
LDD_SANITIZED="$(printf '%s\n' "$LDD_OUT" | sed -E 's|/nix/store/[a-z0-9]{32}-|/nix/store/HASH-|g')"
if printf '%s\n' "$LDD_SANITIZED" | grep -iEq 'lean|mimalloc|gmp|libuv|[^a-zA-Z0-9]uv[^a-zA-Z0-9]|stdc\+\+'; then
    echo "FAIL: $OUT_BIN links forbidden runtime libraries!" >&2
    printf '%s\n' "$LDD_OUT" >&2
    rm -f "$OUT_BIN"
    exit 1
fi

BIN_BYTES="$(stat -c%s "$OUT_BIN")"
BIN_HUMAN="$(du -h "$OUT_BIN" | awk '{print $1}')"
echo "Built $OUT_BIN (${BIN_BYTES} bytes / ${BIN_HUMAN})"
printf '%s\n' "$LDD_OUT"
