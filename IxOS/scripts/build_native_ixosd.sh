#!/usr/bin/env bash
set -euo pipefail

# Build self-hosted 100% static zero-libc `IxOS/.lake/build/bin/ixosd-native`!
#
# Pipeline:
#   IxOS.NativeMonitor.{nativeMonitorInit,nativeMonitorStep} + IxCC.Nat.Proof.LibEqns
#     -> `ix compile --no-build --equations` -> `IxOS/.lake/build/native/monitor.ixe`
#     -> `ixcc compile --ixos-slab --replay-only` -> `monitor_core.o` (sole undef: `ixos_slab_alloc`)
#     -> freestanding `-nostdinc -ffreestanding -DIXOS_NOLIBC` build of `start_x86_64.S`,
#        `nolibc_pthread.c`, `nolibc_libc.c`, `tender.c`, `native_daemon.c`, `blake3_mini.c`,
#        `ed25519_mini.c`, `trampoline.S` linked via `cc -static -nostdlib -no-pie`
#     -> fail-closed `readelf -l` + `ldd` check asserting ZERO `INTERP`/`DYNAMIC`,
#        ZERO `libc.so.6`, ZERO `libpthread`, ZERO `ld.so`, and ZERO Lean runtime deps.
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
IX_COMPILE_ARGS=(compile)
if [[ ! -x "$IX_BIN" && -x "$REPO_ROOT/.lake/build/bin/ix-compile" ]]; then
    IX_BIN="$REPO_ROOT/.lake/build/bin/ix-compile"
    IX_COMPILE_ARGS=()
fi
IXCC_BIN="$IXCC_DIR/.lake/build/bin/ixcc"
NATIVE_MON_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/NativeMonitor.olean"
LIB_EQNS_OLEAN="$IXCC_DIR/.lake/build/lib/lean/IxCC/Nat/Proof/LibEqns.olean"

BUILD="$IXOS_DIR/.lake/build/native"
OUT_DIR="$IXOS_DIR/.lake/build/bin"
OUT_BIN="$OUT_DIR/ixosd-native"

# 1. Verify required build tools & compiled Lean modules.
if [[ ! -x "$IX_BIN" ]]; then
    echo "error: missing $IX_BIN (run 'lake build ix-compile' or 'lake build ix' from repository root)" >&2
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
    for dep_mod in Types Format Memory Ipc Scheduler Monitor NativeMonitor; do
        olean="$IXOS_DIR/.lake/build/lib/lean/IxOS/${dep_mod}.olean"
        if [[ ! -f "$olean" || "$olean" -nt "$BUILD/monitor_core.o" ]]; then
            NEED_IXCC=1
            break
        fi
    done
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

    (cd "$REPO_ROOT" && lake env env "LEAN_PATH=$MERGED_LP" "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
        --consts "$CONSTS" \
        --equations \
        --out "$BUILD/monitor.ixe" \
        "$BUILD/BuildMonitor.lean")

    echo "=== 2. Compiling monitor.ixe -> monitor_core.o via IxCC (--ixos-slab --replay-only --no-opt) ==="
    "$IXCC_BIN" compile --ixos-slab --replay-only --no-opt \
        --workers "$(nproc)" \
        --max-total-bytes 250000000 \
        --max-records 300000 \
        --max-blobs 150000 \
        --max-record-bytes 2097152 \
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

# 4. Compile zero-libc freestanding C11 + x86-64 GAS objects.
echo "=== 3. Compiling freestanding zero-libc C11/ASM runtime objects ==="
GCC_INC="$(cc -print-file-name=include)"
if [[ ! -d "$GCC_INC" ]]; then
    echo "FAIL: could not locate compiler freestanding include dir (got '$GCC_INC')" >&2
    exit 1
fi

NOLIBC_CFLAGS=(
    -nostdinc -isystem "$GCC_INC"
    -I"$IXOS_DIR/tender/nolibc/include"
    -I"$IXOS_DIR/tender/nolibc"
    -I"$IXOS_DIR/tender"
    -ffreestanding -fno-pie -fno-pic -fno-stack-protector -fno-builtin
    -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0
    -DIXOS_NOLIBC -DIXOS_TENDER_NO_LEAN
    -O2 -Wall -Wextra -Werror
)
if cc --version 2>&1 | grep -qi clang; then
    NOLIBC_CFLAGS+=(-Wno-unused-command-line-argument)
fi

cc -x assembler-with-cpp -DIXOS_NOLIBC \
    -c "$IXOS_DIR/tender/nolibc/start_x86_64.S" -o "$BUILD/start_x86_64.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/nolibc/nolibc_pthread.c" -o "$BUILD/nolibc_pthread.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/nolibc/nolibc_libc.c" -o "$BUILD/nolibc_libc.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/tender.c" -o "$BUILD/tender_core.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/native_daemon.c" -o "$BUILD/native_daemon.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/blake3_mini.c" -o "$BUILD/blake3_mini.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/ed25519_mini.c" -o "$BUILD/ed25519_mini.o"
cc -x assembler-with-cpp -DIXOS_NOLIBC \
    -c "$IXOS_DIR/tender/trampoline.S" -o "$BUILD/trampoline.o"

# 5. Link 100% static zero-libc `ixosd-native` binary (no libc, no libpthread, no crt, no ld.so).
echo "=== 4. Linking 100% static zero-libc $OUT_BIN ==="
cc -static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack \
    "$BUILD/start_x86_64.o" \
    "$BUILD/nolibc_pthread.o" \
    "$BUILD/nolibc_libc.o" \
    "$BUILD/native_daemon.o" \
    "$BUILD/monitor_core.o" \
    "$BUILD/tender_core.o" \
    "$BUILD/blake3_mini.o" \
    "$BUILD/ed25519_mini.o" \
    "$BUILD/trampoline.o" \
    -o "$OUT_BIN"

# 6. Fail-closed 100% static zero-libc verification (readelf -l + ldd).
echo "=== 5. Verifying 100% static zero-libc ELF (readelf -l + ldd) ==="
PHDRS="$(readelf -lW "$OUT_BIN")"
if printf '%s\n' "$PHDRS" | grep -Eq '^[[:space:]]*(INTERP|DYNAMIC)[[:space:]]'; then
    echo "FAIL: $OUT_BIN contains INTERP or DYNAMIC program headers (not 100% static)!" >&2
    printf '%s\n' "$PHDRS" >&2
    rm -f "$OUT_BIN"
    exit 1
fi

LDD_OUT="$(ldd "$OUT_BIN" 2>&1 || true)"
if ! printf '%s\n' "$LDD_OUT" | grep -Eqi 'not a dynamic executable|statically linked'; then
    echo "FAIL: expected ldd to report a static zero-libc executable, got:" >&2
    printf '%s\n' "$LDD_OUT" >&2
    rm -f "$OUT_BIN"
    exit 1
fi
if printf '%s\n' "$LDD_OUT" | grep -Eq '\.so([.0-9]|[^a-zA-Z0-9_]|$)'; then
    echo "FAIL: $OUT_BIN references a shared library (.so)!" >&2
    printf '%s\n' "$LDD_OUT" >&2
    rm -f "$OUT_BIN"
    exit 1
fi

BIN_BYTES="$(stat -c%s "$OUT_BIN")"
BIN_HUMAN="$(du -h "$OUT_BIN" | awk '{print $1}')"
echo "Built $OUT_BIN (${BIN_BYTES} bytes / ${BIN_HUMAN})"
if command -v file >/dev/null 2>&1; then
    file "$OUT_BIN"
fi
printf '%s\n' "$LDD_OUT"
