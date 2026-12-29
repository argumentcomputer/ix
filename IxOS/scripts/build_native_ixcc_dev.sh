#!/usr/bin/env bash
set -euo pipefail

# Build 100% static, zero-libc, per-Ixon-definition content-cached development compiler
# `IxOS/.lake/build/bin/ixcc-dev`!
#
# Components linked into ONE static zero-libc ELF64 executable:
#   - `dev_unit.o`:     Pure-Ix `IxOS.DevCompiler.UnitCompile.devCompileUnitRun` compiled via
#                       `ixcc-native --no-opt` (0 undefined symbols, 0 NatLib!)
#   - `ixdev_rt_blob.h`: Auto-generated D20-clean pure-`.text` uniform dev runtime from `ixdev_rt.c`
#   - `ixcc_dev_cli.o`: Freestanding zero-libc parallel cache, fast mmap `.ixe` indexer,
#                       body-independent `CalleeSig` & `templateHash` extractor, and D20 linker
#   - `stage30.o`:      Prebuilt pure-Ix `StagePack` (`.o` -> `.ixsip`)
#   - `stage31.o`:      Prebuilt pure-Ix `StageExe`  (`.o` -> static seccomp Linux `ET_EXEC`)
#   - `nolibc/` + `blake3_mini.o` + `trampoline.o`
#
# Usage:
#   IxOS/scripts/build_native_ixcc_dev.sh [--force]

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

IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IXCC_NATIVE="$IXOS_DIR/.lake/build/bin/ixcc-native"
STAGE30_O="$IXOS_DIR/.lake/build/native/ixcc/stage30.o"
STAGE31_O="$IXOS_DIR/.lake/build/native/ixcc/stage31.o"

BUILD="$IXOS_DIR/.lake/build/native/ixcc-dev"
OUT_DIR="$IXOS_DIR/.lake/build/bin"
OUT_BIN="$OUT_DIR/ixcc-dev"

if [[ ! -x "$IX_BIN" ]]; then
    echo "error: missing $IX_BIN (run 'lake build ix' from repository root)" >&2
    exit 1
fi
if [[ ! -x "$IXCC_NATIVE" || ! -f "$STAGE30_O" || ! -f "$STAGE31_O" ]]; then
    echo "error: missing ixcc-native or stage30/31 objects (run IxOS/scripts/build_native_ixcc.sh first)" >&2
    exit 1
fi

mkdir -p "$BUILD" "$OUT_DIR"

verify_zero_undefs() {
    local obj="$1"
    local undefs
    undefs="$(nm -u "$obj" | awk '{print $2}' | sort -u)"
    if [[ -n "$undefs" ]]; then
        echo "FAIL: expected $obj to have ZERO undefined symbols, got:" >&2
        printf '%s\n' "$undefs" >&2
        exit 1
    fi
}

verify_static_elf() {
    local bin="$1"
    local phdrs ldd_out
    phdrs="$(readelf -lW "$bin")"
    if printf '%s\n' "$phdrs" | grep -Eq '^[[:space:]]*(INTERP|DYNAMIC)[[:space:]]'; then
        echo "FAIL: $bin contains INTERP or DYNAMIC program headers (not 100% static)!" >&2
        printf '%s\n' "$phdrs" >&2
        rm -f "$bin"
        exit 1
    fi
    ldd_out="$(ldd "$bin" 2>&1 || true)"
    if ! printf '%s\n' "$ldd_out" | grep -Eqi 'not a dynamic executable|statically linked'; then
        echo "FAIL: expected ldd to report a static zero-libc executable, got:" >&2
        printf '%s\n' "$ldd_out" >&2
        rm -f "$bin"
        exit 1
    fi
    if printf '%s\n' "$ldd_out" | grep -Eq '\.so([.0-9]|[^a-zA-Z0-9_]|$)'; then
        echo "FAIL: $bin references a shared library (.so)!" >&2
        printf '%s\n' "$ldd_out" >&2
        rm -f "$bin"
        exit 1
    fi
}

# 1. Build pure-Ix `IxOS.DevCompiler.*` modules (`--wfail`)
echo "=== 1. Building IxOS.DevCompiler.Proof (--wfail) ==="
(cd "$IXOS_DIR" && lake build --wfail IxOS.DevCompiler.Proof)

UNIT_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/DevCompiler/UnitCompile.olean"
DEV_IXE="$BUILD/dev_unit.ixe"
DEV_RAW_O="$BUILD/dev_unit_raw.o"
DEV_O="$BUILD/dev_unit.o"

# 2. Export & compile pure-Ix `devCompileUnitRun` via `ixcc-native --no-opt` (0 undefined symbols!)
NEED_DEV_UNIT="$FORCE"
if [[ ! -f "$DEV_RAW_O" || "$UNIT_OLEAN" -nt "$DEV_RAW_O" || "$IXCC_NATIVE" -nt "$DEV_RAW_O" ]]; then
    NEED_DEV_UNIT=1
fi

if [[ "$NEED_DEV_UNIT" -eq 1 ]]; then
    echo "=== 2. Exporting & compiling pure-Ix devCompileUnitRun via ixcc-native --no-opt ==="
    IXCC_DIR="$REPO_ROOT/IxCC"
    LIB_EQNS_OLEAN="$IXCC_DIR/.lake/build/lib/lean/IxCC/Nat/Proof/LibEqns.olean"
    if [[ ! -f "$LIB_EQNS_OLEAN" ]]; then
        (cd "$IXCC_DIR" && lake build IxCC.Nat.Proof.LibEqns)
    fi
    TMP_ROOT="$(mktemp --suffix=.lean)"
    trap 'rm -f "$TMP_ROOT"' EXIT
    cat > "$TMP_ROOT" <<'EOF'
import IxOS.DevCompiler.UnitCompile
import IxCC.Nat.Proof.LibEqns
EOF
    BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
    IXOS_LP="$(cd "$IXOS_DIR" && lake env printenv LEAN_PATH)"
    IXCC_LP="$(cd "$IXCC_DIR" && lake env printenv LEAN_PATH)"
    MERGED_LP="${IXOS_LP}:${IXCC_LP}:${BASE_LP}"

    NAT_OPS=(add sub mul div mod pow gcd beq ble blt land lor xor shiftLeft shiftRight pred)
    CONST_ARR=(IxOS.DevCompiler.UnitCompile.devCompileUnitRun)
    for op in "${NAT_OPS[@]}"; do
        CONST_ARR+=("IxCC.NatEntry.${op}" "IxCC.NatEntry.${op}_eqn")
    done
    CONST_ARR+=(
        IxCC.NatRep.toLimbs_zero_eqn
        IxCC.NatRep.toLimbs_succ_eqn
        IxCC.NatRep.ofLimbs_nil_eqn
        IxCC.NatRep.ofLimbs_cons_eqn
    )
    CONSTS="$(IFS=,; echo "${CONST_ARR[*]}")"

    t0="$(date +%s)"
    (cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" "$IX_BIN" compile --no-build \
        --consts "$CONSTS" \
        --equations \
        --out "$DEV_IXE" \
        "$TMP_ROOT")
    echo "  Exported $DEV_IXE ($(stat -c%s "$DEV_IXE") bytes) in $(( $(date +%s) - t0 ))s"

    t1="$(date +%s)"
    "$IXCC_NATIVE" compile --replay-only --no-opt \
        --root IxOS.DevCompiler.UnitCompile.devCompileUnitRun \
        "$DEV_IXE" -o "$DEV_RAW_O" --stats
    echo "  Compiled $DEV_RAW_O ($(stat -c%s "$DEV_RAW_O") bytes) in $(( $(date +%s) - t1 ))s"
else
    echo "=== Reusing cached $DEV_RAW_O (pass --force to recompile) ==="
fi

verify_zero_undefs "$DEV_RAW_O"
objcopy --prefix-symbols=devu_ "$DEV_RAW_O" "$DEV_O"
echo "  Verified $DEV_RAW_O: 0 undefined symbols -> prefixed devu_"

# 3. Compile D20-clean freestanding `ixdev_rt.c` -> `ixdev_rt_blob.h`
echo "=== 3. Building D20-clean uniform dev runtime blob (ixdev_rt_blob.h) ==="
cc -O2 -fno-tree-vectorize -ffreestanding -fno-builtin -mno-red-zone -fno-jump-tables \
    -fno-stack-protector -fno-asynchronous-unwind-tables -ffixed-r15 -fPIE \
    -Wall -Wextra -Werror \
    -c "$IXOS_DIR/tender/ixdev_rt.c" -o "$BUILD/ixdev_rt.o"
python3 "$IXOS_DIR/scripts/gen_ixdev_rt_blob.py" "$BUILD/ixdev_rt.o" "$BUILD/ixdev_rt_blob.h"

# 4. Compile freestanding zero-libc C11/ASM host objects
echo "=== 4. Compiling freestanding zero-libc ixcc-dev host objects ==="
GCC_INC="$(cc -print-file-name=include)"
if [[ ! -d "$GCC_INC" ]]; then
    echo "FAIL: could not locate compiler freestanding include dir (got '$GCC_INC')" >&2
    exit 1
fi

NOLIBC_CFLAGS=(
    -nostdinc -isystem "$GCC_INC"
    -I"$BUILD"
    -I"$IXOS_DIR/tender/nolibc/include"
    -I"$IXOS_DIR/tender/nolibc"
    -I"$IXOS_DIR/tender"
    -ffreestanding -fno-pie -fno-pic -fno-stack-protector -fno-builtin
    -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0
    -DIXOS_NOLIBC
    -O2 -Wall -Wextra -Werror
)

cc -x assembler-with-cpp -DIXOS_NOLIBC \
    -c "$IXOS_DIR/tender/nolibc/start_x86_64.S" -o "$BUILD/start_x86_64.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/nolibc/nolibc_pthread.c" -o "$BUILD/nolibc_pthread.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/nolibc/nolibc_libc.c" -o "$BUILD/nolibc_libc.o"
cc -x assembler-with-cpp -DIXOS_NOLIBC \
    -c "$IXOS_DIR/tender/trampoline.S" -o "$BUILD/trampoline.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/blake3_mini.c" -o "$BUILD/blake3_mini.o"
cc "${NOLIBC_CFLAGS[@]}" \
    -c "$IXOS_DIR/tender/ixcc_dev_cli.c" -o "$BUILD/ixcc_dev_cli.o"

# 5. Link 100% static zero-libc `ixcc-dev`
echo "=== 5. Linking 100% static zero-libc $OUT_BIN ==="
cc -static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack \
    "$BUILD/start_x86_64.o" \
    "$BUILD/nolibc_pthread.o" \
    "$BUILD/nolibc_libc.o" \
    "$BUILD/trampoline.o" \
    "$BUILD/blake3_mini.o" \
    "$BUILD/ixcc_dev_cli.o" \
    "$DEV_O" \
    "$STAGE30_O" \
    "$STAGE31_O" \
    -o "$OUT_BIN"

echo "=== 6. Verifying 100% static zero-libc ELF (readelf -lW + ldd) ==="
verify_static_elf "$OUT_BIN"
BIN_BYTES="$(stat -c%s "$OUT_BIN")"
BIN_HUMAN="$(du -h "$OUT_BIN" | awk '{print $1}')"
echo "Built $OUT_BIN (${BIN_BYTES} bytes / ${BIN_HUMAN})"
if command -v file >/dev/null 2>&1; then
    file "$OUT_BIN"
fi
ldd "$OUT_BIN" 2>&1 || true
