#!/usr/bin/env bash
# Build 100% static, zero-libc, zero-Lean-runtime `IxOS/.lake/build/bin/lean-frontend-native`
#
# Links the 3 pure-Ix self-hosted Lean -> PreIxon -> Ixon frontend stages:
#   - Stage F0 (`fe0_`, `IxOS.SelfHost.StageLeanToPreIxon.stageLeanToPreIxonRun`):
#       Lean surface text -> PreIxon (`.ixp` binary or readable S-expr)
#   - Stage F1 (`fe1_`, `IxOS.SelfHost.StagePreIxonElab.stagePreIxonElabRun`):
#       PreIxon (`.ixp` or S-expr) -> LiteEnvWire (elaborated IxonLite)
#   - Stage F2 (`fe2_`, `IxOS.SelfHost.StageIxeEmit.stageIxeEmitRun`):
#       LiteEnvWire -> role-bound authenticated `.ixe` (0xE5/0xE4)
#
# Usage:
#   IxOS/scripts/build_native_lean_frontend.sh [--force] [--opt] [--compiler ixcc-native|ixcc]

set -euo pipefail

export PATH="${HOME}/.local/share/lean-4.37.1-linux/bin:${HOME}/.local/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
IXOS_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$IXOS_DIR/.." && pwd)"
IXCC_DIR="$REPO_ROOT/IxCC"

FORCE=0
OPT_FLAG="--no-opt"
COMPILER_CHOICE="auto"
while [[ $# -gt 0 ]]; do
    case "$1" in
        --force) FORCE=1; shift ;;
        --opt) OPT_FLAG="--opt"; shift ;;
        --no-opt) OPT_FLAG="--no-opt"; shift ;;
        --compiler)
            COMPILER_CHOICE="$2"; shift 2 ;;
        -h|--help)
            sed -n '2,15p' "$0"; exit 0 ;;
        *)
            echo "Unknown argument: $1" >&2; exit 2 ;;
    esac
done

IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IXCC_NATIVE_BIN="$IXOS_DIR/.lake/build/bin/ixcc-native"
IXCC_HOST_BIN="$IXCC_DIR/.lake/build/bin/ixcc"

if [[ "$COMPILER_CHOICE" == "auto" ]]; then
    if [[ -x "$IXCC_NATIVE_BIN" ]]; then
        COMPILER_CHOICE="ixcc-native"
    else
        COMPILER_CHOICE="ixcc"
    fi
fi

if [[ "$COMPILER_CHOICE" == "ixcc-native" ]]; then
    COMP_BIN="$IXCC_NATIVE_BIN"
    if [[ ! -x "$COMP_BIN" ]]; then
        echo "FAIL: $COMP_BIN not found; build with IxOS/scripts/build_native_ixcc.sh first" >&2
        exit 1
    fi
elif [[ "$COMPILER_CHOICE" == "ixcc" ]]; then
    COMP_BIN="$IXCC_HOST_BIN"
    if [[ ! -x "$COMP_BIN" ]]; then
        echo "FAIL: $COMP_BIN not found; build with (cd IxCC && lake build ixcc)" >&2
        exit 1
    fi
else
    echo "FAIL: unknown --compiler '$COMPILER_CHOICE' (expected ixcc-native or ixcc)" >&2
    exit 2
fi

if [[ ! -x "$IX_BIN" ]]; then
    echo "FAIL: $IX_BIN not found; build with lake build ix" >&2
    exit 1
fi

BUILD="$IXOS_DIR/.lake/build/native/lean-frontend"
LEAN_OUT="$IXOS_DIR/.lake/build/native/ixcc/lean"
OUT_BIN="$IXOS_DIR/.lake/build/bin/lean-frontend-native"
mkdir -p "$BUILD" "$LEAN_OUT/IxOS/SelfHost" "$(dirname "$OUT_BIN")"

# 0. Ensure pure-Init `IxOS.PreIxon` is built and symlinked into `$LEAN_OUT/IxOS/`.
PREIXON_SRC="$IXOS_DIR/IxOS/PreIxon.lean"
PREIXON_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/PreIxon.olean"
if [[ "$FORCE" -eq 1 || ! -f "$PREIXON_OLEAN" || "$PREIXON_SRC" -nt "$PREIXON_OLEAN" ]]; then
    echo "=== Building IxOS.PreIxon (--wfail) ==="
    (cd "$REPO_ROOT" && lake -d IxOS build --wfail IxOS.PreIxon)
fi
for f in "$IXOS_DIR"/.lake/build/lib/lean/IxOS/*.olean; do
    [[ -f "$f" ]] && ln -sf "$f" "$LEAN_OUT/IxOS/"
done

BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
IXCC_LP="$(cd "$IXCC_DIR" && lake env printenv LEAN_PATH)"
MERGED_LP="${LEAN_OUT}:${IXCC_LP}:${BASE_LP}"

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

# 1. Compile pure-Ix frontend stage modules (`-DwarningAsError=true`).
FE_MODS=(WireBuf V3EnvCodec LiteWire IxeEmit LeanToPreIxon StageLeanToPreIxon PreIxonToElab StagePreIxonElab StageIxeEmit)
for mod in "${FE_MODS[@]}"; do
    src="$IXOS_DIR/IxOS/SelfHost/${mod}.lean"
    olean="$LEAN_OUT/IxOS/SelfHost/${mod}.olean"
    pre_stale=0
    case "$mod" in
        LeanToPreIxon|StageLeanToPreIxon|PreIxonToElab|StagePreIxonElab)
            [[ "$PREIXON_OLEAN" -nt "$olean" ]] && pre_stale=1 ;;
    esac
    if [[ "$FORCE" -eq 1 || ! -f "$olean" || "$src" -nt "$olean" || "$pre_stale" -eq 1 ]]; then
        echo "=== Compiling IxOS.SelfHost.${mod} (-DwarningAsError=true) ==="
        (cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" lake env lean -DwarningAsError=true \
            -R "$IXOS_DIR" -o "$olean" "$src")
    fi
done

STAGE_NAMES=(preixon preelab emit)
STAGE_MODS=(StageLeanToPreIxon StagePreIxonElab StageIxeEmit)
STAGE_ROOTS=(
    IxOS.SelfHost.StageLeanToPreIxon.stageLeanToPreIxonRun
    IxOS.SelfHost.StagePreIxonElab.stagePreIxonElabRun
    IxOS.SelfHost.StageIxeEmit.stageIxeEmitRun
)
NUM_STAGES=3

NAT_OPS=(add sub mul div mod pow gcd beq ble blt land lor xor shiftLeft shiftRight pred)
NAT_CONSTS=()
for op in "${NAT_OPS[@]}"; do
    NAT_CONSTS+=("IxCC.NatEntry.${op}" "IxCC.NatEntry.${op}_eqn")
done
NAT_CONSTS+=(
    IxCC.NatRep.toLimbs_zero_eqn
    IxCC.NatRep.toLimbs_succ_eqn
    IxCC.NatRep.ofLimbs_nil_eqn
    IxCC.NatRep.ofLimbs_cons_eqn
)

# 2. Export stale/missing `.ixe` closures in parallel & compile stale/missing `.o` objects in parallel.
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

exp_pids=()
for ((i = 0; i < NUM_STAGES; i++)); do
    sname="${STAGE_NAMES[$i]}"
    smod="${STAGE_MODS[$i]}"
    sroot="${STAGE_ROOTS[$i]}"
    ixe="$BUILD/fe${i}_${sname}.ixe"
    olean="$LEAN_OUT/IxOS/SelfHost/${smod}.olean"
    if [[ "$FORCE" -eq 1 || ! -f "$ixe" || "$olean" -nt "$ixe" ]]; then
        root_lean="$TMP_DIR/Fe${i}.lean"
        cat > "$root_lean" <<EOF
import IxOS.SelfHost.${smod}
import IxCC.Nat.Proof.LibEqns
EOF
        const_arr=("$sroot" "${NAT_CONSTS[@]}")
        consts="$(IFS=,; echo "${const_arr[*]}")"
        echo "=== Exporting fe${i}_${sname}.ixe ==="
        (
            cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" "$IX_BIN" compile --no-build \
                --consts "$consts" --equations \
                --out "$ixe" "$root_lean"
        ) &
        exp_pids+=($!)
    fi
done
for pid in "${exp_pids[@]}"; do
    wait "$pid"
done
ls -lh "$BUILD/fe0_preixon.ixe" "$BUILD/fe1_preelab.ixe" "$BUILD/fe2_emit.ixe"

comp_pids=()
for ((i = 0; i < NUM_STAGES; i++)); do
    sname="${STAGE_NAMES[$i]}"
    sroot="${STAGE_ROOTS[$i]}"
    ixe="$BUILD/fe${i}_${sname}.ixe"
    raw_o="$BUILD/fe${i}_${sname}_raw.o"
    # Reuse legacy fe2_raw.o cache if present and up to date for unchanged StageIxeEmit
    if [[ "$i" -eq 2 && ! -f "$raw_o" && -f "$BUILD/fe2_raw.o" && ! "$ixe" -nt "$BUILD/fe2_raw.o" ]]; then
        cp -p "$BUILD/fe2_raw.o" "$raw_o"
    fi
    if [[ "$FORCE" -eq 1 || ! -f "$raw_o" || "$ixe" -nt "$raw_o" ]]; then
        echo "=== Compiling fe${i}_${sname}.ixe -> fe${i}_${sname}_raw.o via ${COMPILER_CHOICE} (${OPT_FLAG}) ==="
        (
            st0="$(date +%s)"
            if [[ "$COMPILER_CHOICE" == "ixcc-native" ]]; then
                "$COMP_BIN" compile "$OPT_FLAG" --heap-mb 98304 --stats \
                    --root "$sroot" \
                    "$ixe" \
                    -o "$raw_o" > "$BUILD/fe${i}.log" 2>&1
            else
                "$COMP_BIN" compile --replay-only "$OPT_FLAG" --workers 4 \
                    --max-total-bytes 400000000 --max-records 400000 \
                    --max-blobs 150000 --max-record-bytes 4194304 \
                    --root "$sroot" \
                    "$ixe" \
                    -o "$raw_o" --stats > "$BUILD/fe${i}.log" 2>&1
            fi
            echo "  [fe${i}_${sname}] done in $(( $(date +%s) - st0 ))s ($(stat -c%s "$raw_o") bytes)"
            sed 's/^/    /' "$BUILD/fe${i}.log"
        ) &
        comp_pids+=($!)
    else
        echo "=== Reusing cached $raw_o ($(stat -c%s "$raw_o") bytes) ==="
    fi
done
fail=0
for pid in "${comp_pids[@]}"; do
    if ! wait "$pid"; then
        fail=1
    fi
done
if [[ "$fail" -ne 0 ]]; then
    echo "FAIL: frontend stage compilation failed; see $BUILD/fe{0,1,2}.log" >&2
    for i in 0 1 2; do
        if [[ -f "$BUILD/fe${i}.log" ]]; then
            echo "--- fe${i}.log ---" >&2
            tail -n 25 "$BUILD/fe${i}.log" >&2 || true
        fi
    done
    exit 1
fi

# 3. Fail-closed check: 0 undefined symbols, then symbol-prefix fe0_ / fe1_ / fe2_.
echo "=== 3. Verifying 0 undefined symbols & prefixing (fe0_, fe1_, fe2_) ==="
FE_OBJS=()
for ((i = 0; i < NUM_STAGES; i++)); do
    sname="${STAGE_NAMES[$i]}"
    raw_o="$BUILD/fe${i}_${sname}_raw.o"
    verify_zero_undefs "$raw_o"
    objcopy --prefix-symbols="fe${i}_" "$raw_o" "$BUILD/fe${i}.o"
    FE_OBJS+=("$BUILD/fe${i}.o")
    echo "  Verified fe${i}_${sname}_raw.o: 0 undefined symbols ($(stat -c%s "$raw_o") bytes) -> prefixed fe${i}_"
done

# 4. Compile freestanding zero-libc runtime & CLI objects.
echo "=== 4. Compiling freestanding zero-libc C11/ASM objects ==="
GCC_INC="$(cc -print-file-name=include)"
NOLIBC_CFLAGS=(
    -nostdinc -isystem "$GCC_INC"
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
    -c "$IXOS_DIR/tender/native_lean_frontend_cli.c" -o "$BUILD/native_lean_frontend_cli.o"

# 5. Link 100% static zero-libc `lean-frontend-native`.
echo "=== 5. Linking 100% static zero-libc $OUT_BIN ==="
cc -static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack \
    "$BUILD/start_x86_64.o" \
    "$BUILD/nolibc_pthread.o" \
    "$BUILD/nolibc_libc.o" \
    "$BUILD/trampoline.o" \
    "$BUILD/native_lean_frontend_cli.o" \
    "${FE_OBJS[@]}" \
    -o "$OUT_BIN"

# 6. Verify 100% static zero-libc ELF (`readelf -lW` + `ldd`).
echo "=== 6. Verifying 100% static zero-libc ELF ==="
verify_static_elf "$OUT_BIN"
BIN_BYTES="$(stat -c%s "$OUT_BIN")"
BIN_HUMAN="$(du -h "$OUT_BIN" | awk '{print $1}')"
echo "Built $OUT_BIN (${BIN_BYTES} bytes / ${BIN_HUMAN})"
file "$OUT_BIN" || true
ldd "$OUT_BIN" 2>&1 || true
