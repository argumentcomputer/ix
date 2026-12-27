#!/usr/bin/env bash
set -euo pipefail

# Build self-hosted 100% static zero-libc 21-stage `IxOS/.lake/build/bin/ixcc-native`!
#
# Architecture (21 clean decoupled pure-Ix stages linked into ONE static zero-libc ELF):
#   Stage  0 (`st0_`):  `StageIxonDecode`   (.ixe          -> DecodedEnvOut)
#   Stage  1 (`st1_`):  `StageAutoHints`    (DecodedEnvOut -> HintsOut)
#   Stage  2 (`st2_`):  `StageReadConsts`   (HintsOut      -> IngressOut)
#   Stage  3 (`st3_`):  `StageNatLibCheck`  (IngressOut    -> IngressOut + NatLib)
#   Stage  4 (`st4_`):  `StageSrcTablePrim` (IngressOut    -> IngressOut + prim/word/arr/limb)
#   Stage  5 (`st5_`):  `StageSrcTableEqn`  (IngressOut    -> IngressOut + csimp/eqn/case/lazy/guess)
#   Stage  6 (`st6_`):  `StageSrcRel`       (IngressOut    -> SrcCheckedOut)
#   Stage  7 (`st7_`):  `StageErase`        (SrcCheckedOut -> FrontOut / Lam)
#   Stage  8 (`st8_`):  `StageAnfConvert`   (FrontOut      -> AnfOut)
#   Stage  9 (`st9_`):  `StageAnfShrink`    (mode++AnfOut  -> st++AnfOut)
#   Stage 10 (`st10_`): `StageAnfSpec`      (phase++AnfOut -> st++AnfOut)
#   Stage 11 (`st11_`): `StageDefun`        (AnfOut        -> AnfOut)
#   Stage 12 (`st12_`): `StageDefunNarrow`  (AnfOut        -> AnfOut)
#   Stage 13 (`st13_`): `StageFirLower`     (AnfOut        -> FirOut)
#   Stage 14 (`st14_`): `StageShapeBox`     (FirOut        -> BoxedShapeOut)
#   Stage 15 (`st15_`): `StageOwnPlan`      (BoxedShapeOut -> CfgRawOut)
#   Stage 16 (`st16_`): `StageArrConsume`   (CfgRawOut     -> CfgOut)
#   Stage 17 (`st17_`): `StageRtLir`        (CfgOut        -> LowerOut / Lir)
#   Stage 18 (`st18_`): `StageSelectAlloc`  (LowerOut      -> XlOut / Xv.LProgram)
#   Stage 19 (`st19_`): `StageEmit`         (XlOut         -> ELF64 .o / pack input)
#   Stage 20 (`st20_`): `StagePack`         (pack input    -> .ixsip)
#
# All 21 stages are exported & compiled in parallel with plain `ixcc compile --replay-only`
# (0 undefined symbols per stage), symbol-prefixed via `objcopy --prefix-symbols=st<k>_`,
# and linked with freestanding zero-libc `start_x86_64.o`, `nolibc_pthread.o`, `nolibc_libc.o`,
# `trampoline.o`, and `native_ixcc_cli.o` into ONE static zero-libc executable.
#
# Usage:
#   IxOS/scripts/build_native_ixcc.sh [--force] [--bootstrap]

FORCE=0
BOOTSTRAP=0
for arg in "$@"; do
    case "$arg" in
        --force) FORCE=1 ;;
        --bootstrap) BOOTSTRAP=1 ;;
        -h|--help)
            echo "Usage: $0 [--force] [--bootstrap]"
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
ELFPACK_OLEAN="$IXOS_DIR/.lake/build/lib/lean/IxOS/ElfPack.olean"
LIB_EQNS_OLEAN="$IXCC_DIR/.lake/build/lib/lean/IxCC/Nat/Proof/LibEqns.olean"

BUILD="$IXOS_DIR/.lake/build/native/ixcc"
LEAN_OUT="$BUILD/lean"
OUT_DIR="$IXOS_DIR/.lake/build/bin"
OUT_BIN="$OUT_DIR/ixcc-native"

if [[ ! -x "$IX_BIN" ]]; then
    echo "error: missing $IX_BIN (run 'lake build ix' from repository root)" >&2
    exit 1
fi
if [[ ! -x "$IXCC_BIN" ]]; then
    echo "error: missing $IXCC_BIN (run 'lake -d IxCC build ixcc')" >&2
    exit 1
fi
if [[ ! -f "$ELFPACK_OLEAN" ]]; then
    echo "error: missing $ELFPACK_OLEAN (run 'lake -d IxOS build ixos-compile' first)" >&2
    exit 1
fi
if [[ ! -f "$LIB_EQNS_OLEAN" ]]; then
    echo "=== Building missing IxCC.Nat.Proof.LibEqns ==="
    (cd "$IXCC_DIR" && lake build IxCC.Nat.Proof.LibEqns)
fi

mkdir -p "$LEAN_OUT/IxOS/SelfHost" "$OUT_DIR"

# Symlink prebuilt `IxOS/*.olean` into `$LEAN_OUT/IxOS/` so Lean finds both `IxOS.ElfPack`
# and `IxOS.SelfHost.*` under one `IxOS` module root without modifying `IxOS/lakefile.lean`.
ln -sf "$IXOS_DIR"/.lake/build/lib/lean/IxOS/*.olean "$LEAN_OUT/IxOS/"

BASE_LP="$(cd "$REPO_ROOT" && lake env printenv LEAN_PATH)"
IXCC_LP="$(cd "$IXCC_DIR" && lake env printenv LEAN_PATH)"
MERGED_LP="${LEAN_OUT}:${IXCC_LP}:${BASE_LP}"

# 1. Compile all SelfHost Lean modules (`-DwarningAsError=true`).
SELFHOST_MODS=(
    WireBuf V3EnvCodec LamCodec SrcCodec HintsCodec AnfCodec FirCodec ShapeCodec
    CfgCodec CfgRawCodec LirCodec XlCodec
    RelAnnotate IxonIngress SrcEqnClean EraseClean AnfWalkClean RtLowerClean
    SelectClean AllSlotsClean StackingClean
    StageIxonDecode StageAutoHints StageReadConsts StageNatLibCheck
    StageSrcTablePrim StageSrcTableEqn StageSrcRel StageErase
    StageAnfConvert StageAnfShrink StageAnfSpec StageDefun StageDefunNarrow
    StageFirLower StageShapeBox StageOwnPlan StageArrConsume
    StageRtLir StageSelectAlloc StageEmit StagePack
    BackendCore
)

NEED_REBUILD="$FORCE"
for mod in "${SELFHOST_MODS[@]}"; do
    src="$IXOS_DIR/IxOS/SelfHost/${mod}.lean"
    olean="$LEAN_OUT/IxOS/SelfHost/${mod}.olean"
    if [[ "$FORCE" -eq 1 || ! -f "$olean" || "$src" -nt "$olean" ]]; then
        echo "=== Compiling IxOS.SelfHost.${mod} (-DwarningAsError=true) ==="
        (cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" lake env lean -DwarningAsError=true \
            -R "$IXOS_DIR" -o "$olean" "$src")
        NEED_REBUILD=1
    fi
done

STAGE_NAMES=(
    ixon autohints readconsts natlib tblprim tbleqn srcrel erase
    anfconv anfshr anfspec defun narrow firlow shapebox ownplan arrcons
    rtlir selectalloc emit pack
)
STAGE_MODS=(
    StageIxonDecode StageAutoHints StageReadConsts StageNatLibCheck
    StageSrcTablePrim StageSrcTableEqn StageSrcRel StageErase
    StageAnfConvert StageAnfShrink StageAnfSpec StageDefun StageDefunNarrow
    StageFirLower StageShapeBox StageOwnPlan StageArrConsume
    StageRtLir StageSelectAlloc StageEmit StagePack
)
STAGE_ROOTS=(
    IxOS.SelfHost.StageIxonDecode.stageIxonDecodeRun
    IxOS.SelfHost.StageAutoHints.stageAutoHintsRun
    IxOS.SelfHost.StageReadConsts.stageReadConstsRun
    IxOS.SelfHost.StageNatLibCheck.stageNatLibCheckRun
    IxOS.SelfHost.StageSrcTablePrim.stageSrcTablePrimRun
    IxOS.SelfHost.StageSrcTableEqn.stageSrcTableEqnRun
    IxOS.SelfHost.StageSrcRel.stageSrcRelRun
    IxOS.SelfHost.StageErase.stageEraseRun
    IxOS.SelfHost.StageAnfConvert.stageAnfConvertRun
    IxOS.SelfHost.StageAnfShrink.stageAnfShrinkRun
    IxOS.SelfHost.StageAnfSpec.stageAnfSpecRun
    IxOS.SelfHost.StageDefun.stageDefunRun
    IxOS.SelfHost.StageDefunNarrow.stageDefunNarrowRun
    IxOS.SelfHost.StageFirLower.stageFirLowerRun
    IxOS.SelfHost.StageShapeBox.stageShapeBoxRun
    IxOS.SelfHost.StageOwnPlan.stageOwnPlanRun
    IxOS.SelfHost.StageArrConsume.stageArrConsumeRun
    IxOS.SelfHost.StageRtLir.stageRtLirRun
    IxOS.SelfHost.StageSelectAlloc.stageSelectAllocRun
    IxOS.SelfHost.StageEmit.stageEmitRun
    IxOS.SelfHost.StagePack.stagePackRun
)
NUM_STAGES="${#STAGE_NAMES[@]}"

for ((i = 0; i < NUM_STAGES; i++)); do
    raw_o="$BUILD/stage${i}_raw.o"
    if [[ ! -f "$raw_o" || "$ELFPACK_OLEAN" -nt "$raw_o" || \
          "$LIB_EQNS_OLEAN" -nt "$raw_o" || "$IXCC_BIN" -nt "$raw_o" ]]; then
        NEED_REBUILD=1
    fi
done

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

# 2. Export all stage `.ixe` files in parallel & compile Stage 1 `.o` files in parallel.
if [[ "$NEED_REBUILD" -eq 1 ]]; then
    TMP_ROOT_DIR="$(mktemp -d)"
    trap 'rm -rf "$TMP_ROOT_DIR"' EXIT

    echo "=== 1. Exporting ${NUM_STAGES} stage .ixe closures in parallel ==="
    t_exp0="$(date +%s)"
    export_pids=()
    for ((i = 0; i < NUM_STAGES; i++)); do
        sname="${STAGE_NAMES[$i]}"
        smod="${STAGE_MODS[$i]}"
        sroot="${STAGE_ROOTS[$i]}"
        root_lean="$TMP_ROOT_DIR/BuildStage${i}.lean"
        cat > "$root_lean" <<EOF
import IxOS.SelfHost.${smod}
import IxCC.Nat.Proof.LibEqns
EOF
        const_arr=("$sroot" "${NAT_CONSTS[@]}")
        consts="$(IFS=,; echo "${const_arr[*]}")"
        (
            cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" "$IX_BIN" compile --no-build \
                --consts "$consts" \
                --equations \
                --out "$BUILD/stage${i}_${sname}.ixe" \
                "$root_lean"
        ) &
        export_pids+=($!)
    done
    for pid in "${export_pids[@]}"; do
        wait "$pid"
    done
    echo "  Exported ${NUM_STAGES} stage .ixe files in $(( $(date +%s) - t_exp0 ))s:"
    for ((i = 0; i < NUM_STAGES; i++)); do
        sname="${STAGE_NAMES[$i]}"
        echo "    stage${i}_${sname}.ixe = $(stat -c%s "$BUILD/stage${i}_${sname}.ixe") bytes"
    done

    echo "=== 2. Stage 1: Compiling ${NUM_STAGES} stage .ixe -> .o in parallel via plain ixcc --replay-only ==="
    t_s10="$(date +%s)"
    workers_per_stage="$(( ($(nproc) + NUM_STAGES - 1) / NUM_STAGES ))"
    if [[ "$workers_per_stage" -lt 4 ]]; then workers_per_stage=4; fi
    compile_pids=()
    for ((i = 0; i < NUM_STAGES; i++)); do
        sname="${STAGE_NAMES[$i]}"
        sroot="${STAGE_ROOTS[$i]}"
        (
            t0="$(date +%s)"
            if ! "$IXCC_BIN" compile --replay-only --no-opt \
                --workers "$workers_per_stage" \
                --max-total-bytes 400000000 \
                --max-records 400000 \
                --max-blobs 150000 \
                --max-record-bytes 4194304 \
                --root "$sroot" \
                "$BUILD/stage${i}_${sname}.ixe" \
                -o "$BUILD/stage${i}_raw.o" --stats \
                > "$BUILD/stage${i}_s1.log" 2>&1; then
                echo "  [stage${i}_${sname}] FAILED after $(( $(date +%s) - t0 ))s:" >&2
                cat "$BUILD/stage${i}_s1.log" | sed 's/^/    /' >&2
                exit 1
            fi
            echo "  [stage${i}_${sname}] done in $(( $(date +%s) - t0 ))s ($(stat -c%s "$BUILD/stage${i}_raw.o") bytes)"
            cat "$BUILD/stage${i}_s1.log" | sed 's/^/    /'
        ) &
        compile_pids+=($!)
    done
    s1_fail=0
    for pid in "${compile_pids[@]}"; do
        if ! wait "$pid"; then
            s1_fail=1
        fi
    done
    if [[ "$s1_fail" -ne 0 ]]; then
        echo "FAIL: one or more Stage 1 compilations failed" >&2
        exit 1
    fi
    echo "  Stage 1 total wall time: $(( $(date +%s) - t_s10 ))s"
else
    echo "=== Reusing cached $BUILD/stage{0..$((NUM_STAGES - 1))}_raw.o (pass --force to recompile) ==="
fi

# 3. Fail-closed check: EVERY stage `.o` MUST have ZERO undefined symbols, then prefix symbols!
echo "=== 3. Verifying 0 undefined symbols & prefixing stage objects (st0_..st$((NUM_STAGES - 1))_) ==="
STAGE_OBJS=()
for ((i = 0; i < NUM_STAGES; i++)); do
    verify_zero_undefs "$BUILD/stage${i}_raw.o"
    objcopy --prefix-symbols="st${i}_" "$BUILD/stage${i}_raw.o" "$BUILD/stage${i}.o"
    STAGE_OBJS+=("$BUILD/stage${i}.o")
    echo "  Verified stage${i}_raw.o: 0 undefined symbols -> prefixed st${i}_"
done

# 4. Compile freestanding zero-libc C11 + x86-64 GAS runtime & CLI objects.
echo "=== 4. Compiling freestanding zero-libc C11/ASM objects ==="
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
    -c "$IXOS_DIR/tender/native_ixcc_cli.c" -o "$BUILD/native_ixcc_cli.o"

link_ixcc_native() {
    local out_bin="$1"
    shift
    cc -static -nostdlib -no-pie -Wl,--build-id=none -Wl,-z,noexecstack \
        "$BUILD/start_x86_64.o" \
        "$BUILD/nolibc_pthread.o" \
        "$BUILD/nolibc_libc.o" \
        "$BUILD/trampoline.o" \
        "$BUILD/native_ixcc_cli.o" \
        "$@" \
        -o "$out_bin"
}

# 5. Link Stage 1 100% static zero-libc `ixcc-native` binary.
echo "=== 5. Linking 100% static zero-libc $OUT_BIN ==="
link_ixcc_native "$OUT_BIN" "${STAGE_OBJS[@]}"

# 6. Fail-closed static zero-libc verification (`readelf -lW` + `ldd`).
echo "=== 6. Verifying 100% static zero-libc ELF (readelf -lW + ldd) ==="
verify_static_elf "$OUT_BIN"
BIN_BYTES="$(stat -c%s "$OUT_BIN")"
BIN_HUMAN="$(du -h "$OUT_BIN" | awk '{print $1}')"
echo "Built Stage 1 $OUT_BIN (${BIN_BYTES} bytes / ${BIN_HUMAN})"
if command -v file >/dev/null 2>&1; then
    file "$OUT_BIN"
fi
ldd "$OUT_BIN" 2>&1 || true

# 7. Optional true Stage 1 -> Stage 2 -> Stage 3 self-hosting fixed-point verification!
if [[ "$BOOTSTRAP" -eq 1 ]]; then
    echo ""
    echo "=== 7. TRUE STAGE 1 -> STAGE 2 -> STAGE 3 SELF-HOSTING BOOTSTRAP (ZERO LEAN, ZERO LIBC!) ==="
    BOOT_DIR="$BUILD/bootstrap"
    rm -rf "$BOOT_DIR"
    mkdir -p "$BOOT_DIR"

    run_self_stage() {
        local compiler="$1"
        local label="$2"
        local prefix="$3"
        local max_jobs="${IXCC_BOOTSTRAP_JOBS:-8}"
        echo "  --- ${label}: compiling all ${NUM_STAGES} stages (up to ${max_jobs} concurrent) with ${compiler} ---"
        local t_all0="$(date +%s)"
        local pids=()
        local running=0
        local fail=0
        for ((i = 0; i < NUM_STAGES; i++)); do
            local sname="${STAGE_NAMES[$i]}"
            local sroot="${STAGE_ROOTS[$i]}"
            (
                local t0="$(date +%s)"
                if ! "$compiler" compile --replay-only \
                    --root "$sroot" \
                    "$BUILD/stage${i}_${sname}.ixe" \
                    -o "$BOOT_DIR/${prefix}_stage${i}_raw.o" --stats \
                    > "$BOOT_DIR/${prefix}_stage${i}.log" 2>&1; then
                    echo "    [${label} stage${i}_${sname}] FAILED after $(( $(date +%s) - t0 ))s:" >&2
                    cat "$BOOT_DIR/${prefix}_stage${i}.log" | sed 's/^/      /' >&2
                    exit 1
                fi
                echo "    [${label} stage${i}_${sname}] done in $(( $(date +%s) - t0 ))s ($(stat -c%s "$BOOT_DIR/${prefix}_stage${i}_raw.o") bytes)"
                cat "$BOOT_DIR/${prefix}_stage${i}.log" | sed 's/^/      /'
            ) &
            pids+=($!)
            running=$((running + 1))
            if [[ "$running" -ge "$max_jobs" ]]; then
                if ! wait -n; then
                    fail=1
                fi
                running=$((running - 1))
            fi
        done
        for pid in "${pids[@]}"; do
            if ! wait "$pid"; then
                fail=1
            fi
        done
        if [[ "$fail" -ne 0 ]]; then
            echo "FAIL: ${label} had stage failures" >&2
            exit 1
        fi
        echo "  --- ${label} total wall time: $(( $(date +%s) - t_all0 ))s ---"
        local objs=()
        for ((i = 0; i < NUM_STAGES; i++)); do
            verify_zero_undefs "$BOOT_DIR/${prefix}_stage${i}_raw.o"
            objcopy --prefix-symbols="st${i}_" \
                "$BOOT_DIR/${prefix}_stage${i}_raw.o" \
                "$BOOT_DIR/${prefix}_stage${i}.o"
            objs+=("$BOOT_DIR/${prefix}_stage${i}.o")
        done
        link_ixcc_native "$BOOT_DIR/ixcc-native-${prefix}" "${objs[@]}"
        verify_static_elf "$BOOT_DIR/ixcc-native-${prefix}"
    }

    run_self_stage "$OUT_BIN" "Stage 2 (Stage 1 ixcc-native -> Stage 2)" "stage2"
    run_self_stage "$BOOT_DIR/ixcc-native-stage2" "Stage 3 (Stage 2 ixcc-native -> Stage 3)" "stage3"

    echo "  --- Verifying 100% BIT-FOR-BIT Stage 2 == Stage 3 Fixed Point ---"
    sha_files=()
    for ((i = 0; i < NUM_STAGES; i++)); do
        cmp "$BOOT_DIR/stage2_stage${i}_raw.o" "$BOOT_DIR/stage3_stage${i}_raw.o"
        echo "    PASS: cmp stage2_stage${i}_raw.o == stage3_stage${i}_raw.o ($(stat -c%s "$BOOT_DIR/stage2_stage${i}_raw.o") bytes, 0 diff!)"
        sha_files+=("$BOOT_DIR/stage2_stage${i}_raw.o" "$BOOT_DIR/stage3_stage${i}_raw.o")
    done
    cmp "$BOOT_DIR/ixcc-native-stage2" "$BOOT_DIR/ixcc-native-stage3"
    echo "    PASS: cmp ixcc-native-stage2 == ixcc-native-stage3 ($(stat -c%s "$BOOT_DIR/ixcc-native-stage2") bytes, 0 diff!)"
    sha_files+=("$BOOT_DIR/ixcc-native-stage2" "$BOOT_DIR/ixcc-native-stage3")
    sha256sum "${sha_files[@]}"
    echo "=== 100% BIT-FOR-BIT STAGE 2 == STAGE 3 COMPILER BACKEND BOOTSTRAP FIXED POINT VERIFIED! ==="
fi
