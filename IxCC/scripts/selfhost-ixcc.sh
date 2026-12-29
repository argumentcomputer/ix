#!/usr/bin/env bash
set -euo pipefail

# Reproducible Ix 0.6.0 IxCC 32-Stage Self-Hosting Fixpoint & Benchmark Parity Script
#
# Architecture (32 clean decoupled pure-Ix stages linked into ONE 100% static zero-libc ELF64):
#   Stage  0 (`st0_`):  `StageIxonDecode`      (.ixe          -> DecodedEnvOut)
#   Stage  1 (`st1_`):  `StageAutoHints`       (DecodedEnvOut -> HintsOut)
#   Stage  2 (`st2_`):  `StageReadConsts`      (HintsOut      -> IngressOut)
#   Stage  3 (`st3_`):  `StageNatLibCheck`     (IngressOut    -> IngressOut + NatLib)
#   Stage  4 (`st4_`):  `StageSrcTablePrim`    (IngressOut    -> IngressOut + prim/word/arr/limb)
#   Stage  5 (`st5_`):  `StageSrcTableEqn`     (IngressOut    -> IngressOut + csimp/eqn/case/lazy/guess)
#   Stage  6 (`st6_`):  `StageSrcRel`          (IngressOut    -> SrcCheckedOut + exeTail)
#   Stage  7 (`st7_`):  `StageErase`           (SrcCheckedOut -> FrontOut / Lam)
#   Stage  8 (`st8_`):  `StageAnfConvert`      (FrontOut      -> AnfOut)
#   Stage  9 (`st9_`):  `StageAnfShrink`       (mode++AnfOut  -> st++AnfOut)
#   Stage 10 (`st10_`): `StageAnfSpec`         (phase++AnfOut -> st++AnfOut)
#   Stage 11 (`st11_`): `StageDefun`           (AnfOut        -> AnfOut)
#   Stage 12 (`st12_`): `StageDefunNarrow`     (AnfOut        -> AnfOut)
#   Stage 13 (`st13_`): `StageFirLower`        (AnfOut        -> FirOut)
#   Stage 14 (`st14_`): `StageFirOpt`          (FirOut        -> FirOut; all 17 Own.Plain.FirOpt passes)
#   Stage 15 (`st15_`): `StageShapeBox`        (FirOut        -> BoxedShapeOut / natcells dump)
#   Stage 16 (`st16_`): `StageShapeBoxPacked`  (FirOut        -> BoxedShapeOut; --packed-exports)
#   Stage 17 (`st17_`): `StageOwnPlan`         (BoxedShapeOut -> CfgRawOut; FBIP reset/reuse + borrows/uniqs)
#   Stage 18 (`st18_`): `StageOwnPlanArr`      (BoxedShapeOut -> CfgRawOut; array/borrow fallback cascade)
#   Stage 19 (`st19_`): `StagePtrEq`           (CfgRawOut     -> CfgRawOut; certified PtrEq discovery)
#   Stage 20 (`st20_`): `StageArrConsume`      (CfgRawOut     -> CfgOut; ArrayNative.consumeAll + NatCells gates)
#   Stage 21 (`st21_`): `StageRtLir`           (CfgOut        -> LowerOut; PtrEq + ArrayInline + tight clobbers + allowRbp)
#   Stage 22 (`st22_`): `StageLirOptLocal`     (LowerOut      -> LowerOut; validated GVN/LICM/hoist/mergeJump/compact + GC)
#   Stage 23 (`st23_`): `StageLirOptStructA1`  (LowerOut      -> LowerOut; validated slowExit/mergeJump/versionOddFunc/inlineTail/inlineHelpers)
#   Stage 24 (`st24_`): `StageLirOptStructA2`  (LowerOut      -> LowerOut; validated tailLoop/versionOdd/ifConv/inlineSelf + GC)
#   Stage 25 (`st25_`): `StageLirOptStructB`   (LowerOut      -> LowerOut; validated unroll/sinkLoad/tagUnswitch/guardPeel/stripMine + GC)
#   Stage 26 (`st26_`): `StageSelect[1]`       (LowerOut      -> XvOut; SelectClean + zero16 + SinkJump + RegSimd)
#   Stage 27 (`st27_`): `StageSelect[2]`       (XvOut         -> XvOut; RegSimdMulti + RegSimdU8)
#   Stage 28 (`st28_`): `StageSelect[3]`       (XvOut         -> XvOut; RegSimdU64 + LoopXmm + CarryChain + retarget ISA + Schedule)
#   Stage 29 (`st29_`): `StageRegAlloc`        (XvOut         -> XlOut; 14-GPR IRC GraphColor -> LinearScan -> AllSlots, validated)
#   Stage 30 (`st30_`): `StageEmit`            (XlOut         -> ELF64 .o; BlockSharing + RelaxShort/AlignLoops or FuelSafepoint)
#   Stage 31 (`st31_`): `StageExe`             (exeTail++.o   -> standalone static Linux ELF64 ET_EXEC)
#
# Usage:
#   IxCC/scripts/selfhost-ixcc.sh [--force] [--bootstrap] [--verify-bench]
#                                 [--workdir DIR] [--ix-compile PATH]
#                                 [--stage1-jobs N] [--bootstrap-jobs N]

FORCE=0
BOOTSTRAP=0
VERIFY_BENCH=0
WORKDIR=""
IX_COMPILE_OVERRIDE=""
STAGE1_JOBS="${IXCC_STAGE1_JOBS:-16}"
BOOTSTRAP_JOBS="${IXCC_BOOTSTRAP_JOBS:-16}"
WORKERS_PER_STAGE="${IXCC_STAGE1_WORKERS:-4}"
BOOT_OPT_FLAG="${IXCC_BOOTSTRAP_OPT:---no-opt}"

while [[ $# -gt 0 ]]; do
    case "$1" in
        --force)          FORCE=1; shift ;;
        --bootstrap)      BOOTSTRAP=1; shift ;;
        --verify-bench)   VERIFY_BENCH=1; shift ;;
        --workdir)        WORKDIR="$2"; shift 2 ;;
        --ix-compile)     IX_COMPILE_OVERRIDE="$2"; shift 2 ;;
        --stage1-jobs)    STAGE1_JOBS="$2"; shift 2 ;;
        --bootstrap-jobs) BOOTSTRAP_JOBS="$2"; shift 2 ;;
        -h|--help)
            sed -n '4,44p' "$0"
            exit 0
            ;;
        *)
            echo "error: unknown option '$1'" >&2
            exit 2
            ;;
    esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
IXCC_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
REPO_ROOT="$(cd "$IXCC_DIR/.." && pwd)"
SELFHOST_SRC="$SCRIPT_DIR/selfhost"

IXCC_BIN="${IXCC_BIN:-$IXCC_DIR/.lake/build/bin/ixcc}"
if [[ -n "$IX_COMPILE_OVERRIDE" ]]; then
    IX_COMPILE_BIN="$IX_COMPILE_OVERRIDE"
    IX_COMPILE_MODE="ix-compile"
elif [[ -x "$REPO_ROOT/.lake/build/bin/ix-compile" ]]; then
    IX_COMPILE_BIN="$REPO_ROOT/.lake/build/bin/ix-compile"
    IX_COMPILE_MODE="ix-compile"
elif [[ -x "$REPO_ROOT/.lake/build/bin/ix" ]]; then
    IX_COMPILE_BIN="$REPO_ROOT/.lake/build/bin/ix"
    IX_COMPILE_MODE="ix"
else
    echo "error: missing ix-compile / ix binary (pass --ix-compile PATH or run 'lake build ix-compile')" >&2
    exit 1
fi

BUILD="${WORKDIR:-$IXCC_DIR/.lake/build/selfhost}"
OUT_DIR="$BUILD/bin"
GEN1_BIN="$OUT_DIR/ixcc-gen1"
mkdir -p "$BUILD" "$OUT_DIR"

if [[ ! -x "$IXCC_BIN" ]]; then
    echo "=== Building host Stage-0 ixcc ==="
    (cd "$IXCC_DIR" && lake build ixcc)
fi

echo "=== Building IxCCSelfHost and IxCC.Nat.Proof.LibEqns (--wfail) ==="
(cd "$IXCC_DIR" && lake build IxCCSelfHost IxCC.Nat.Proof.LibEqns --wfail)

IXCC_LP="$(cd "$IXCC_DIR" && lake env printenv LEAN_PATH)"
SYS_LP="$(cd "$IXCC_DIR" && lake env lean --print-libdir)"
MERGED_LP="${IXCC_LP}:${SYS_LP}"

STAGE_NAMES=(
    ixon autohints readconsts natlib tblprim tbleqn srcrel erase
    anfconv anfshr anfspec defun narrow firlow firopt shapebox shapeboxp
    ownplan ownplanarr ptreq arrcons rtlir liroptloc liroptsa1 liroptsa2 liroptsb
    select1 select2 select3 regalloc emit exe
)
STAGE_MODS=(
    StageIxonDecode StageAutoHints StageReadConsts StageNatLibCheck
    StageSrcTablePrim StageSrcTableEqn StageSrcRel StageErase
    StageAnfConvert StageAnfShrink StageAnfSpec StageDefun StageDefunNarrow
    StageFirLower StageFirOpt StageShapeBox StageShapeBoxPacked
    StageOwnPlan StageOwnPlanArr StagePtrEq StageArrConsume
    StageRtLir StageLirOptLocal StageLirOptStructA StageLirOptStructA StageLirOptStructB
    StageSelect StageSelect StageSelect StageRegAlloc StageEmit StageExe
)
STAGE_ROOTS=(
    IxCC.Bootstrap.SelfHost.StageIxonDecode.stageIxonDecodeRun
    IxCC.Bootstrap.SelfHost.StageAutoHints.stageAutoHintsRun
    IxCC.Bootstrap.SelfHost.StageReadConsts.stageReadConstsRun
    IxCC.Bootstrap.SelfHost.StageNatLibCheck.stageNatLibCheckRun
    IxCC.Bootstrap.SelfHost.StageSrcTablePrim.stageSrcTablePrimRun
    IxCC.Bootstrap.SelfHost.StageSrcTableEqn.stageSrcTableEqnRun
    IxCC.Bootstrap.SelfHost.StageSrcRel.stageSrcRelRun
    IxCC.Bootstrap.SelfHost.StageErase.stageEraseRun
    IxCC.Bootstrap.SelfHost.StageAnfConvert.stageAnfConvertRun
    IxCC.Bootstrap.SelfHost.StageAnfShrink.stageAnfShrinkRun
    IxCC.Bootstrap.SelfHost.StageAnfSpec.stageAnfSpecRun
    IxCC.Bootstrap.SelfHost.StageDefun.stageDefunRun
    IxCC.Bootstrap.SelfHost.StageDefunNarrow.stageDefunNarrowRun
    IxCC.Bootstrap.SelfHost.StageFirLower.stageFirLowerRun
    IxCC.Bootstrap.SelfHost.StageFirOpt.stageFirOptRun
    IxCC.Bootstrap.SelfHost.StageShapeBox.stageShapeBoxRun
    IxCC.Bootstrap.SelfHost.StageShapeBoxPacked.stageShapeBoxPackedRun
    IxCC.Bootstrap.SelfHost.StageOwnPlan.stageOwnPlanRun
    IxCC.Bootstrap.SelfHost.StageOwnPlanArr.stageOwnPlanArrRun
    IxCC.Bootstrap.SelfHost.StagePtrEq.stagePtrEqRun
    IxCC.Bootstrap.SelfHost.StageArrConsume.stageArrConsumeRun
    IxCC.Bootstrap.SelfHost.StageRtLir.stageRtLirRun
    IxCC.Bootstrap.SelfHost.StageLirOptLocal.stageLirOptLocalRun
    IxCC.Bootstrap.SelfHost.StageLirOptStructA.stageLirOptStructA1Run
    IxCC.Bootstrap.SelfHost.StageLirOptStructA.stageLirOptStructA2Run
    IxCC.Bootstrap.SelfHost.StageLirOptStructB.stageLirOptStructBRun
    IxCC.Bootstrap.SelfHost.StageSelect.stageSelectRun
    IxCC.Bootstrap.SelfHost.StageSelect.stageSelectSimdRun
    IxCC.Bootstrap.SelfHost.StageSelect.stageSelectSchedRun
    IxCC.Bootstrap.SelfHost.StageRegAlloc.stageRegAllocRun
    IxCC.Bootstrap.SelfHost.StageEmit.stageEmitRun
    IxCC.Bootstrap.SelfHost.StageExe.stageExeRun
)
NUM_STAGES="${#STAGE_NAMES[@]}"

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

run_ix_freeze() {
    local consts="$1"
    local out_ixe="$2"
    local root_lean="$3"
    if [[ "$IX_COMPILE_MODE" == "ix-compile" ]]; then
        (cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" "$IX_COMPILE_BIN" --no-build \
            --consts "$consts" --equations --out "$out_ixe" "$root_lean")
    else
        (cd "$REPO_ROOT" && LEAN_PATH="$MERGED_LP" "$IX_COMPILE_BIN" compile --no-build \
            --consts "$consts" --equations --out "$out_ixe" "$root_lean")
    fi
}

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
    phdrs="$(readelf -hlW "$bin")"
    if printf '%s\n' "$phdrs" | grep -Eq '^[[:space:]]*(INTERP|DYNAMIC)[[:space:]]'; then
        echo "FAIL: $bin contains PT_INTERP or PT_DYNAMIC!" >&2
        printf '%s\n' "$phdrs" >&2
        rm -f "$bin"
        exit 1
    fi
    if printf '%s\n' "$phdrs" | grep -Eq '^[[:space:]]*LOAD[[:space:]].*[[:space:]]RWE[[:space:]]'; then
        echo "FAIL: $bin violates W^X (found RWE PT_LOAD segment)!" >&2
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
    echo "  [ELF OK] $bin: $(stat -c%s "$bin") bytes, W^X clean, 0 PT_INTERP, 0 PT_DYNAMIC, static zero-libc"
}

compute_b2m16() {
    (cd "$IXCC_DIR" && lake env lean --run "$SCRIPT_DIR/b2m16sum.lean" "$@")
}

if [[ "$FORCE" -eq 1 ]]; then
    rm -f "$BUILD"/stage*.ixe "$BUILD"/gen1_stage*_raw.o "$BUILD"/gen1_stage*.o "$BUILD"/gen1_stage*.log "$BUILD"/gen1_stage*.rss
fi

DIRTY_EXPORT=()
for ((i = 0; i < NUM_STAGES; i++)); do
    sname="${STAGE_NAMES[$i]}"
    smod="${STAGE_MODS[$i]}"
    ixe="$BUILD/stage${i}_${sname}.ixe"
    olean="$IXCC_DIR/.lake/build/lib/lean/IxCC/Bootstrap/SelfHost/${smod}.olean"
    if [[ "$FORCE" -eq 1 || ! -f "$ixe" || "$olean" -nt "$ixe" ]]; then
        DIRTY_EXPORT+=("$i")
    fi
done

# 1. Export dirty/missing stage .ixe closures in parallel.
if [[ "${#DIRTY_EXPORT[@]}" -gt 0 ]]; then
    TMP_ROOT_DIR="$(mktemp -d)"
    trap 'rm -rf "$TMP_ROOT_DIR"' EXIT

    echo "=== 1. Exporting ${#DIRTY_EXPORT[@]}/${NUM_STAGES} stage .ixe closures in parallel (up to ${STAGE1_JOBS} jobs) ==="
    t_exp0="$(date +%s)"
    export_pids=()
    exp_running=0
    exp_fail=0
    for i in "${DIRTY_EXPORT[@]}"; do
        sname="${STAGE_NAMES[$i]}"
        smod="${STAGE_MODS[$i]}"
        sroot="${STAGE_ROOTS[$i]}"
        root_lean="$TMP_ROOT_DIR/BuildStage${i}.lean"
        cat > "$root_lean" <<EOF
import IxCC.Bootstrap.SelfHost.${smod}
import IxCC.Nat.Proof.LibEqns
EOF
        const_arr=("$sroot" "${NAT_CONSTS[@]}")
        consts="$(IFS=,; echo "${const_arr[*]}")"
        (
            run_ix_freeze "$consts" "$BUILD/stage${i}_${sname}.ixe" "$root_lean"
        ) &
        export_pids+=($!)
        exp_running=$((exp_running + 1))
        if [[ "$exp_running" -ge "$STAGE1_JOBS" ]]; then
            if ! wait -n; then exp_fail=1; fi
            exp_running=$((exp_running - 1))
        fi
    done
    for pid in "${export_pids[@]}"; do
        if ! wait "$pid"; then
            exp_fail=1
        fi
    done
    if [[ "$exp_fail" -ne 0 ]]; then
        echo "FAIL: one or more stage .ixe exports failed" >&2
        exit 1
    fi
    echo "  Exported ${#DIRTY_EXPORT[@]} stage .ixe files in $(( $(date +%s) - t_exp0 ))s"
fi

DIRTY_COMPILE=()
for ((i = 0; i < NUM_STAGES; i++)); do
    sname="${STAGE_NAMES[$i]}"
    raw_o="$BUILD/gen1_stage${i}_raw.o"
    ixe="$BUILD/stage${i}_${sname}.ixe"
    if [[ "$FORCE" -eq 1 || ! -f "$raw_o" || "$ixe" -nt "$raw_o" || "$IXCC_BIN" -nt "$raw_o" ]]; then
        DIRTY_COMPILE+=("$i")
    fi
done

# 2. Stage 0 -> Gen 1: compile dirty/missing stage .ixe -> .o via Stage-0 Lean ixcc.
if [[ "${#DIRTY_COMPILE[@]}" -gt 0 ]]; then
    echo "=== 2. Stage 0 -> Gen 1: Compiling ${#DIRTY_COMPILE[@]}/${NUM_STAGES} stage .ixe -> .o (${STAGE1_JOBS} jobs, ${WORKERS_PER_STAGE} workers/stage) ==="
    t_s10="$(date +%s)"
    compile_pids=()
    s1_running=0
    s1_fail=0
    for i in "${DIRTY_COMPILE[@]}"; do
        sname="${STAGE_NAMES[$i]}"
        sroot="${STAGE_ROOTS[$i]}"
        rm -f "$BUILD/gen1_stage${i}_raw.o" "$BUILD/gen1_stage${i}.o" "$BUILD/gen1_stage${i}.log" "$BUILD/gen1_stage${i}.rss"
        (
            t0="$(date +%s)"
            if ! /usr/bin/time -f "maxrss_kb=%M" -o "$BUILD/gen1_stage${i}.rss" \
                "$IXCC_BIN" compile --replay-only --no-opt \
                --workers "$WORKERS_PER_STAGE" \
                --max-total-bytes 400000000 \
                --max-records 400000 \
                --max-blobs 150000 \
                --max-record-bytes 4194304 \
                --root "$sroot" \
                "$BUILD/stage${i}_${sname}.ixe" \
                -o "$BUILD/gen1_stage${i}_raw.o" --stats \
                > "$BUILD/gen1_stage${i}.log" 2>&1; then
                echo "  [gen1 stage${i}_${sname}] FAILED after $(( $(date +%s) - t0 ))s:" >&2
                cat "$BUILD/gen1_stage${i}.log" | sed 's/^/    /' >&2
                exit 1
            fi
            rss="$(cat "$BUILD/gen1_stage${i}.rss" 2>/dev/null || echo maxrss_kb=0)"
            echo "  [gen1 stage${i}_${sname}] $(( $(date +%s) - t0 ))s, $(stat -c%s "$BUILD/gen1_stage${i}_raw.o")B, ${rss}"
        ) &
        compile_pids+=($!)
        s1_running=$((s1_running + 1))
        if [[ "$s1_running" -ge "$STAGE1_JOBS" ]]; then
            if ! wait -n; then s1_fail=1; fi
            s1_running=$((s1_running - 1))
        fi
    done
    for pid in "${compile_pids[@]}"; do
        if ! wait "$pid"; then s1_fail=1; fi
    done
    if [[ "$s1_fail" -ne 0 ]]; then
        echo "FAIL: Stage 0 -> Gen 1 had stage failures" >&2
        exit 1
    fi
    GEN1_WALL=$(( $(date +%s) - t_s10 ))
    GEN1_PEAK_KB="$(awk -F= '{if($2+0>m)m=$2+0} END{print m+0}' "$BUILD"/gen1_stage*.rss)"
    echo "  Stage 0 -> Gen 1 compile step (${#DIRTY_COMPILE[@]} stages): wall=${GEN1_WALL}s, max_stage_rss=${GEN1_PEAK_KB} KiB"
fi

NEED_LINK_GEN1="$FORCE"
if [[ ! -x "$GEN1_BIN" || "${#DIRTY_COMPILE[@]}" -gt 0 ]]; then
    NEED_LINK_GEN1=1
fi
for src in "$SELFHOST_SRC/nolibc/start_x86_64.S" "$SELFHOST_SRC/nolibc/nolibc_pthread.c" \
           "$SELFHOST_SRC/nolibc/nolibc_libc.c" "$SELFHOST_SRC/trampoline.S" \
           "$SELFHOST_SRC/native_ixcc_cli.c"; do
    if [[ "$src" -nt "$GEN1_BIN" ]]; then
        NEED_LINK_GEN1=1
    fi
done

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

if [[ "$NEED_LINK_GEN1" -eq 1 ]]; then
    # 3. Verify zero undefined symbols & prefix stage objects.
    echo "=== 3. Verifying 0 undefined symbols & prefixing Gen-1 stage objects ==="
    GEN1_OBJS=()
    for ((i = 0; i < NUM_STAGES; i++)); do
        verify_zero_undefs "$BUILD/gen1_stage${i}_raw.o"
        objcopy --prefix-symbols="st${i}_" "$BUILD/gen1_stage${i}_raw.o" "$BUILD/gen1_stage${i}.o"
        GEN1_OBJS+=("$BUILD/gen1_stage${i}.o")
    done

    # 4. Compile freestanding zero-libc host objects.
    echo "=== 4. Compiling freestanding zero-libc C11/ASM host objects ==="
    GCC_INC="$(cc -print-file-name=include)"
    NOLIBC_CFLAGS=(
        -nostdinc -isystem "$GCC_INC"
        -I"$SELFHOST_SRC/nolibc/include"
        -I"$SELFHOST_SRC/nolibc"
        -I"$SELFHOST_SRC"
        -ffreestanding -fno-pie -fno-pic -fno-stack-protector -fno-builtin
        -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=0
        -DIXOS_NOLIBC
        -O2 -Wall -Wextra -Werror
    )
    cc -x assembler-with-cpp -DIXOS_NOLIBC -c "$SELFHOST_SRC/nolibc/start_x86_64.S" -o "$BUILD/start_x86_64.o"
    cc "${NOLIBC_CFLAGS[@]}" -c "$SELFHOST_SRC/nolibc/nolibc_pthread.c" -o "$BUILD/nolibc_pthread.o"
    cc "${NOLIBC_CFLAGS[@]}" -c "$SELFHOST_SRC/nolibc/nolibc_libc.c" -o "$BUILD/nolibc_libc.o"
    cc -x assembler-with-cpp -DIXOS_NOLIBC -c "$SELFHOST_SRC/trampoline.S" -o "$BUILD/trampoline.o"
    cc "${NOLIBC_CFLAGS[@]}" -c "$SELFHOST_SRC/native_ixcc_cli.c" -o "$BUILD/native_ixcc_cli.o"

    echo "=== 5. Linking static zero-libc Gen 1 ($GEN1_BIN) ==="
    link_ixcc_native "$GEN1_BIN" "${GEN1_OBJS[@]}"
    verify_static_elf "$GEN1_BIN"
else
    verify_static_elf "$GEN1_BIN"
fi

SELF_BIN="$GEN1_BIN"
if [[ -x "$OUT_DIR/ixcc-gen2" && ! "$GEN1_BIN" -nt "$OUT_DIR/ixcc-gen2" ]]; then
    SELF_BIN="$OUT_DIR/ixcc-gen2"
fi

# 6. Optional full Gen 1 -> Gen 2 -> Gen 3 bit-for-bit fixpoint verification!
if [[ "$BOOTSTRAP" -eq 1 ]]; then
    echo ""
    echo "=== 6. GEN 1 -> GEN 2 -> GEN 3 SELF-HOSTING FIXPOINT (ZERO LEAN, ZERO LIBC) ==="
    BOOT_DIR="$BUILD/bootstrap"
    rm -rf "$BOOT_DIR"
    mkdir -p "$BOOT_DIR"

    run_self_gen() {
        local compiler="$1"
        local label="$2"
        local prefix="$3"
        echo "  --- ${label}: compiling ${NUM_STAGES} stages (${BOOTSTRAP_JOBS} jobs, ${BOOT_OPT_FLAG}) ---"
        local t_all0="$(date +%s)"
        local pids=()
        local running=0
        local fail=0
        for ((i = 0; i < NUM_STAGES; i++)); do
            local sname="${STAGE_NAMES[$i]}"
            local sroot="${STAGE_ROOTS[$i]}"
            (
                local t0="$(date +%s)"
                if ! /usr/bin/time -f "maxrss_kb=%M" -o "$BOOT_DIR/${prefix}_stage${i}.rss" \
                    "$compiler" compile --replay-only "$BOOT_OPT_FLAG" \
                    --root "$sroot" \
                    "$BUILD/stage${i}_${sname}.ixe" \
                    -o "$BOOT_DIR/${prefix}_stage${i}_raw.o" --stats \
                    > "$BOOT_DIR/${prefix}_stage${i}.log" 2>&1; then
                    echo "    [${label} stage${i}_${sname}] FAILED after $(( $(date +%s) - t0 ))s:" >&2
                    cat "$BOOT_DIR/${prefix}_stage${i}.log" | sed 's/^/      /' >&2
                    exit 1
                fi
                local rss
                rss="$(cat "$BOOT_DIR/${prefix}_stage${i}.rss" 2>/dev/null || echo maxrss_kb=0)"
                echo "    [${label} stage${i}_${sname}] $(( $(date +%s) - t0 ))s, $(stat -c%s "$BOOT_DIR/${prefix}_stage${i}_raw.o")B, ${rss}"
            ) &
            pids+=($!)
            running=$((running + 1))
            if [[ "$running" -ge "$BOOTSTRAP_JOBS" ]]; then
                if ! wait -n; then fail=1; fi
                running=$((running - 1))
            fi
        done
        for pid in "${pids[@]}"; do
            if ! wait "$pid"; then fail=1; fi
        done
        if [[ "$fail" -ne 0 ]]; then
            echo "FAIL: ${label} had stage failures" >&2
            exit 1
        fi
        local wall=$(( $(date +%s) - t_all0 ))
        local peak_kb
        peak_kb="$(awk -F= '{if($2+0>m)m=$2+0} END{print m+0}' "$BOOT_DIR/${prefix}_stage"*.rss)"
        echo "  --- ${label} complete: wall=${wall}s, max_stage_rss=${peak_kb} KiB ---"
        local objs=()
        for ((i = 0; i < NUM_STAGES; i++)); do
            verify_zero_undefs "$BOOT_DIR/${prefix}_stage${i}_raw.o"
            objcopy --prefix-symbols="st${i}_" \
                "$BOOT_DIR/${prefix}_stage${i}_raw.o" \
                "$BOOT_DIR/${prefix}_stage${i}.o"
            objs+=("$BOOT_DIR/${prefix}_stage${i}.o")
        done
        link_ixcc_native "$OUT_DIR/ixcc-${prefix}" "${objs[@]}"
        verify_static_elf "$OUT_DIR/ixcc-${prefix}"
    }

    run_self_gen "$GEN1_BIN" "Gen 1 -> Gen 2" "gen2"
    if cmp -s "$GEN1_BIN" "$OUT_DIR/ixcc-gen2"; then
        echo "  NOTE: Gen 1 == Gen 2 directly! Still verifying Gen 2 -> Gen 3 for Stage 2 == Stage 3 confirmation."
    fi
    run_self_gen "$OUT_DIR/ixcc-gen2" "Gen 2 -> Gen 3" "gen3"

    echo "  --- Verifying 100% BIT-FOR-BIT Gen 2 == Gen 3 Fixpoint (${NUM_STAGES}/${NUM_STAGES} stages + ELF) ---"
    for ((i = 0; i < NUM_STAGES; i++)); do
        cmp "$BOOT_DIR/gen2_stage${i}_raw.o" "$BOOT_DIR/gen3_stage${i}_raw.o"
    done
    echo "  PASS: cmp gen2_stage{0..$((NUM_STAGES - 1))}_raw.o == gen3_stage{0..$((NUM_STAGES - 1))}_raw.o (${NUM_STAGES}/${NUM_STAGES}, 0 diff!)"
    cmp "$OUT_DIR/ixcc-gen2" "$OUT_DIR/ixcc-gen3"
    echo "  PASS: cmp ixcc-gen2 == ixcc-gen3 ($(stat -c%s "$OUT_DIR/ixcc-gen2") bytes, 0 diff!)"
    echo "  --- SHA-256 Digests ---"
    sha256sum "$GEN1_BIN" "$OUT_DIR/ixcc-gen2" "$OUT_DIR/ixcc-gen3"
    echo "  --- 64-byte B2M16 Digests ---"
    compute_b2m16 "$GEN1_BIN" "$OUT_DIR/ixcc-gen2" "$OUT_DIR/ixcc-gen3"
    SELF_BIN="$OUT_DIR/ixcc-gen2"
fi

# 7. Optional live end-to-end benchmark & Mode 0x03 verification using self-hosted binary!
if [[ "$VERIFY_BENCH" -eq 1 ]]; then
    echo ""
    echo "=== 7. LIVE END-TO-END FUNCTIONAL VERIFICATION ($SELF_BIN) ==="
    VDIR="$BUILD/verify_bench"
    rm -rf "$VDIR"
    mkdir -p "$VDIR"

    check_note_root_parity() {
        local host_obj="$1"
        local self_obj="$2"
        # Compare .note.ixcc domain + root kind + 64-byte B2M16 rootAddr (first 116 bytes of .note.ixcc).
        local h_hex s_hex
        h_hex="$(readelf -x .note.ixcc "$host_obj" | awk '/^  0x/{printf "%s%s%s%s", $2,$3,$4,$5}' | cut -c1-232)"
        s_hex="$(readelf -x .note.ixcc "$self_obj" | awk '/^  0x/{printf "%s%s%s%s", $2,$3,$4,$5}' | cut -c1-232)"
        if [[ -z "$h_hex" || "$h_hex" != "$s_hex" ]]; then
            echo "FAIL: .note.ixcc 64-byte B2M16 provenance root mismatch between $host_obj and $self_obj!" >&2
            exit 1
        fi
        diff -u <(nm --defined-only "$host_obj" | awk '{print $3}' | sort) \
                <(nm --defined-only "$self_obj" | awk '{print $3}' | sort)
    }

    # 7a. `fib` (K1) — freeze Fib.lean on 0.6.0 B2M16, compare self-hosted vs host ixcc, run live, verify Mode 0x03!
    echo "  --- Benchmark 1: fib (K1) ---"
    FIB_WRAP="$VDIR/FibWrap.lean"
    cat > "$FIB_WRAP" <<EOF
import IxCC.Nat.Proof.LibEqns
EOF
    cat "$IXCC_DIR/benchmarks/fixtures/fib/Fib.lean" >> "$FIB_WRAP"
    fib_consts=("entry" "${NAT_CONSTS[@]}")
    fib_csv="$(IFS=,; echo "${fib_consts[*]}")"
    run_ix_freeze "$fib_csv" "$VDIR/fib.ixe" "$FIB_WRAP"
    "$IXCC_BIN" compile "$VDIR/fib.ixe" --root entry --replay-only --no-embed-cert --opt --workers 16 --max-total-bytes 400000000 --max-records 400000 --max-blobs 150000 --max-record-bytes 4194304 -o "$VDIR/fib_host.o" --exe "$VDIR/fib_host.elf"
    "$SELF_BIN" compile "$VDIR/fib.ixe" --root entry --opt -o "$VDIR/fib_self.o" --exe "$VDIR/fib_self.elf" --stats
    verify_zero_undefs "$VDIR/fib_self.o"
    verify_static_elf "$VDIR/fib_self.elf"
    check_note_root_parity "$VDIR/fib_host.o" "$VDIR/fib_self.o"
    fib_host25="$("$VDIR/fib_host.elf" 25)"
    fib_self25="$("$VDIR/fib_self.elf" 25)"
    [[ "$fib_self25" == "75025" && "$fib_self25" == "$fib_host25" ]] || { echo "FAIL: fib 25 self='$fib_self25' host='$fib_host25' expected 75025" >&2; exit 1; }
    fib_host40="$("$VDIR/fib_host.elf" 40)"
    fib_self40="$("$VDIR/fib_self.elf" 40)"
    [[ "$fib_self40" == "102334155" && "$fib_self40" == "$fib_host40" ]] || { echo "FAIL: fib 40 self='$fib_self40' host='$fib_host40' expected 102334155" >&2; exit 1; }
    echo "  PASS: fib (--opt) self-hosted == host runtime BIT-EXACT + B2M16 provenance & symbol table match (.o $(stat -c%s "$VDIR/fib_self.o")B vs host $(stat -c%s "$VDIR/fib_host.o")B, --exe $(stat -c%s "$VDIR/fib_self.elf")B), fib(25)=75025, fib(40)=102334155"

    # Mode 0x03 grounded executable + verify-exe for fib:
    "$IXCC_BIN" compile "$VDIR/fib.ixe" --root entry --grounded --opt --workers 16 --max-total-bytes 400000000 --max-records 400000 --max-blobs 150000 --max-record-bytes 4194304 --exe "$VDIR/fib_mode03.elf"
    "$IXCC_BIN" verify-exe "$VDIR/fib_mode03.elf" --workers 16 --max-total-bytes 400000000 --max-records 400000 --max-blobs 150000 --max-record-bytes 4194304 --stats
    fib_m03_25="$("$VDIR/fib_mode03.elf" 25)"
    fib_m03_40="$("$VDIR/fib_mode03.elf" 40)"
    [[ "$fib_m03_25" == "$fib_self25" && "$fib_m03_40" == "$fib_self40" ]] || { echo "FAIL: fib Mode 0x03 output mismatch" >&2; exit 1; }
    echo "  PASS: fib Mode 0x03 verify-exe PASS ($(stat -c%s "$VDIR/fib_mode03.elf")B) + live output BIT-EXACT with self-hosted ixcc-gen2!"

    # 7b. `big-mul` (K5) — freeze BigMul.lean, compare self-hosted vs host ixcc, run live, verify Mode 0x03!
    echo "  --- Benchmark 2: big-mul (K5 arbitrary-precision Nat) ---"
    BIGMUL_WRAP="$VDIR/BigMulWrap.lean"
    cat > "$BIGMUL_WRAP" <<EOF
import IxCC.Nat.Proof.LibEqns
EOF
    cat "$IXCC_DIR/benchmarks/fixtures/big-mul/BigMul.lean" >> "$BIGMUL_WRAP"
    bm_consts=("entry" "${NAT_CONSTS[@]}")
    bm_csv="$(IFS=,; echo "${bm_consts[*]}")"
    run_ix_freeze "$bm_csv" "$VDIR/big_mul.ixe" "$BIGMUL_WRAP"
    "$IXCC_BIN" compile "$VDIR/big_mul.ixe" --root entry --replay-only --no-embed-cert --opt --workers 16 --max-total-bytes 400000000 --max-records 400000 --max-blobs 150000 --max-record-bytes 4194304 -o "$VDIR/bigmul_host.o" --exe "$VDIR/bigmul_host.elf"
    "$SELF_BIN" compile "$VDIR/big_mul.ixe" --root entry --opt -o "$VDIR/bigmul_self.o" --exe "$VDIR/bigmul_self.elf" --stats
    verify_zero_undefs "$VDIR/bigmul_self.o"
    verify_static_elf "$VDIR/bigmul_self.elf"
    check_note_root_parity "$VDIR/bigmul_host.o" "$VDIR/bigmul_self.o"
    bm_host_t="$("$VDIR/bigmul_host.elf" 64 20)"
    bm_self_t="$("$VDIR/bigmul_self.elf" 64 20)"
    [[ "$bm_self_t" == "4095851138526" && "$bm_self_t" == "$bm_host_t" ]] || { echo "FAIL: big-mul 64 20 self='$bm_self_t' host='$bm_host_t' expected 4095851138526" >&2; exit 1; }
    bm_host_b="$("$VDIR/bigmul_host.elf" 2048 300)"
    bm_self_b="$("$VDIR/bigmul_self.elf" 2048 300)"
    [[ "$bm_self_b" == "131071645818446" && "$bm_self_b" == "$bm_host_b" ]] || { echo "FAIL: big-mul 2048 300 self='$bm_self_b' host='$bm_host_b' expected 131071645818446" >&2; exit 1; }
    echo "  PASS: big-mul (--opt) self-hosted == host runtime BIT-EXACT + B2M16 provenance & symbol table match (.o $(stat -c%s "$VDIR/bigmul_self.o")B vs host $(stat -c%s "$VDIR/bigmul_host.o")B, --exe $(stat -c%s "$VDIR/bigmul_self.elf")B), test=4095851138526, bench=131071645818446"

    "$IXCC_BIN" compile "$VDIR/big_mul.ixe" --root entry --grounded --opt --workers 16 --max-total-bytes 400000000 --max-records 400000 --max-blobs 150000 --max-record-bytes 4194304 --exe "$VDIR/bigmul_mode03.elf"
    "$IXCC_BIN" verify-exe "$VDIR/bigmul_mode03.elf" --workers 16 --max-total-bytes 400000000 --max-records 400000 --max-blobs 150000 --max-record-bytes 4194304 --stats
    bm_m03_t="$("$VDIR/bigmul_mode03.elf" 64 20)"
    bm_m03_b="$("$VDIR/bigmul_mode03.elf" 2048 300)"
    [[ "$bm_m03_t" == "$bm_self_t" && "$bm_m03_b" == "$bm_self_b" ]] || { echo "FAIL: big-mul Mode 0x03 output mismatch" >&2; exit 1; }
    echo "  PASS: big-mul Mode 0x03 verify-exe PASS ($(stat -c%s "$VDIR/bigmul_mode03.elf")B) + live output BIT-EXACT with self-hosted ixcc-gen2!"
fi
