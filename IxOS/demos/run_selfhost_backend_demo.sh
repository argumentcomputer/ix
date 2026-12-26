#!/usr/bin/env bash
set -euo pipefail

# Self-Hosted Compiler-Backend Live In-OS Pure-Ix Packer SIP Demo (`run_selfhost_backend_demo.sh`)
#
# Usage:
#   bash IxOS/demos/run_selfhost_backend_demo.sh
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd bash IxOS/demos/run_selfhost_backend_demo.sh
#
# Proves end-to-end on 4-core static zero-libc `ixosd-native --mount <dir>`:
#   1. Compiles a 100% pure-Ix target actor (`IxPackerMod.ixTargetActorStep`) to a relocatable
#      x86-64 ELF64 object (`target_actor.o`, ZERO `NatLib`, ZERO libc) and places ONLY
#      `target_actor.o` inside the host `--mount` directory (NO `target_actor.ixsip`!).
#   2. Compiles the 100% pure-Ix In-OS Packer SIP (`IxPackerMod.ixElfPackStep` using
#      `IxOS.ElfPackSip` + `IxOS.ElfPack.packElfList` + `IxOS.Fs`, ZERO C, ZERO `NatLib`)
#      and a pure-Ix `FsAction.readBytesAll` smoke actor (`IxPackerMod.ixReadBytesCheckStep`).
#   3. Smoke-tests `IxOS.Fs.FsAction.readBytesAll` / `readBytesDone` live over `DirCap`
#      (`actor-log tag=955 v0=<objBytes> v1=<chunks>`) with 0 leaked slabs.
#   4. Launches `ix-elfpack.ixsip` live inside `ixosd-native --mount` wired to `linux_fs_sip`:
#      - Reads `target_actor.o` in 4,093-byte chunks over `DirCap` (`tag=952`), cloning each
#        `PF_R` chunk into local actor memory so `held_arenas` stays ≤ 1;
#      - Packs `target_actor.o` entirely inside the SIP's multi-slab heap via pure-Ix
#        `IxOS.ElfPack.packElfList` + `encodeImageFast` (`tag=953`);
#      - Writes `target_actor.ixsip` back to `--mount` over `DirCap`;
#      - Streams the exact same freshly packed chunks directly into the live Monitor via
#        `stageCodeChunk` (`tag=954`), admitting `ixTargetActorStep` into the Function Registry;
#      - Spawns the freshly packed `ixTargetActorStep` live via `spawnTyped` inside the SAME
#        `ixosd-native` instance (`actor-log tag=951 v0=42 v1=7`), receives `42` over a typed
#        channel, cleanly stops the FS SIP, and logs `actor-log tag=950 v0=1 v1=42`!
#   5. Verifies 0 leaked slabs (`free == totalSlabs`) and exact bit-for-bit `cmp` parity
#      between the in-OS packed `$MNT/target_actor.ixsip` and host `ixos-compile` output!

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
IX="$REPO_ROOT/.lake/build/bin/ix"
CTL="$BIN/ixosctl"
DAEMON="${IXOSD_BIN:-$BIN/ixosd-native}"

if [[ -n "${IXCC_BIN:-}" ]]; then
    IXCC="$IXCC_BIN"
elif [[ -x "$BIN/ixcc-native" ]]; then
    IXCC="$BIN/ixcc-native"
else
    IXCC="$REPO_ROOT/IxCC/.lake/build/bin/ixcc"
fi

if [[ -n "${IXOS_COMPILE_BIN:-}" ]]; then
    PACK="$IXOS_COMPILE_BIN"
elif [[ -x "$BIN/ixos-compile-native" ]]; then
    PACK="$BIN/ixos-compile-native"
else
    PACK="$BIN/ixos-compile"
fi

if [[ ! -x "$IX" || ! -x "$IXCC" ]]; then
    echo "error: build ix and ixcc first (lake build ix && lake -d IxCC build ixcc)" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" ]]; then
    echo "error: build ixos-compile and ixosctl first (lake -d IxOS build ixos-compile ixosctl)" >&2
    exit 1
fi
if [[ ! -x "$DAEMON" ]]; then
    echo "error: missing daemon binary $DAEMON (build via IxOS/scripts/build_native_ixosd.sh or set IXOSD_BIN)" >&2
    exit 1
fi

echo "=== Toolchain ==="
echo "  ix:           $IX"
echo "  ixcc:         $IXCC"
echo "  ixos-compile: $PACK"
echo "  ixosd:        $DAEMON"

TMP="$(mktemp -d /tmp/ixos-selfhost-packsip.XXXXXX)"
MNT="$TMP/host_mount"
SOCK="$TMP/ixosd.sock"
DAEMON_LOG="$TMP/daemon.log"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

mkdir -p "$MNT"

# Helper: run `ix compile` with optional IXOS_EXTRA_LEAN_PATH prepended ahead of `lake env`.
run_ix_compile() {
    local lean_src="$1"
    shift
    if [[ -n "${IXOS_EXTRA_LEAN_PATH:-}" ]]; then
        local base_lp scratch_src
        base_lp="$(lake -d "$ROOT" env printenv LEAN_PATH)"
        scratch_src="$TMP/$(basename "$lean_src")"
        cp "$lean_src" "$scratch_src"
        (cd "$TMP" && LEAN_PATH="${IXOS_EXTRA_LEAN_PATH}:${base_lp}" "$IX" compile "$@" "$scratch_src")
    else
        lake -d "$ROOT" env "$IX" compile "$@" "$lean_src"
    fi
}

# Verify `nm -u <obj>` contains ONLY `ixos_slab_alloc` and `ixos_yield` (ZERO NatLib, ZERO libc!).
check_zero_natlib_nm() {
    local obj="$1"
    local undef
    undef="$(nm -u "$obj" | awk '{print $NF}' | sort -u)"
    echo "  nm -u $(basename "$obj"): $(echo "$undef" | tr '\n' ' ')"
    while IFS= read -r sym; do
        [[ -z "$sym" ]] && continue
        if [[ "$sym" != "ixos_slab_alloc" && "$sym" != "ixos_yield" ]]; then
            echo "FAIL: unexpected external symbol '$sym' in $obj (expected ONLY ixos_slab_alloc / ixos_yield)!" >&2
            exit 1
        fi
    done <<< "$undef"
}

# Real α-invariant 256-bit Ixon v5 type hashes (matching `IxOS.Fs` / `IxOS.Abi`)
FS_REQ_T="0f22d48242134e756cd13da950e3dd121464c03bff1d9573bf884d990321a644"
FS_RESP_T="cf4df866a540dd59515d77fa53174b505d133c0dd60d5a052e2e609b9e5bcd45"
NAT_T="000000000000f503000000000000000000000000000000000000000000000003"

# Well-known entrypoint addresses (matching `IxOS.ElfPackSip` & `linux_fs_sip`)
FS_SERVER_ADDR="000000000000f500000000000000000000000000000000000000000000000001"
PACKER_ADDR="4444444444444444444444444444444444444444444444444444444444440020"
TARGET_ADDR="4444444444444444444444444444444444444444444444444444444444440021"
READCHK_ADDR="4444444444444444444444444444444444444444444444444444444444440022"

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -I$ROOT/tender"

echo ""
echo "=== 1. Compile Stage 1 Linux FS Driver SIP -> linux_fs.ixsip ==="
cc -c $CFLAGS "$ROOT/demos/linux_fs_sip.c" -o "$TMP/linux_fs.o"
"$PACK" pack "$TMP/linux_fs.o" -o "$TMP/linux_fs.ixsip" \
    --entry "linux_fs_main=${FS_SERVER_ADDR}:monadic"

echo ""
echo "=== 2. Compile 100% Pure-Ix Target Actor -> target_actor.o (ZERO C, ZERO NatLib!) ==="
run_ix_compile "$ROOT/demos/IxPackerApps.lean" --no-build \
    --consts IxPackerMod.ixTargetActorStep --equations \
    --out "$TMP/target_actor.ixe" >/dev/null
"$IXCC" compile --ixos --replay-only "$TMP/target_actor.ixe" \
    --root IxPackerMod.ixTargetActorStep \
    -o "$TMP/target_actor.o" --stats
check_zero_natlib_nm "$TMP/target_actor.o"
TARGET_OBJ_BYTES="$(stat -c%s "$TMP/target_actor.o")"
echo "  target_actor.o = ${TARGET_OBJ_BYTES} bytes"

# Host reference pack ONLY for post-run bit-for-bit `cmp` verification (NEVER loaded into ixosd!)
"$PACK" pack "$TMP/target_actor.o" -o "$TMP/target_actor_ref.ixsip" --init cx_init \
    --entry "cx_IxPackerMod_ixTargetActorStep.placed=${TARGET_ADDR}:actor" \
    --param "chan-send:${NAT_T}"
if [[ -x "$BIN/ixos-compile-native" && -x "$BIN/ixos-compile" ]]; then
    "$BIN/ixos-compile" pack "$TMP/target_actor.o" -o "$TMP/target_actor_lean.ixsip" --init cx_init \
        --entry "cx_IxPackerMod_ixTargetActorStep.placed=${TARGET_ADDR}:actor" \
        --param "chan-send:${NAT_T}" >/dev/null
    cmp -s "$TMP/target_actor_ref.ixsip" "$TMP/target_actor_lean.ixsip"
    echo "  PASS: ixos-compile-native matches Lean ixos-compile bit-for-bit on target_actor.o!"
fi

echo ""
echo "=== 3. Compile 100% Pure-Ix FsAction.readBytesAll Smoke Actor -> ix_readcheck.ixsip ==="
run_ix_compile "$ROOT/demos/IxPackerApps.lean" --no-build \
    --consts IxPackerMod.ixReadBytesCheckStep --equations \
    --out "$TMP/ix_readcheck.ixe" >/dev/null
"$IXCC" compile --ixos --replay-only "$TMP/ix_readcheck.ixe" \
    --root IxPackerMod.ixReadBytesCheckStep \
    -o "$TMP/ix_readcheck.o" --stats
check_zero_natlib_nm "$TMP/ix_readcheck.o"
"$PACK" pack "$TMP/ix_readcheck.o" -o "$TMP/ix_readcheck.ixsip" --init cx_init \
    --entry "cx_IxPackerMod_ixReadBytesCheckStep.placed=${READCHK_ADDR}:actor"

echo ""
echo "=== 4. Compile 100% Pure-Ix In-OS Packer SIP -> ix_packer.o -> ix_packer.ixsip (ZERO C, ZERO NatLib!) ==="
run_ix_compile "$ROOT/demos/IxPackerApps.lean" --no-build \
    --consts IxPackerMod.ixElfPackStep --equations \
    --out "$TMP/ix_packer.ixe" >/dev/null
"$IXCC" compile --ixos --replay-only "$TMP/ix_packer.ixe" \
    --root IxPackerMod.ixElfPackStep \
    -o "$TMP/ix_packer.o" --stats
check_zero_natlib_nm "$TMP/ix_packer.o"
"$PACK" pack "$TMP/ix_packer.o" -o "$TMP/ix_packer.ixsip" --init cx_init \
    --entry "cx_IxPackerMod_ixElfPackStep.placed=${PACKER_ADDR}:actor"
echo "  ix_packer.o     = $(stat -c%s "$TMP/ix_packer.o") bytes"
echo "  ix_packer.ixsip = $(stat -c%s "$TMP/ix_packer.ixsip") bytes"

echo ""
echo "=== 5. Populate --mount With ONLY target_actor.o & Boot 4-Core $(basename "$DAEMON") ==="
cp "$TMP/target_actor.o" "$MNT/target_actor.o"
[[ ! -e "$MNT/target_actor.ixsip" ]]

SLABS="${IXOS_DEMO_SLABS:-64}"
QUOTA="$((SLABS - 8))"
"$DAEMON" --cores 4 --slabs "$SLABS" --mount "$MNT" --socket "$SOCK" --dev-allow-unsigned \
    > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!

for _ in $(seq 1 60); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK" ]]; then
    echo "FAIL: daemon did not open control socket $SOCK" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" account 1000 "$QUOTA" 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/linux_fs.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_readcheck.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_packer.ixsip" >/dev/null

echo ""
echo "=== 6. Smoke-Test IxOS.Fs.FsAction.readBytesAll Live Over DirCap ==="
"$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
    "$READCHK_ADDR" "$FS_SERVER_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4

for _ in $(seq 1 100); do
    if ! "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
        break
    fi
    sleep 0.1
done
MEM_A="$("$CTL" --socket "$SOCK" memstat)"
echo "  after readBytesAll smoke: $MEM_A"
if [[ "$MEM_A" != *"OK MEMSTAT totalSlabs=${SLABS} free=${SLABS} private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: slab leak after readBytesAll smoke! Got: $MEM_A" >&2
    exit 1
fi

echo ""
echo "=== 7. Run Live In-OS Pure-Ix Packer SIP (read .o -> pack -> write .ixsip -> stageCodeChunk -> spawnTyped!) ==="
"$CTL" --socket "$SOCK" spawn-fs-bidir 0 \
    "$PACKER_ADDR" "$FS_SERVER_ADDR" "$FS_REQ_T" "$FS_RESP_T" 4

for _ in $(seq 1 200); do
    if ! "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
        break
    fi
    sleep 0.1
done

echo ""
echo "=== 8. Final PS, MEMSTAT, Trace & Bit-for-Bit cmp Verification ==="
"$CTL" --socket "$SOCK" ps
MEM="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM"
if [[ "$MEM" != *"OK MEMSTAT totalSlabs=${SLABS} free=${SLABS} private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected 0 leaked slabs! Got: $MEM" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

if grep -Fq "actor-log tag=959" "$DAEMON_LOG"; then
    echo "FAIL: ix-elfpack reported an error (tag=959)!" >&2
    grep -F "actor-log tag=959" "$DAEMON_LOG" >&2
    exit 1
fi

EXPECTED_CHUNKS="$(( (TARGET_OBJ_BYTES + 4092) / 4093 ))"
REF_SIP_BYTES="$(stat -c%s "$TMP/target_actor_ref.ixsip")"
EXPECTED_SIP_CHUNKS="$(( (REF_SIP_BYTES + 4092) / 4093 ))"

for expected in \
    "actor-log tag=955 v0=${TARGET_OBJ_BYTES} v1=${EXPECTED_CHUNKS}" \
    "actor-log tag=952 v0=${TARGET_OBJ_BYTES} v1=${EXPECTED_CHUNKS}" \
    "actor-log tag=953 v0=${REF_SIP_BYTES} v1=${EXPECTED_SIP_CHUNKS}" \
    "actor-log tag=954 " \
    "actor-log tag=951 v0=42 v1=7" \
    "actor-log tag=950 v0=1 v1=42"; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected live in-OS packer output: $expected" >&2
        exit 1
    fi
done

if [[ ! -f "$MNT/target_actor.ixsip" ]]; then
    echo "FAIL: in-OS packer did not write $MNT/target_actor.ixsip!" >&2
    exit 1
fi

cmp "$MNT/target_actor.ixsip" "$TMP/target_actor_ref.ixsip"
echo "  PASS: cmp $MNT/target_actor.ixsip == target_actor_ref.ixsip (${REF_SIP_BYTES} bytes, BIT-FOR-BIT IDENTICAL!)"
"$PACK" inspect "$MNT/target_actor.ixsip"

echo ""
echo "=== LIVE IN-OS PURE-IX PACKER SIP & SELF-HOSTED BACKEND DEMO PASSED (0 LEAKED SLABS, BIT-FOR-BIT PARITY) ==="
