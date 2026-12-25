#!/usr/bin/env bash
set -euo pipefail

# End-to-end Stage 1 IxOS demonstration & verification script:
#   1. Compiles `hello_sip.c` -> `hello.ixsip` + zero-libc static Linux `hello.elf` and runs it
#   2. Verifies fail-closed rejection of forbidden external symbols in `ixos-compile pack`
#   3. Compiles multi-entrypoint `multicore_ipc_sip.c` -> `ipc_demo.ixsip` (4 entrypoints)
#   4. Verifies production fail-closed `ixosd` rejects unsigned `.ixsip` without `--dev-allow-unsigned`
#   5. Launches the living multi-core `ixosd` daemon (`--cores 4`) backed by verified Lean Monitor
#   6. Loads both `.ixsip` images (testing content-addressed deduplication on reload!)
#   7. Runs `hello_main` inside `ixosd`, then zero-copy Producer + Consumer (`FROZEN` + `OWNED`)
#   8. Spawns 6 concurrent cooperative `spinner` SIPs across 4 CPU cores + live `ps` snapshot
#   9. Spawns `holder` (holds 3 slabs), forcibly kills it via `ixosctl kill`, verifies 0 leaked slabs
#  10. Cleanly shuts down `ixosd`

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
DAEMON="${IXOSD_BIN:-$BIN/ixosd}"
TMP="$(mktemp -d /tmp/ixos-demo.XXXXXX)"
SOCK="$TMP/ixosd.sock"
PROD_SOCK="$TMP/ixosd-prod.sock"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$BIN/ixosctl" --socket "$SOCK" shutdown >/dev/null 2>&1 || \
        "$BIN/ixosctl" --socket "$PROD_SOCK" shutdown >/dev/null 2>&1 || \
        kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE -I $ROOT/tender"

echo "=== 1. Compile hello_sip.c -> .ixsip + standalone static Linux ELF64 ==="
HELLO_ADDR="1111111111111111111111111111111111111111111111111111111111111111"
cc -c $CFLAGS "$ROOT/demos/hello_sip.c" -o "$TMP/hello.o"
"$BIN/ixos-compile" pack "$TMP/hello.o" -o "$TMP/hello.ixsip" \
    --entry "hello_main=$HELLO_ADDR:monadic" \
    --standalone-elf "$TMP/hello.elf"
"$BIN/ixos-compile" inspect "$TMP/hello.ixsip"

echo ""
echo "=== 2. Execute standalone zero-libc ELF64 directly on Linux ==="
file "$TMP/hello.elf" || true
"$TMP/hello.elf"

echo ""
echo "=== 3. Negative control: packager rejects forbidden libc call (fail-closed) ==="
cat > "$TMP/bad_sip.c" <<'EOF'
extern int puts(const char *s);
int bad_entry(void) { return puts("forbidden"); }
EOF
cc -c $CFLAGS "$TMP/bad_sip.c" -o "$TMP/bad_sip.o"
if "$BIN/ixos-compile" pack "$TMP/bad_sip.o" -o "$TMP/bad.ixsip" --entry bad_entry 2>"$TMP/bad.err"; then
    echo "FAIL: packager accepted forbidden symbol!"
    exit 1
fi
echo "OK fail-closed packager rejected forbidden symbol: $(cat "$TMP/bad.err")"

echo ""
echo "=== 4. Compile multi-entrypoint multicore_ipc_sip.c -> .ixsip (4 entrypoints) ==="
PROD_ADDR="2222222222222222222222222222222222222222222222222222222222222201"
CONS_ADDR="2222222222222222222222222222222222222222222222222222222222222202"
SPIN_ADDR="2222222222222222222222222222222222222222222222222222222222222203"
HOLD_ADDR="2222222222222222222222222222222222222222222222222222222222222204"
PKT_TYPE="00000000000000aa00000000000000bb00000000000000cc00000000000000dd"

cc -c $CFLAGS "$ROOT/demos/multicore_ipc_sip.c" -o "$TMP/ipc_demo.o"
"$BIN/ixos-compile" pack "$TMP/ipc_demo.o" -o "$TMP/ipc_demo.ixsip" \
    --entry "producer=$PROD_ADDR:monadic" \
    --entry "consumer=$CONS_ADDR:monadic" \
    --entry "spinner=$SPIN_ADDR:monadic" \
    --entry "holder=$HOLD_ADDR:monadic"
"$BIN/ixos-compile" inspect "$TMP/ipc_demo.ixsip"

echo ""
echo "=== 5. Negative control: default production ixosd rejects unsigned .ixsip ==="
"$DAEMON" --cores 2 --slabs 16 --socket "$PROD_SOCK" &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$PROD_SOCK" ]] && break; sleep 0.05; done
if "$BIN/ixosctl" --socket "$PROD_SOCK" load "$TMP/hello.ixsip"; then
    echo "FAIL: production ixosd accepted unsigned .ixsip!"
    exit 1
fi
"$BIN/ixosctl" --socket "$PROD_SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

echo ""
echo "=== 6. Start living multi-core ixosd daemon (4 CPU cores, 64 slabs) ==="
DAEMON_LOG="$TMP/daemon.log"
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK" --dev-allow-unsigned > >(tee "$DAEMON_LOG") 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done

"$BIN/ixosctl" --socket "$SOCK" ping
"$BIN/ixosctl" --socket "$SOCK" account 1000 32 100
"$BIN/ixosctl" --socket "$SOCK" load "$TMP/hello.ixsip"
"$BIN/ixosctl" --socket "$SOCK" load "$TMP/ipc_demo.ixsip"
echo "--- Reloading same ipc_demo.ixsip (should deduplicate!) ---"
"$BIN/ixosctl" --socket "$SOCK" load "$TMP/ipc_demo.ixsip"
"$BIN/ixosctl" --socket "$SOCK" lookup "$PROD_ADDR"

echo ""
echo "=== 7. Run hello_main inside ixosd (exact same .ixsip that ran standalone!) ==="
"$BIN/ixosctl" --socket "$SOCK" spawn 0 "$HELLO_ADDR"
sleep 0.2

echo ""
echo "=== 8. Run zero-copy Producer + Consumer over Chan a_T ==="
"$BIN/ixosctl" --socket "$SOCK" spawn-pair 0 "$PROD_ADDR" "$CONS_ADDR" "$PKT_TYPE" 8
sleep 0.3

echo ""
echo "=== 9. Spawn 6 concurrent cooperative spinner SIPs across 4 CPU cores ==="
for i in 1 2 3 4 5 6; do
    "$BIN/ixosctl" --socket "$SOCK" spawn 0 "$SPIN_ADDR" "$i" 4 >/dev/null
done
sleep 0.03
echo "--- Live PS snapshot while spinners are running/runnable across 4 cores ---"
"$BIN/ixosctl" --socket "$SOCK" ps
sleep 0.8

echo ""
echo "=== 10. Test typed ixos_spawn_typed (positive + adversarial) & dynamic ixos_open_chan ==="
TPARENT_ADDR="6666666666666666666666666666666666666666666666666666666666660001"
TWORKER_ADDR="6666666666666666666666666666666666666666666666666666666666660002"
CFG_TYPE="000000000000d001000000000000000000000000000000000000000000000001"
U64_TYPE="000000000000d002000000000000000000000000000000000000000000000002"
cc -c $CFLAGS "$ROOT/demos/typed_spawn_sip.c" -o "$TMP/typed_spawn.o"
"$BIN/ixos-compile" pack "$TMP/typed_spawn.o" -o "$TMP/typed_spawn.ixsip" \
    --entry "typed_parent=$TPARENT_ADDR:monadic" \
    --entry "typed_worker=$TWORKER_ADDR:monadic" \
    --param "frozen:$CFG_TYPE" \
    --param "word:$U64_TYPE"
"$BIN/ixosctl" --socket "$SOCK" load "$TMP/typed_spawn.ixsip"
"$BIN/ixosctl" --socket "$SOCK" spawn 0 "$TPARENT_ADDR" 0
sleep 0.25

echo ""
echo "=== 11. Test forcible ixosctl kill + isolated slab reclamation ==="
HOLD_OUT=$("$BIN/ixosctl" --socket "$SOCK" spawn 0 "$HOLD_ADDR")
echo "$HOLD_OUT"
HOLD_SID=$(echo "$HOLD_OUT" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')
sleep 0.1
echo "--- MEMSTAT while holder holds 3 slabs (1 ctx + 2 allocated) ---"
"$BIN/ixosctl" --socket "$SOCK" memstat
"$BIN/ixosctl" --socket "$SOCK" kill "$HOLD_SID"
sleep 0.1

echo ""
echo "=== 12. Final PS & MEMSTAT (asserting 0 leaked slabs and 0 live arenas!) ==="
"$BIN/ixosctl" --socket "$SOCK" ps
MEM=$("$BIN/ixosctl" --socket "$SOCK" memstat)
echo "$MEM"
if [[ "$MEM" != *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* ]]; then
    echo "FAIL: expected all 64 slabs reclaimed with 0 leaks! Got: $MEM"
    exit 1
fi

echo ""
echo "=== 13. Clean daemon shutdown & output assertions ==="
"$BIN/ixosctl" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

for expected in \
    'text="ZERO-COPY FROZEN DATA (PF_R)"' \
    'mutated="!UNIQUE OWNED SLAB TRANSFER"' \
    "typed_parent: rejected wrong-type & wrong-arity" \
    'text="ZERO-COPY TYPED SPAWN CONFIG (PF_R)" word=42' \
    "dynamic ixos_open_chan="; do
    if ! grep -Fq "$expected" "$DAEMON_LOG"; then
        echo "FAIL: missing expected output: $expected"
        exit 1
    fi
done
echo "=== ALL LIVE STAGE 1 DEMOS & NEGATIVE CONTROLS PASSED ==="
