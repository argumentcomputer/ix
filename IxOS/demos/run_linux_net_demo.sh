#!/usr/bin/env bash
set -euo pipefail

# Stage 1 Capability-Confined Linux Networking SIP Demo (`run_linux_net_demo.sh`)
#
# Demonstrates the complete Stage 1 Linux Networking architecture end-to-end on 4-core `ixosd`:
#   1. Isolated Linux Network Driver SIP (`linux_net_sip.c`) holding the Monitor's UNIQUE
#      `netHolder` `IoCap` (`--net-loopback`), speaking the canonical native `IxCC` heap ABI
#      (`NetReq`/`NetResp`) with round-robin `ixos_ipc_recv_any` multiplexing and live
#      Monitor-enforced TX DMA slab pinning (`IXOS_IO_NET_PIN_SLAB` / `IXOS_IO_NET_UNPIN_SLAB`).
#   2. Multi-SIP TCP Echo + HTTP/1.1 Server/Client & UDP Ping/Pong Datagram Exchange across
#      isolated SIPs, plus single-port connect-only attenuated `NetCap` minting via
#      `ixos_open_chan_peer` and typed delegation via `ixos_spawn_typed`.
#   3. Adversarial security controls (all MUST fail closed!):
#      - Confined worker attempting TCP_LISTEN / UDP_BIND without capability bits -> -EPERM;
#      - Confined worker attempting wrong-port or non-loopback (8.8.8.8) connect -> -EACCES;
#      - Confined worker attempting capability amplification (mask/port/quota) -> -EPERM;
#      - Confined worker attempting cross-client socket hijack (`CLOSE(listen_id)`) -> -EPERM;
#      - Confined worker attempting non-root `QUIT` -> -EPERM;
#      - Root orchestrator attempting non-loopback `8.8.8.8:80` under `--net-loopback` -> -EACCES;
#      - Rogue SIP attempting direct `ixos_io(IXOS_IO_NET_INFO/TCP_LISTEN/PIN_SLAB)` -> -EPERM;
#      - Concurrent duplicate `ixosctl spawn-net` while `hold_net_main` holds `netHolder` -> rejected;
#      - Clean exit & forcible `ixosctl kill` both revoke `netHolder` and reclaim 64/64 slabs!
#   4. Per-process network virtualization (Test E):
#      - Exact same `net_orchestrator_main` + `net_worker_main` binary (`net_clients.ixsip`)
#        wired via plain `spawn-bidir` (ZERO `netHolder`!) to `virt_net_sip.c`, a pure-IPC
#        in-memory virtual loopback TCP + UDP switch!
#   5. Host `--net-port-range 20000:20050` enforcement (Test F) and mid-connection client
#      `ixosctl kill` automatic OS socket reclamation on `-104` channel EOF (Test G).

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="$ROOT/.lake/build/bin"
CTL="$BIN/ixosctl"

if [[ -n "${IXOS_COMPILE_BIN:-}" ]]; then
    PACK="$IXOS_COMPILE_BIN"
elif [[ -x "$BIN/ixos-compile-native" ]]; then
    PACK="$BIN/ixos-compile-native"
else
    PACK="$BIN/ixos-compile"
fi

if [[ -n "${IXOSD_BIN:-}" ]]; then
    DAEMON="$IXOSD_BIN"
elif [[ -x "$BIN/ixosd-native" ]]; then
    DAEMON="$BIN/ixosd-native"
else
    DAEMON="$BIN/ixosd"
fi

TMP="$(mktemp -d /tmp/ixos-linux-net.XXXXXX)"
DAEMON_PID=""
DAEMON2_PID=""

cleanup() {
    if [[ -n "$DAEMON2_PID" ]] && kill -0 "$DAEMON2_PID" 2>/dev/null; then
        "$CTL" --socket "$TMP/ixosd2.sock" shutdown >/dev/null 2>&1 || kill "$DAEMON2_PID" 2>/dev/null || true
        wait "$DAEMON2_PID" 2>/dev/null || true
    fi
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$TMP/ixosd.sock" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -Werror -Wframe-larger-than=2048 -I$ROOT/tender"

echo "=== 1. Compile Linux Net Driver SIP, Virtual Switch Net SIP & Client/Adversarial SIPs -> .ixsip ==="
cc -c $CFLAGS "$ROOT/demos/linux_net_sip.c" -o "$TMP/linux_net.o"
cc -c $CFLAGS "$ROOT/demos/virt_net_sip.c"  -o "$TMP/virt_net.o"
cc -c $CFLAGS "$ROOT/demos/net_demo_sips.c" -o "$TMP/net_clients.o"

# Pinned 256-bit protocol type hashes matching `IxOS/tender/ixos_net_abi.h` and `IxOS/IxOS/Net.lean`
NET_REQ_T="dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f"
NET_RESP_T="224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60"
NAT_WORD_T="0000000000007e03000000000000000000000000000000000000000000000003"

NET_SERVER_ADDR="0000000000007e00000000000000000000000000000000000000000000000001"
NET_WORKER_ADDR="0000000000007e00000000000000000000000000000000000000000000000002"
ROGUE_NET_ADDR="0000000000007e00000000000000000000000000000000000000000000000003"
NET_ORCH_ADDR="0000000000007e00000000000000000000000000000000000000000000000004"
HOLD_NET_ADDR="0000000000007e00000000000000000000000000000000000000000000000005"
VIRT_NET_ADDR="0000000000007e00000000000000000000000000000000000000000000000006"
NET_PORT_RANGE_ADDR="0000000000007e00000000000000000000000000000000000000000000000007"
NET_KILL_ORCH_ADDR="0000000000007e00000000000000000000000000000000000000000000000008"
NET_KILL_VICTIM_ADDR="0000000000007e00000000000000000000000000000000000000000000000009"

"$PACK" pack "$TMP/linux_net.o" -o "$TMP/linux_net.ixsip" \
    --entry "linux_net_main=${NET_SERVER_ADDR}:monadic" \
    --entry "hold_net_main=${HOLD_NET_ADDR}:monadic"

"$PACK" pack "$TMP/virt_net.o" -o "$TMP/virt_net.ixsip" \
    --entry "virt_net_main=${VIRT_NET_ADDR}:monadic"

"$PACK" pack "$TMP/net_clients.o" -o "$TMP/net_clients.ixsip" \
    --entry "net_orchestrator_main=${NET_ORCH_ADDR}:monadic" \
    --entry "net_worker_main=${NET_WORKER_ADDR}:monadic" \
    --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
    --param "word:${NAT_WORD_T}" --param "word:${NAT_WORD_T}" \
    --param "chan-send:${NAT_WORD_T}" \
    --entry "rogue_net_main=${ROGUE_NET_ADDR}:monadic" \
    --entry "net_port_range_main=${NET_PORT_RANGE_ADDR}:monadic" \
    --entry "net_kill_cleanup_orch_main=${NET_KILL_ORCH_ADDR}:monadic" \
    --entry "net_kill_victim_main=${NET_KILL_VICTIM_ADDR}:monadic" \
    --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
    --param "chan-send:${NAT_WORD_T}"

echo ""
echo "=== 2. Boot 4-core ixosd with --net-loopback & load SIP modules ==="
SOCK="$TMP/ixosd.sock"
LOG="$TMP/ixosd.log"
"$DAEMON" --cores 4 --slabs 64 --net-loopback --socket "$SOCK" --dev-allow-unsigned >"$LOG" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCK" account 1000 48 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/linux_net.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/virt_net.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/net_clients.ixsip" >/dev/null

echo ""
echo "=== 3. Test A: TCP Echo, HTTP/1.1, Attenuated Worker, UDP, DMA Pin & Rogue Direct I/O ==="
"$CTL" --socket "$SOCK" spawn-net-bidir 0 "$NET_ORCH_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
"$CTL" --socket "$SOCK" spawn 0 "$ROGUE_NET_ADDR"

for _ in $(seq 1 150); do
    if grep -q "NET_DMA_PIN_OK" "$LOG" && \
       grep -q "NET_WORKER_OK" "$LOG" && \
       grep -q "NET_ORCHESTRATOR_OK" "$LOG" && \
       grep -q "ROGUE_NET_DIRECT_IO_BLOCKED" "$LOG"; then
        break
    fi
    sleep 0.1
done

cat "$LOG"
grep -q "NET_DMA_PIN_OK" "$LOG"
grep -q "NET_WORKER_OK" "$LOG"
grep -q "NET_ORCHESTRATOR_OK" "$LOG"
grep -q "ROGUE_NET_DIRECT_IO_BLOCKED" "$LOG"

echo ""
echo "=== 4. Test B & C: Clean-exit netHolder revocation + unique netHolder enforcement ==="
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done
"$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"

SP_NET1="$("$CTL" --socket "$SOCK" spawn-net 0 "$HOLD_NET_ADDR")"
echo "  first spawn-net (after clean exit revoked old holder): $SP_NET1"
echo "$SP_NET1" | grep -q "^OK SPAWNNET "
HOLD_SID="$(echo "$SP_NET1" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')"
[[ -n "$HOLD_SID" ]]

SP_NET2="$("$CTL" --socket "$SOCK" spawn-net 0 "$HOLD_NET_ADDR" || true)"
echo "  second concurrent spawn-net (MUST fail closed):        $SP_NET2"
echo "$SP_NET2" | grep -q "^ERR"

echo ""
echo "=== 5. Test D: Kill revocation of netHolder + full 64/64 slab reclamation ==="
"$CTL" --socket "$SOCK" kill "$HOLD_SID" >/dev/null
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done
"$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"

SP_NET3="$("$CTL" --socket "$SOCK" spawn-net 0 "$HOLD_NET_ADDR")"
echo "  third spawn-net (after kill revoked holder):           $SP_NET3"
echo "$SP_NET3" | grep -q "^OK SPAWNNET "
HOLD_SID2="$(echo "$SP_NET3" | sed -n 's/.*sip=\([0-9]*\).*/\1/p')"
[[ -n "$HOLD_SID2" ]]

"$CTL" --socket "$SOCK" kill "$HOLD_SID2" >/dev/null
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done

echo ""
echo "=== 6. Test E: Zero-Kernel Virtual Switch Net SIP (spawn-bidir, ZERO netHolder!) ==="
LOG_E_START=$(( $(wc -l < "$LOG") + 1 ))
"$CTL" --socket "$SOCK" spawn-bidir 0 "$NET_ORCH_ADDR" "$VIRT_NET_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8

for _ in $(seq 1 150); do
    if tail -n +"$LOG_E_START" "$LOG" | grep -q "VIRT_NET_SWITCH_OK" && \
       tail -n +"$LOG_E_START" "$LOG" | grep -q "NET_WORKER_OK" && \
       tail -n +"$LOG_E_START" "$LOG" | grep -q "NET_ORCHESTRATOR_OK"; then
        break
    fi
    sleep 0.1
done

tail -n +"$LOG_E_START" "$LOG"
tail -n +"$LOG_E_START" "$LOG" | grep -q "VIRT_NET_SWITCH_OK"
tail -n +"$LOG_E_START" "$LOG" | grep -q "NET_WORKER_OK"
tail -n +"$LOG_E_START" "$LOG" | grep -q "NET_ORCHESTRATOR_OK"

for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done
MEM_E_OUT="$("$CTL" --socket "$SOCK" memstat)"
echo "$MEM_E_OUT"
echo "$MEM_E_OUT" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "$MEM_E_OUT" | grep -q "netDma=0"

echo ""
echo "=== 7. Test F: Host --net-port-range 20000:20050 Policy Enforcement ==="
SOCK2="$TMP/ixosd2.sock"
LOG2="$TMP/ixosd2.log"
"$DAEMON" --cores 2 --slabs 32 --net-loopback --net-port-range 20000:20050 \
    --socket "$SOCK2" --dev-allow-unsigned >"$LOG2" 2>&1 &
DAEMON2_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK2" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCK2" account 1000 24 100 >/dev/null
"$CTL" --socket "$SOCK2" load "$TMP/linux_net.ixsip"   >/dev/null
"$CTL" --socket "$SOCK2" load "$TMP/net_clients.ixsip" >/dev/null

"$CTL" --socket "$SOCK2" spawn-net-bidir 0 "$NET_PORT_RANGE_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8

for _ in $(seq 1 150); do
    if grep -q "NET_PORT_RANGE_OK" "$LOG2"; then break; fi
    sleep 0.1
done

cat "$LOG2"
grep -q "NET_PORT_RANGE_OK" "$LOG2"

for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK2" memstat | grep -q "free=32 private=0"; then break; fi
    sleep 0.05
done
MEM2_OUT="$("$CTL" --socket "$SOCK2" memstat)"
echo "$MEM2_OUT"
echo "$MEM2_OUT" | grep -q "totalSlabs=32 free=32 private=0 frozen=0 inTransit=0 arenas=0"
echo "$MEM2_OUT" | grep -q "netDma=0"

"$CTL" --socket "$SOCK2" shutdown >/dev/null
wait "$DAEMON2_PID" 2>/dev/null || true
DAEMON2_PID=""

echo ""
echo "=== 8. Test G: Mid-Connection Client Kill & Automatic OS Socket Reclamation ==="
LOG_G_START=$(( $(wc -l < "$LOG") + 1 ))
"$CTL" --socket "$SOCK" spawn-net-bidir 0 "$NET_KILL_ORCH_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8

for _ in $(seq 1 150); do
    if tail -n +"$LOG_G_START" "$LOG" | grep -q "NET_KILL_VICTIM_READY"; then break; fi
    sleep 0.05
done
tail -n +"$LOG_G_START" "$LOG" | grep -q "NET_KILL_VICTIM_READY"

PS_G="$("$CTL" --socket "$SOCK" ps)"
VICTIM_SID="$(echo "$PS_G" | grep "entry=${NET_KILL_VICTIM_ADDR}" | grep -v "exited\|killed" | sed -n 's/.*sip=\([0-9]*\).*/\1/p' | head -n 1)"
echo "  killing live net_kill_victim_main SIP: sip=$VICTIM_SID"
[[ -n "$VICTIM_SID" ]]
"$CTL" --socket "$SOCK" kill "$VICTIM_SID"

for _ in $(seq 1 150); do
    if tail -n +"$LOG_G_START" "$LOG" | grep -q "NET_KILL_AUTO_CLEANUP_OK"; then break; fi
    sleep 0.05
done

tail -n +"$LOG_G_START" "$LOG"
tail -n +"$LOG_G_START" "$LOG" | grep -q "NET_KILL_AUTO_CLEANUP_OK"

for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done

echo ""
echo "=== 9. Final PS & MEMSTAT Verification ==="
PS_OUT="$("$CTL" --socket "$SOCK" ps)"
MEM_OUT="$("$CTL" --socket "$SOCK" memstat)"
echo "$PS_OUT"
echo "$MEM_OUT"

echo "$MEM_OUT" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "$MEM_OUT" | grep -q "netDma=0"

echo ""
echo "=== STAGE 1 LINUX NETWORKING, VIRTUAL SWITCH, PORT-RANGE, KILL-CLEANUP & ADVERSARIAL DEMO PASSED ==="
