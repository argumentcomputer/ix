#!/usr/bin/env bash
set -euo pipefail

# 100% Pure-Ix Capability Networking Actors + Real Ixon v5 Hash Pinning Live E2E Demo
#
# Usage:
#   bash IxOS/demos/run_ixos_net_pure_demo.sh
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_ixos_net_pure_demo.sh
#
# Demonstrates:
#   1. Live verification of ALL 6 real α-invariant 256-bit Ixon v5 protocol type hashes
#      (`NetReq`, `NetResp`, `DnsResolveReq`, `DnsResolveResp`, `TlsProxyReq`, `TlsProxyResp`)
#      directly via `ix-compile` / `ix compile --report`.
#   2. Compilation of ALL 7 pure-Ix network actors in `IxNetApps.lean` via
#      `ix-compile` -> `ixcc compile --ixos --replay-only` -> `ixos-compile pack`
#      (ZERO C and ZERO `NatLib` in any application SIP!).
#   3. Live execution of the 100% pure-Ix UDP Echo actor (`ixNetUdpEchoStep`) AND the
#      100% pure-Ix HTTP/1.1 Server + strictly attenuated single-port connect-only
#      HTTP/1.1 Client (`ixNetHttpServerStep` -> `mintCap` -> `spawnTyped` ->
#      `ixNetHttpClientStep`) against BOTH:
#        - `linux_net_sip` (`spawn-net-bidir`, real Linux loopback sockets + DMA slab pinning), and
#        - zero-`IoCap` `virt_net_sip` (plain `spawn-bidir`, ZERO `netHolder`, pure in-memory switch!).
#   4. Strict `actor-log` payload/checksum assertions + zero-leak `memstat` (`free=64`, `netDma=0`).

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"

IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
IX_COMPILE_ARGS=(compile)
if [[ ! -x "$IX_BIN" && -x "$REPO_ROOT/.lake/build/bin/ix-compile" ]]; then
    IX_BIN="$REPO_ROOT/.lake/build/bin/ix-compile"
    IX_COMPILE_ARGS=()
fi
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

if [[ -n "${IXOSD_BIN:-}" ]]; then
    DAEMON="$IXOSD_BIN"
elif [[ -x "$BIN/ixosd-native" ]]; then
    DAEMON="$BIN/ixosd-native"
else
    DAEMON="$BIN/ixosd"
fi
CTL="$BIN/ixosctl"

if [[ ! -x "$IX_BIN" ]]; then
    echo "error: missing ix or ix-compile (run 'lake build ix-compile' or 'lake build ix' from repo root)" >&2
    exit 1
fi
if [[ ! -x "$IXCC" ]]; then
    echo "error: missing $IXCC (run 'lake -d IxCC build ixcc')" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" ]]; then
    echo "error: build ixos-compile and ixosctl first (lake -d IxOS build ixos-compile ixosctl)" >&2
    exit 1
fi
if [[ ! -x "$DAEMON" ]]; then
    echo "error: missing daemon binary $DAEMON (build via 'lake -d IxOS build ixosd' or set IXOSD_BIN)" >&2
    exit 1
fi

TMP="$(mktemp -d /tmp/ixos-net-pure.XXXXXX)"
SOCK="$TMP/ixosd.sock"
LOG="$TMP/ixosd.log"
DAEMON_PID=""

cleanup() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

# Exact real α-invariant 256-bit Ixon v5 protocol type hashes (matching `IxOS.Abi`,
# `IxOS.Net`, `IxOS.NetResolver`, `IxOS.NetCrypto`, and `IxOS/tender/ixos_net_abi.h`)
NET_REQ_T="dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f"
NET_RESP_T="224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60"
DNS_REQ_T="38ba00a191973e73890f4ba462669089db9b1b0548763d18152d2a138f9719b5"
DNS_RESP_T="4aff945a2e910fd9e34f2af3390a44998c3dbb2eb0bcfb00d57846e40ef61e94"
TLS_REQ_T="ef3cd0cc5f727f4d9d2c8d6d8d34211e8bd3a0eba58cdcf165ea94e02d042943"
TLS_RESP_T="9b49f946aeecea597f3a23835698d642ede6d8461fc144b5bfe4d6893f2e1072"
STREAM_T="c65c047146d953c843359237a630fad3e3d8f21b65641f64efb4ee26fd04b024"
STREAM_CFG_T="6deaf21b6a778d7dfc76b0002d2241b9431dba8fad511b727e90712a1be81285"
NAT_T="000000000000f503000000000000000000000000000000000000000000000003"

# Well-known driver & pure-Ix app entrypoint addresses (matching `IxOS.Abi`)
NET_SERVER_ADDR="0000000000007e00000000000000000000000000000000000000000000000001"
VIRT_NET_ADDR="0000000000007e00000000000000000000000000000000000000000000000006"

IX_NET_HTTP_CLIENT_ADDR="000000000000a801000000000000000000000000000000000000000000000001"
IX_NET_HTTP_SERVER_ADDR="000000000000a801000000000000000000000000000000000000000000000002"
IX_NET_STREAM_SRC_ADDR="000000000000a801000000000000000000000000000000000000000000000003"
IX_NET_STREAM_SINK_ADDR="000000000000a801000000000000000000000000000000000000000000000004"
IX_NET_DNS_CLIENT_ADDR="000000000000a801000000000000000000000000000000000000000000000005"
IX_NET_CRYPTO_APP_ADDR="000000000000a801000000000000000000000000000000000000000000000006"
IX_NET_UDP_ECHO_ADDR="000000000000a801000000000000000000000000000000000000000000000007"

extract_root_hex() {
    tr -d '\n\r ' < "$1" | sed -n 's/.*"root":"\([0-9a-f]\{64\}\)[0-9a-f]*".*/\1/p' | head -n 1
}

wait_quiescent() {
    for _ in $(seq 1 150); do
        if ! "$CTL" --socket "$SOCK" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
            break
        fi
        sleep 0.05
    done
}

assert_zero_leaks() {
    local mem
    for _ in $(seq 1 50); do
        mem="$("$CTL" --socket "$SOCK" memstat)"
        if [[ "$mem" == *"totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"* && \
              "$mem" == *"netDma=0"* ]]; then
            echo "  $mem"
            return 0
        fi
        sleep 0.05
    done
    echo "FAIL: expected 0 leaked slabs and netDma=0! Got: $mem" >&2
    exit 1
}

echo "=== 1. Verify ALL 6 Real α-Invariant 256-Bit Ixon v5 Network Protocol Type Hashes ==="
for pair in \
    "IxOS.Net.NetReq:${NET_REQ_T}" \
    "IxOS.Net.NetResp:${NET_RESP_T}" \
    "IxOS.NetResolver.DnsResolveReq:${DNS_REQ_T}" \
    "IxOS.NetResolver.DnsResolveResp:${DNS_RESP_T}" \
    "IxOS.NetCrypto.TlsProxyReq:${TLS_REQ_T}" \
    "IxOS.NetCrypto.TlsProxyResp:${TLS_RESP_T}"; do
    ty="${pair%%:*}"
    exp="${pair#*:}"
    slug="${ty//./_}"
    lake -d "$ROOT" env "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build --consts "$ty" \
        --no-equations --out "$TMP/ty_${slug}.ixe" --report "$TMP/ty_${slug}.json" \
        "$ROOT/demos/IxNetApps.lean" >/dev/null
    got="$(extract_root_hex "$TMP/ty_${slug}.json")"
    printf '  %-34s = %s\n' "$ty" "$got"
    if [[ "$got" != "$exp" ]]; then
        echo "FAIL: $ty hash mismatch! expected=$exp got=$got" >&2
        exit 1
    fi
done

echo ""
echo "=== 2. Compile ALL 7 Pure-Ix Network Actors (ZERO C, ZERO NatLib) -> ixcc --ixos --replay-only ==="
lake -d "$ROOT" env "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxNetMod.ixNetHttpServerStep,IxNetMod.ixNetHttpClientStep,IxNetMod.ixNetUdpEchoStep,IxNetMod.ixNetStreamSrcStep,IxNetMod.ixNetStreamSinkStep,IxNetMod.ixNetDnsClientStep,IxNetMod.ixNetCryptoClientStep \
    --equations --out "$TMP/ix_net_apps.ixe" "$ROOT/demos/IxNetApps.lean" >/dev/null

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

PIDS=()
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" --root IxNetMod.ixNetHttpServerStep   -o "$TMP/ix_net_http_server.o"   --stats > "$TMP/stats_http_server.log"   2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" --root IxNetMod.ixNetHttpClientStep   -o "$TMP/ix_net_http_client.o"   --stats > "$TMP/stats_http_client.log"   2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" --root IxNetMod.ixNetUdpEchoStep      -o "$TMP/ix_net_udp_echo.o"      --stats > "$TMP/stats_udp_echo.log"      2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" --root IxNetMod.ixNetStreamSrcStep    -o "$TMP/ix_net_stream_src.o"    --stats > "$TMP/stats_stream_src.log"    2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" --root IxNetMod.ixNetStreamSinkStep   -o "$TMP/ix_net_stream_sink.o"   --stats > "$TMP/stats_stream_sink.log"   2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" --root IxNetMod.ixNetDnsClientStep    -o "$TMP/ix_net_dns_client.o"    --stats > "$TMP/stats_dns_client.log"    2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" --root IxNetMod.ixNetCryptoClientStep -o "$TMP/ix_net_crypto_client.o" --stats > "$TMP/stats_crypto_client.log" 2>&1 ) & PIDS+=($!)
wait_all "${PIDS[@]}"

"$PACK" pack "$TMP/ix_net_http_server.o" -o "$TMP/ix_net_http_server.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetHttpServerStep.placed=${IX_NET_HTTP_SERVER_ADDR}:actor" >/dev/null
"$PACK" pack "$TMP/ix_net_http_client.o" -o "$TMP/ix_net_http_client.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetHttpClientStep.placed=${IX_NET_HTTP_CLIENT_ADDR}:actor" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
      --param "chan-send:${NAT_T}" --ret "${NAT_T}" >/dev/null
"$PACK" pack "$TMP/ix_net_udp_echo.o" -o "$TMP/ix_net_udp_echo.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetUdpEchoStep.placed=${IX_NET_UDP_ECHO_ADDR}:actor" >/dev/null
"$PACK" pack "$TMP/ix_net_stream_src.o" -o "$TMP/ix_net_stream_src.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetStreamSrcStep.placed=${IX_NET_STREAM_SRC_ADDR}:actor" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
      --param "chan-send:${STREAM_T}" --param "frozen:${STREAM_CFG_T}" \
      --param "chan-send:${NAT_T}" --ret "${NAT_T}" >/dev/null
"$PACK" pack "$TMP/ix_net_stream_sink.o" -o "$TMP/ix_net_stream_sink.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetStreamSinkStep.placed=${IX_NET_STREAM_SINK_ADDR}:actor" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
      --param "chan-recv:${STREAM_T}" --param "frozen:${STREAM_CFG_T}" \
      --param "chan-send:${NAT_T}" --ret "${NAT_T}" >/dev/null
"$PACK" pack "$TMP/ix_net_dns_client.o" -o "$TMP/ix_net_dns_client.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetDnsClientStep.placed=${IX_NET_DNS_CLIENT_ADDR}:actor" >/dev/null
"$PACK" pack "$TMP/ix_net_crypto_client.o" -o "$TMP/ix_net_crypto_client.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetCryptoClientStep.placed=${IX_NET_CRYPTO_APP_ADDR}:actor" >/dev/null

for mod in http_server http_client udp_echo stream_src stream_sink dns_client crypto_client; do
    printf '  ix_net_%-14s = %6d bytes | %s\n' \
        "${mod}.ixsip" "$(stat -c%s "$TMP/ix_net_${mod}.ixsip")" \
        "$(grep -E '^ixos-fuel:' "$TMP/stats_${mod}.log" | head -n 1)"
done

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -Werror -Wframe-larger-than=2048 -I$ROOT/tender"

cc -c $CFLAGS "$ROOT/demos/linux_net_sip.c" -o "$TMP/linux_net.o"
cc -c $CFLAGS "$ROOT/demos/virt_net_sip.c"  -o "$TMP/virt_net.o"

"$PACK" pack "$TMP/linux_net.o" -o "$TMP/linux_net.ixsip" \
    --entry "linux_net_main=${NET_SERVER_ADDR}:monadic" >/dev/null
"$PACK" pack "$TMP/virt_net.o" -o "$TMP/virt_net.ixsip" \
    --entry "virt_net_main=${VIRT_NET_ADDR}:monadic" >/dev/null

echo ""
echo "=== 3. Boot 4-Core $(basename "$DAEMON") (--net-loopback) & Load SIP Modules ==="
"$DAEMON" --cores 4 --slabs 64 --net-loopback --socket "$SOCK" --dev-allow-unsigned >"$LOG" 2>&1 &
DAEMON_PID=$!

for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK" ]]; then
    echo "FAIL: daemon did not open control socket $SOCK" >&2
    exit 1
fi

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_net_http_server.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_net_http_client.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_net_udp_echo.ixsip"      >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_net_stream_src.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_net_stream_sink.ixsip"   >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_net_dns_client.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/ix_net_crypto_client.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/linux_net.ixsip"            >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/virt_net.ixsip"             >/dev/null

echo ""
echo "=== 4. Test A (linux_net_sip): 100% Pure-Ix Loopback UDP Echo Actor ==="
LOG_A=$(( $(wc -l < "$LOG") + 1 ))
"$CTL" --socket "$SOCK" spawn-net-bidir 0 \
    "$IX_NET_UDP_ECHO_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent
tail -n +"$LOG_A" "$LOG"
if tail -n +"$LOG_A" "$LOG" | grep -Fq "actor-log tag=739"; then
    echo "FAIL: pure-Ix UDP echo actor failed on linux_net_sip!" >&2
    exit 1
fi
tail -n +"$LOG_A" "$LOG" | grep -Fq "actor-log tag=730 v0=15 v1=1"
assert_zero_leaks

echo ""
echo "=== 5. Test B (linux_net_sip): 100% Pure-Ix HTTP/1.1 Server + Attenuated Client ==="
LOG_B=$(( $(wc -l < "$LOG") + 1 ))
"$CTL" --socket "$SOCK" spawn-net-bidir 0 \
    "$IX_NET_HTTP_SERVER_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent
tail -n +"$LOG_B" "$LOG"
if tail -n +"$LOG_B" "$LOG" | grep -Eq "actor-log tag=(719|729)"; then
    echo "FAIL: pure-Ix HTTP server/client failed on linux_net_sip!" >&2
    exit 1
fi
tail -n +"$LOG_B" "$LOG" | grep -Fq "actor-log tag=720 v0=79 v1=5526"
tail -n +"$LOG_B" "$LOG" | grep -Fq "actor-log tag=710 v0=18088 v1=1"
assert_zero_leaks

echo ""
echo "=== 6. Test C (virt_net_sip, ZERO IoCap!): Exact Same Pure-Ix UDP Echo Binary ==="
LOG_C=$(( $(wc -l < "$LOG") + 1 ))
"$CTL" --socket "$SOCK" spawn-bidir 0 \
    "$IX_NET_UDP_ECHO_ADDR" "$VIRT_NET_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent
tail -n +"$LOG_C" "$LOG"
if tail -n +"$LOG_C" "$LOG" | grep -Fq "actor-log tag=739"; then
    echo "FAIL: pure-Ix UDP echo actor failed on virt_net_sip!" >&2
    exit 1
fi
tail -n +"$LOG_C" "$LOG" | grep -Fq "actor-log tag=730 v0=15 v1=1"
assert_zero_leaks

echo ""
echo "=== 7. Test D (virt_net_sip, ZERO IoCap!): Exact Same Pure-Ix HTTP/1.1 Server + Client ==="
LOG_D=$(( $(wc -l < "$LOG") + 1 ))
"$CTL" --socket "$SOCK" spawn-bidir 0 \
    "$IX_NET_HTTP_SERVER_ADDR" "$VIRT_NET_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent
tail -n +"$LOG_D" "$LOG"
if tail -n +"$LOG_D" "$LOG" | grep -Eq "actor-log tag=(719|729)"; then
    echo "FAIL: pure-Ix HTTP server/client failed on virt_net_sip!" >&2
    exit 1
fi
tail -n +"$LOG_D" "$LOG" | grep -Fq "actor-log tag=720 v0=79 v1=5526"
tail -n +"$LOG_D" "$LOG" | grep -Fq "actor-log tag=710 v0=18088 v1=1"
assert_zero_leaks

echo ""
echo "=== 8. Final PS & Shutdown ==="
"$CTL" --socket "$SOCK" ps
"$CTL" --socket "$SOCK" shutdown
wait "$DAEMON_PID"
DAEMON_PID=""

echo "=== 100% PURE-IX NETWORKING ACTORS & REAL IXON v5 PINNING DEMO PASSED ==="
