#!/usr/bin/env bash
set -euo pipefail

# Stage 2A + 2B Live 4-Core Capability-Confined Networking E2E Demo (`run_net_stage2_demo.sh`)
#
# Exercises ALL Stage 2A and Stage 2B features live on 4-core `ixosd` (`--cores 4 --slabs 64`):
#   - Suite 1 (IPv6 ::1 TCP + UDP + Epoll + TX/RX DMA + 10,000B Multi-Chunk Stream + Rate Quota):
#       * IPv6 TCP Echo (`::1`) streaming 10,000B across 3 chunks (4093 + 4093 + 1814) with exact
#         byte-sum verification, `NET_EPOLL_OK`, `NET_DMA_PIN_OK`, and `NET_RX_DMA_OK`;
#       * IPv6 UDP Ping/Pong (`::1`);
#       * Adversarial IPv6 rejections: `::ffff:127.0.0.1` -> -EACCES, `2001:db8::1` -> -EACCES,
#         IPv4-only subcap attempting `TCP6_LISTEN` -> -EPERM;
#       * Per-`NetCap` byte-rate window quota (64B/sec): 40B send OK, second 40B send -> -EACCES,
#         quota amplification attempt -> -EPERM.
#   - Suite 2 (Isolated Zero-Libc DNS Resolver SIP + PF_R Cache + Compression-Loop Defense):
#       * Mock RFC 1035 UDP DNS server + isolated UDP-only `dns_resolver_sip` + zero-NetCap client;
#       * `ixos.local` A miss (`fromCache=0`, 127.0.0.42) -> zero-copy `PF_R` hit (`fromCache=1`,
#         exact same physical `PF_R` slab pointer);
#       * `v6.ixos.local` AAAA (`::1`);
#       * `evil-loop.local` self-loop compression pointer `[0xC0, 0x0C]` -> fail-closed `ERR(22)`,
#         `rejectedLoops == 1`, zero cache poisoning!
#   - Suite 3 (Isolated RFC 8439 ChaCha20-Poly1305 Tunnel + Tamper/Replay + Remote `.ixsip` Admission):
#       * Encrypted server + isolated key-holding `noise_proxy_sip` + zero-NetCap/zero-key client;
#       * RFC 8439 §2.8.2 + BLAKE3 startup self-test inside `noise_proxy_sip`;
#       * Encrypted echo, tag-tamper attack (`ERR(13)`), nonce-0 replay attack (`ERR(1)`), recovery;
#       * Remote `.ixsip` (`hello_remote.ixsip`, NEVER preloaded via `ixosctl load`!) fetched over
#         the AEAD tunnel: wrong expectedHash rejected BEFORE touching Monitor, exact 256-bit BLAKE3
#         match admitted via `ixos_load_code` and executed live (`REMOTE_ADMITTED_SIP_EXECUTED`)!
#   - Final invariant: `totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0 ... netDma=0`.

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

TMP="$(mktemp -d /tmp/ixos-stage2-net.XXXXXX)"
STORE="$TMP/store"
mkdir -p "$STORE"
DAEMON_PID=""

cleanup() {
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

# Pinned 256-bit protocol type hashes matching `IxOS/tender/ixos_net_abi.h`
NET_REQ_T="dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f"
NET_RESP_T="224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60"
DNS_REQ_T="38ba00a191973e73890f4ba462669089db9b1b0548763d18152d2a138f9719b5"
DNS_RESP_T="4aff945a2e910fd9e34f2af3390a44998c3dbb2eb0bcfb00d57846e40ef61e94"
TLS_REQ_T="ef3cd0cc5f727f4d9d2c8d6d8d34211e8bd3a0eba58cdcf165ea94e02d042943"
TLS_RESP_T="9b49f946aeecea597f3a23835698d642ede6d8461fc144b5bfe4d6893f2e1072"
NAT_WORD_T="0000000000007e03000000000000000000000000000000000000000000000003"

# Pinned 256-bit SIP entrypoint addresses matching `stage2_net_demo_sips.c`
NET_SERVER_ADDR="0000000000007e00000000000000000000000000000000000000000000000001"
HOLD_NET_ADDR="0000000000007e00000000000000000000000000000000000000000000000005"
DNS_RESOLVER_ADDR="0000000000007e20000000000000000000000000000000000000000000000001"
NOISE_PROXY_ADDR="0000000000007e20000000000000000000000000000000000000000000000002"
NOISE_PROXY_S3_ADDR="0000000000007e20000000000000000000000000000000000000000000000003"
S2_ORCH_ADDR="0000000000007e20000000000000000000000000000000000000000000000010"
S2_S1_WORKER_ADDR="0000000000007e20000000000000000000000000000000000000000000000011"
S2_MOCK_DNS_ADDR="0000000000007e20000000000000000000000000000000000000000000000012"
S2_DNS_CLIENT_ADDR="0000000000007e20000000000000000000000000000000000000000000000013"
S2_ENC_SERVER_ADDR="0000000000007e20000000000000000000000000000000000000000000000014"
S2_TLS_CLIENT_ADDR="0000000000007e20000000000000000000000000000000000000000000000015"
REMOTE_HELLO_ADDR="0000000000007e20000000000000000000000000000000000000000000000099"

echo "=== 1. Compile Stage 2A + 2B SIPs & Remote-Fetched .ixsip Payload ==="
cc -c $CFLAGS "$ROOT/demos/linux_net_sip.c"        -o "$TMP/linux_net.o"
cc -c $CFLAGS "$ROOT/demos/dns_resolver_sip.c"     -o "$TMP/dns_resolver.o"
cc -c $CFLAGS "$ROOT/demos/noise_proxy_sip.c"      -o "$TMP/noise_proxy.o"
cc -c $CFLAGS "$ROOT/demos/stage2_net_demo_sips.c" -o "$TMP/stage2_demo.o"

# Minimal standalone remote `.ixsip` payload (served ONLY over AEAD tunnel, never preloaded!).
cat > "$TMP/hello_remote.c" <<'EOF'
#include "ixos_abi.h"
static const uint64_t NAT_WORD_TYPE[4] = {
    0x0000000000007e03ULL, 0ULL, 0ULL, 0x0000000000000003ULL
};
uint64_t remote_hello_main(void *region_base, uint64_t done_cid) {
    (void)region_base;
    const char *msg = "REMOTE_ADMITTED_SIP_EXECUTED\n";
    (void)ixos_io(IXOS_IO_WRITE, 1ULL, msg, 29ULL);
    (void)ixos_ipc_send(done_cid, IXOS_MSG_INLINE_WORD, 42ULL, 0ULL, NAT_WORD_TYPE);
    return 0ULL;
}
EOF
cc -c $CFLAGS "$TMP/hello_remote.c" -o "$TMP/hello_remote.o"

echo "=== 2. Verify ZERO forbidden libc symbols across all SIP objects (nm -u) ==="
for obj in "$TMP/linux_net.o" "$TMP/dns_resolver.o" "$TMP/noise_proxy.o" "$TMP/stage2_demo.o" "$TMP/hello_remote.o"; do
    BAD_SYMS="$(nm -u "$obj" | awk '{print $NF}' | grep -v '^ixos_' || true)"
    if [[ -n "$BAD_SYMS" ]]; then
        echo "FAIL: forbidden undefined symbols in $obj: $BAD_SYMS" >&2
        exit 1
    fi
done
echo "  all 5 SIP object files import ONLY ixos_* runtime stubs (0 libc calls)"

"$PACK" pack "$TMP/linux_net.o" -o "$TMP/linux_net.ixsip" \
    --entry "linux_net_main=${NET_SERVER_ADDR}:monadic" \
    --entry "hold_net_main=${HOLD_NET_ADDR}:monadic"

"$PACK" pack "$TMP/dns_resolver.o" -o "$TMP/dns_resolver.ixsip" \
    --entry "dns_resolver_main=${DNS_RESOLVER_ADDR}:monadic" \
    --param "chan-recv:${DNS_REQ_T}" --param "chan-send:${DNS_RESP_T}" \
    --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
    --param "word:${NAT_WORD_T}"

"$PACK" pack "$TMP/noise_proxy.o" -o "$TMP/noise_proxy.ixsip" \
    --entry "noise_proxy_main=${NOISE_PROXY_ADDR}:monadic" \
    --param "chan-recv:${TLS_REQ_T}" --param "chan-send:${TLS_RESP_T}" \
    --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
    --entry "noise_proxy_suite3_main=${NOISE_PROXY_S3_ADDR}:monadic"

"$PACK" pack "$TMP/stage2_demo.o" -o "$TMP/stage2_demo.ixsip" \
    --entry "stage2_orchestrator_main=${S2_ORCH_ADDR}:monadic" \
    --entry "stage2_s1_worker_main=${S2_S1_WORKER_ADDR}:monadic" \
    --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
    --param "word:${NAT_WORD_T}" --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2_mock_dns_server_main=${S2_MOCK_DNS_ADDR}:monadic" \
    --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
    --param "chan-send:${NAT_WORD_T}" --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2_dns_client_main=${S2_DNS_CLIENT_ADDR}:monadic" \
    --param "chan-send:${DNS_REQ_T}" --param "chan-recv:${DNS_RESP_T}" \
    --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2_enc_server_main=${S2_ENC_SERVER_ADDR}:monadic" \
    --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
    --param "chan-send:${NAT_WORD_T}" --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2_tls_client_main=${S2_TLS_CLIENT_ADDR}:monadic" \
    --param "chan-send:${TLS_REQ_T}" --param "chan-recv:${TLS_RESP_T}" \
    --param "word:${NAT_WORD_T}" --param "word:${NAT_WORD_T}" \
    --param "chan-send:${NAT_WORD_T}"

"$PACK" pack "$TMP/hello_remote.o" -o "$STORE/hello_remote.ixsip" \
    --entry "remote_hello_main=${REMOTE_HELLO_ADDR}:monadic" \
    --param "chan-send:${NAT_WORD_T}"

# Compute exact 32-byte BLAKE3-256 hash of `hello_remote.ixsip` using tender's `blake3_mini.c`.
cat > "$TMP/b3hash_tool.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
extern void ixos_blake3_256(const uint8_t *input, size_t len, uint8_t out[32]);
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *in = fopen(argv[1], "rb");
    if (!in) return 3;
    fseek(in, 0, SEEK_END);
    long sz = ftell(in);
    fseek(in, 0, SEEK_SET);
    if (sz <= 0) { fclose(in); return 4; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf) { fclose(in); return 5; }
    if (fread(buf, 1, (size_t)sz, in) != (size_t)sz) { free(buf); fclose(in); return 6; }
    fclose(in);
    uint8_t digest[32];
    ixos_blake3_256(buf, (size_t)sz, digest);
    free(buf);
    FILE *out = fopen(argv[2], "wb");
    if (!out) return 7;
    if (fwrite(digest, 1, 32, out) != 32) { fclose(out); return 8; }
    fclose(out);
    return 0;
}
EOF
cc -O2 "$TMP/b3hash_tool.c" "$ROOT/tender/blake3_mini.c" -o "$TMP/b3hash_tool"
"$TMP/b3hash_tool" "$STORE/hello_remote.ixsip" "$STORE/hello_remote.b3"

echo ""
echo "=== 3. Boot 4-core ixosd (--cores 4 --slabs 64 --net-loopback) & load base SIPs ==="
SOCK="$TMP/ixosd.sock"
LOG="$TMP/ixosd.log"
"$DAEMON" --cores 4 --slabs 64 --net-loopback --store-dir "$STORE" \
    --socket "$SOCK" --dev-allow-unsigned >"$LOG" 2>&1 &
DAEMON_PID=$!
for _ in $(seq 1 50); do [[ -S "$SOCK" ]] && break; sleep 0.1; done

"$CTL" --socket "$SOCK" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/linux_net.ixsip"    >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/dns_resolver.ixsip" >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/noise_proxy.ixsip"  >/dev/null
"$CTL" --socket "$SOCK" load "$TMP/stage2_demo.ixsip"  >/dev/null
# NOTE: `hello_remote.ixsip` is intentionally NOT preloaded! It can ONLY enter the Monitor
# via `noise_proxy_sip` FETCH_MODULE after AEAD decryption + exact BLAKE3 verification!

echo ""
echo "=== 4. Phase 1: Run Suites 1 & 2 Live on 4 Cores (IPv6, DMA, Rate Quota & DNS Resolver) ==="
"$CTL" --socket "$SOCK" spawn-net-bidir 0 "$S2_ORCH_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8

for _ in $(seq 1 150); do
    if grep -q "STAGE2A_ORCHESTRATOR_OK" "$LOG"; then
        break
    fi
    sleep 0.1
done

for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done
MEM_P1="$("$CTL" --socket "$SOCK" memstat)"
echo "  after Phase 1: $MEM_P1"
echo "$MEM_P1" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "$MEM_P1" | grep -q "netDma=0"

# Confirm `hello_remote.ixsip` is NOT in the Monitor before Phase 2!
PRE_LK="$("$CTL" --socket "$SOCK" lookup "$REMOTE_HELLO_ADDR")"
echo "  pre-fetch lookup REMOTE_HELLO_ADDR (MUST be NOT_FOUND): $PRE_LK"
echo "$PRE_LK" | grep -q "^OK NOT_FOUND"

echo ""
echo "=== 5. Phase 2: Run Suite 3 Live on 4 Cores (RFC 8439 AEAD Proxy & Remote .ixsip Admission) ==="
"$CTL" --socket "$SOCK" spawn-net-bidir 0 "$NOISE_PROXY_S3_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8

for _ in $(seq 1 150); do
    if grep -q "STAGE2B_CRYPTO_REMOTE_OK" "$LOG"; then
        break
    fi
    sleep 0.1
done

cat "$LOG"

POST_LK="$("$CTL" --socket "$SOCK" lookup "$REMOTE_HELLO_ADDR")"
echo "  post-fetch lookup REMOTE_HELLO_ADDR (MUST be FOUND):    $POST_LK"
echo "$POST_LK" | grep -q "^OK FOUND"

echo ""
echo "=== 6. Assert All Stage 2A + 2B Live Markers ==="
grep -q "NET_EPOLL_OK"                 "$LOG"
grep -q "NET_DMA_PIN_OK"               "$LOG"
grep -q "NET_RX_DMA_OK"                "$LOG"
grep -q "STAGE2A_IPV6_DMA_QUOTA_OK"    "$LOG"
grep -q "STAGE2A_DNS_RESOLVER_OK"      "$LOG"
grep -q "STAGE2A_ORCHESTRATOR_OK"      "$LOG"
grep -q "STAGE2B_TLS_CLIENT_OK"        "$LOG"
grep -q "REMOTE_ADMITTED_SIP_EXECUTED" "$LOG"
grep -q "STAGE2B_CRYPTO_REMOTE_OK"     "$LOG"

echo ""
echo "=== 7. Final PS & MEMSTAT Reclamation Verification ==="
for _ in $(seq 1 50); do
    if "$CTL" --socket "$SOCK" memstat | grep -q "free=64 private=0"; then break; fi
    sleep 0.05
done

PS_OUT="$("$CTL" --socket "$SOCK" ps)"
MEM_OUT="$("$CTL" --socket "$SOCK" memstat)"
echo "$PS_OUT"
echo "$MEM_OUT"

echo "$MEM_OUT" | grep -q "totalSlabs=64 free=64 private=0 frozen=0 inTransit=0 arenas=0"
echo "$MEM_OUT" | grep -q "netDma=0"

echo ""
echo "=== STAGE 2A + 2B LIVE 4-CORE NETWORKING, DNS RESOLVER, AEAD PROXY & REMOTE CODE ADMISSION DEMO PASSED ==="
