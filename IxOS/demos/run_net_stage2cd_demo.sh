#!/usr/bin/env bash
set -euo pipefail

# Stage 2C (100% Pure-Ix Services) + Stage 2D (Production Ed25519 Admission) +
# Hardening H.2 (Active Idle-Socket Timeout Reaper) Live 4-Core E2E Demo
#
# Usage:
#   bash IxOS/demos/run_net_stage2cd_demo.sh
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_net_stage2cd_demo.sh
#
# Compiles ALL 3 pure-Ix Stage 2C services via `ix-compile` -> `ixcc compile --ixos --replay-only`
# -> `ixos-compile pack` (ZERO C and ZERO `NatLib` in any of the 3 services!) and executes
# 5 live E2E suites on 4-core `ixosd` / `ixosd-native`:
#
#   - Suite A: 100% Pure-Ix Isolated RFC 1035 DNS Resolver SIP (`ix_dns_resolver.ixsip`)
#       * Cold A lookup (`fromCache=0`, 127.0.0.42), cache hit (`fromCache=1`), AAAA lookup
#         (`::1`) + cache hit, RFC 1035 compression-loop rejection (`ERR(22)`), `STATS`,
#         `FLUSH`, `QUIT`, `actor-log tag=760 v0=2 v1=3`, `free=64/64`, `netDma=0`.
#   - Suite B: 100% Pure-Ix AEAD + BLAKE3 Crypto Proxy SIP (`ix_crypto_proxy.ixsip`)
#       * Spawned via `spawnTypedCaps` with strictly least-privilege `capBitLoad` (`2`);
#       * Live RFC 8439 ChaCha20-Poly1305 encrypted tunnel, Poly1305 tamper rejection (`ERR(13)`),
#         nonce-0 replay rejection (`ERR(1)`), wrong-BLAKE3 rejection BEFORE Monitor admission,
#         valid-BLAKE3 remote `.ixsip` admission via `stageCodeChunk` + live execution
#         (`REMOTE_ADMITTED_SIP_EXECUTED`), `actor-log tag=780 v0=6 v1=1`, `free=64/64`.
#   - Suite C: 100% Pure-Ix Zero-`IoCap` Virtual Switch SIP (`ix_virt_net.ixsip`)
#       * ZERO C anywhere in the networking path! Plain `spawn-bidir` (NO `netHolder`);
#       * Serves BOTH pure-Ix `ixNetUdpEchoStep` (`tag=730`) AND pure-Ix `ixNetHttpServerStep`
#         + attenuated `ixNetHttpClientStep` (`mintCap` via `openChanPeer`, `recvAnyChan`,
#         `tag=710`, `tag=720`, `tag=770`), `free=64/64`, `netDma=0`.
#   - Suite D: Stage 2D Production Ed25519 `.recheckCert` Admission (NO `--dev-allow-unsigned`!)
#       * `ixos-compile keygen` -> `--pinned-vk` on production daemon;
#       * Rejects unsigned `.devUnsigned`, wrong-key `.recheckCert`, and 1-byte-tampered cert;
#       * Admits valid Ed25519-signed `.recheckCert`, executes live, and reclaims `free=64/64`.
#   - Suite E: Hardening H.2 Active Idle-Socket Timeout Reaper
#       * Monotonic self-attenuation (`200ms`), amplification refusal (`5000ms` -> `-EPERM`),
#         idle loopback UDP socket reaped after 300ms (`NET_IDLE_REAP_OK`, `active_sockets == 0`),
#         subsequent `udpRecvFrom` -> `-EBADF` (`-9`), `STAGE2_IDLE_REAP_CLIENT_OK`, `free=64/64`.

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/.." && pwd)"
BIN="$ROOT/.lake/build/bin"

IX_BIN="$REPO_ROOT/.lake/build/bin/ix-compile"
IX_COMPILE_ARGS=()
if [[ ! -x "$IX_BIN" && -x "$REPO_ROOT/.lake/build/bin/ix" ]]; then
    IX_BIN="$REPO_ROOT/.lake/build/bin/ix"
    IX_COMPILE_ARGS=(compile)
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
    echo "error: missing ix-compile or ix in $REPO_ROOT/.lake/build/bin" >&2
    exit 1
fi
if [[ ! -x "$IXCC" ]]; then
    echo "error: missing $IXCC" >&2
    exit 1
fi
if [[ ! -x "$PACK" || ! -x "$CTL" ]]; then
    echo "error: missing ixos-compile or ixosctl in $BIN" >&2
    exit 1
fi
if [[ ! -x "$DAEMON" ]]; then
    echo "error: missing daemon binary $DAEMON (set IXOSD_BIN or build ixosd)" >&2
    exit 1
fi

export LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

TMP="$(mktemp -d /tmp/ixos-stage2cd.XXXXXX)"
STORE="$TMP/store"
mkdir -p "$STORE"
SOCK1="$TMP/ixosd_p1.sock"
LOG1="$TMP/ixosd_p1.log"
SOCK2="$TMP/ixosd_p2.sock"
LOG2="$TMP/ixosd_p2.log"
DAEMON_PID=""
ACTIVE_SOCK=""

stop_daemon() {
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        if [[ -n "$ACTIVE_SOCK" && -S "$ACTIVE_SOCK" ]]; then
            "$CTL" --socket "$ACTIVE_SOCK" shutdown >/dev/null 2>&1 || kill "$DAEMON_PID" 2>/dev/null || true
        else
            kill "$DAEMON_PID" 2>/dev/null || true
        fi
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    DAEMON_PID=""
    ACTIVE_SOCK=""
}

cleanup() {
    stop_daemon
    rm -rf "$TMP"
}
trap cleanup EXIT

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

wait_quiescent() {
    local sock="$1"
    for _ in $(seq 1 250); do
        if ! "$CTL" --socket "$sock" ps 2>/dev/null | grep -Eq 'running|runnable|blocked'; then
            break
        fi
        sleep 0.05
    done
}

assert_zero_leaks() {
    local sock="$1"
    local mem=""
    for _ in $(seq 1 60); do
        mem="$("$CTL" --socket "$sock" memstat)"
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

# Pinned REAL α-invariant 256-bit Ixon v5 protocol type hashes
NET_REQ_T="dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f"
NET_RESP_T="224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60"
DNS_REQ_T="38ba00a191973e73890f4ba462669089db9b1b0548763d18152d2a138f9719b5"
DNS_RESP_T="4aff945a2e910fd9e34f2af3390a44998c3dbb2eb0bcfb00d57846e40ef61e94"
TLS_REQ_T="ef3cd0cc5f727f4d9d2c8d6d8d34211e8bd3a0eba58cdcf165ea94e02d042943"
TLS_RESP_T="9b49f946aeecea597f3a23835698d642ede6d8461fc144b5bfe4d6893f2e1072"
STREAM_CFG_T="6deaf21b6a778d7dfc76b0002d2241b9431dba8fad511b727e90712a1be81285"
NAT_WORD_T="0000000000007e03000000000000000000000000000000000000000000000003"
NAT_IX_T="000000000000f503000000000000000000000000000000000000000000000003"

# Pinned 256-bit SIP entrypoint addresses (matching `IxOS.Abi` & `stage2_net_demo_sips.c`)
NET_SERVER_ADDR="0000000000007e00000000000000000000000000000000000000000000000001"

IX_DNS_RESOLVER_ADDR="000000000000a802000000000000000000000000000000000000000000000001"
IX_CRYPTO_PROXY_ADDR="000000000000a802000000000000000000000000000000000000000000000002"
IX_VIRT_NET_ADDR="000000000000a802000000000000000000000000000000000000000000000003"

IX_NET_HTTP_CLIENT_ADDR="000000000000a801000000000000000000000000000000000000000000000001"
IX_NET_HTTP_SERVER_ADDR="000000000000a801000000000000000000000000000000000000000000000002"
IX_NET_UDP_ECHO_ADDR="000000000000a801000000000000000000000000000000000000000000000007"

S2_MOCK_DNS_ADDR="0000000000007e20000000000000000000000000000000000000000000000012"
S2_ENC_SERVER_ADDR="0000000000007e20000000000000000000000000000000000000000000000014"
S2_TLS_CLIENT_ADDR="0000000000007e20000000000000000000000000000000000000000000000015"
S2C_DNS_ORCH_ADDR="0000000000007e20000000000000000000000000000000000000000000000020"
S2C_DNS_CLIENT_ADDR="0000000000007e20000000000000000000000000000000000000000000000021"
S2_IDLE_REAP_ADDR="0000000000007e20000000000000000000000000000000000000000000000022"
S2C_CRYPTO_LAUNCHER_ADDR="0000000000007e20000000000000000000000000000000000000000000000023"
REMOTE_HELLO_ADDR="0000000000007e20000000000000000000000000000000000000000000000099"
PROD_HELLO_ADDR="0000000000007e2d000000000000000000000000000000000000000000000001"

# Tiny pure-Ix Suite B launcher actor: spawns `ix_crypto_proxy.ixsip` via `spawnTypedCaps`
# with strictly least-privilege `capBitLoad` (mask 2), wires encrypted server + zero-NetCap
# TLS client, verifies remote `.ixsip` admission & executes `remote_hello_main` live!
cat > "$TMP/SuiteBLauncher.lean" <<'EOF'
import IxOS.Fs
import IxOS.Abi
import IxOS.Net
import IxOS.Steward

set_option autoImplicit false

namespace SuiteBLauncherMod

open IxOS.Fs
open IxOS.Abi
open IxOS.Net
open IxOS.Steward

abbrev LauncherEvent := CapActorEvent NetReq NetResp
abbrev LauncherStep (S : Type) := CapActorStep S NetReq NetResp

private def s2NatHash : Hash256 :=
  Hash256.mk8 0x00000000 0x00007e03 0 0 0 0 0 0x00000003

private def s2EncSrvAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x00007e20 0 0 0 0 0 0x00000014

private def s2TlsCliAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x00007e20 0 0 0 0 0 0x00000015

private def s2RemHelloAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x00007e20 0 0 0 0 0 0x00000099

inductive St where
  | init
  | waitPreLookup
  | waitMintSrvSend
  | waitMintSrvResp
  | waitOpenPort      (esReq esResp : UInt64)
  | waitOpenSrvDone   (esReq esResp portCh : UInt64)
  | waitSpawnSrv      (portCh srvDone : UInt64)
  | waitPort          (srvDone : UInt64)
  | waitMintProxySend (srvDone encPort : UInt64)
  | waitMintProxyResp (srvDone encPort : UInt64)
  | waitOpenTlsReq    (srvDone encPort attReq attResp : UInt64)
  | waitOpenTlsResp   (srvDone encPort attReq attResp tlsReq : UInt64)
  | waitOpenCliDone   (srvDone encPort attReq attResp tlsReq tlsResp : UInt64)
  | waitSpawnProxy    (srvDone encPort tlsReq tlsResp cliDone : UInt64)
  | waitSpawnCli      (srvDone encPort cliDone : UInt64)
  | waitCliDone       (srvDone encPort : UInt64)
  | waitSrvDone       (encPort : UInt64)
  | waitPostLookup    (encPort : UInt64)
  | waitOpenRemDone   (encPort : UInt64)
  | waitSpawnRem      (encPort remDone : UInt64)
  | waitRemDone       (encPort : UInt64)
  | waitQuitSend      (encPort remRc exitCode : UInt64)
  | waitQuitResp      (encPort remRc exitCode : UInt64)
  | done              (code : UInt64)

private def failQuit (stage detail : UInt64) : LauncherStep St :=
  CapActorStep.log 789 stage detail (St.waitQuitSend stage detail (if u64Eq detail 0 then stage else detail))

def suiteBLauncherStep (st : St) (ev : LauncherEvent) : LauncherStep St :=
  match st with
  | St.init =>
    CapActorStep.lookupEntry s2RemHelloAddr St.waitPreLookup
  | St.waitPreLookup =>
    match ev with
    | CapActorEvent.err _ =>
      CapActorStep.sendFrozen 0 (NetCap.mintCapReq capTcpListen 1 65535 4) St.waitMintSrvSend
    | _ => failQuit 1 1
  | St.waitMintSrvSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 St.waitMintSrvResp
    | _ => failQuit 2 0
  | St.waitMintSrvResp =>
    match ev with
    | CapActorEvent.okReply (NetResp.okSubCap esReq esResp) _ =>
      CapActorStep.openChan s2NatHash 1 (St.waitOpenPort esReq esResp)
    | CapActorEvent.okReply (NetResp.err e) _ => failQuit 3 e
    | _ => failQuit 3 99
  | St.waitOpenPort esReq esResp =>
    match ev with
    | CapActorEvent.okWord portCh =>
      CapActorStep.openChan s2NatHash 1 (St.waitOpenSrvDone esReq esResp portCh)
    | _ => failQuit 4 0
  | St.waitOpenSrvDone esReq esResp portCh =>
    match ev with
    | CapActorEvent.okWord srvDone =>
      let args : List DynSpawnArg :=
        [ DynSpawnArg.chanSend esReq netReqHash
        , DynSpawnArg.chanRecv esResp netRespHash
        , DynSpawnArg.chanSend portCh s2NatHash
        , DynSpawnArg.chanSend srvDone s2NatHash ]
      CapActorStep.spawnTypedCaps s2EncSrvAddr IxOS.Abi.capMaskNone args (St.waitSpawnSrv portCh srvDone)
    | _ => failQuit 5 0
  | St.waitSpawnSrv portCh srvDone =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recvChan portCh s2NatHash 1 (St.waitPort srvDone)
    | _ => failQuit 6 0
  | St.waitPort srvDone =>
    match ev with
    | CapActorEvent.okWord encPort =>
      if u64Lt 0 encPort then
        CapActorStep.sendFrozen 0 (NetCap.mintCapReq capTcpConnect encPort encPort 4)
          (St.waitMintProxySend srvDone encPort)
      else failQuit 7 0
    | _ => failQuit 7 99
  | St.waitMintProxySend srvDone encPort =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 (St.waitMintProxyResp srvDone encPort)
    | _ => failQuit 8 0
  | St.waitMintProxyResp srvDone encPort =>
    match ev with
    | CapActorEvent.okReply (NetResp.okSubCap attReq attResp) _ =>
      CapActorStep.openChan tlsProxyReqHash 4 (St.waitOpenTlsReq srvDone encPort attReq attResp)
    | CapActorEvent.okReply (NetResp.err e) _ => failQuit 9 e
    | _ => failQuit 9 99
  | St.waitOpenTlsReq srvDone encPort attReq attResp =>
    match ev with
    | CapActorEvent.okWord tlsReq =>
      CapActorStep.openChan tlsProxyRespHash 4
        (St.waitOpenTlsResp srvDone encPort attReq attResp tlsReq)
    | _ => failQuit 10 0
  | St.waitOpenTlsResp srvDone encPort attReq attResp tlsReq =>
    match ev with
    | CapActorEvent.okWord tlsResp =>
      CapActorStep.openChan s2NatHash 1
        (St.waitOpenCliDone srvDone encPort attReq attResp tlsReq tlsResp)
    | _ => failQuit 11 0
  | St.waitOpenCliDone srvDone encPort attReq attResp tlsReq tlsResp =>
    match ev with
    | CapActorEvent.okWord cliDone =>
      let proxyArgs : List DynSpawnArg :=
        [ DynSpawnArg.chanRecv tlsReq tlsProxyReqHash
        , DynSpawnArg.chanSend tlsResp tlsProxyRespHash
        , DynSpawnArg.chanSend attReq netReqHash
        , DynSpawnArg.chanRecv attResp netRespHash ]
      -- Least privilege: grant ONLY `capBitLoad` (mask 2) to pure-Ix crypto proxy!
      CapActorStep.spawnTypedCaps ixCryptoProxyAddr capBitLoad proxyArgs
        (St.waitSpawnProxy srvDone encPort tlsReq tlsResp cliDone)
    | _ => failQuit 12 0
  | St.waitSpawnProxy srvDone encPort tlsReq tlsResp cliDone =>
    match ev with
    | CapActorEvent.okWord _ =>
      let cliArgs : List DynSpawnArg :=
        [ DynSpawnArg.chanSend tlsReq tlsProxyReqHash
        , DynSpawnArg.chanRecv tlsResp tlsProxyRespHash
        , DynSpawnArg.word encPort s2NatHash
        , DynSpawnArg.word 0 s2NatHash
        , DynSpawnArg.chanSend cliDone s2NatHash ]
      CapActorStep.spawnTypedCaps s2TlsCliAddr IxOS.Abi.capMaskNone cliArgs
        (St.waitSpawnCli srvDone encPort cliDone)
    | _ => failQuit 13 0
  | St.waitSpawnCli srvDone encPort cliDone =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recvChan cliDone s2NatHash 1 (St.waitCliDone srvDone encPort)
    | _ => failQuit 14 0
  | St.waitCliDone srvDone encPort =>
    match ev with
    | CapActorEvent.okWord cliRc =>
      if u64Eq cliRc 1 then
        CapActorStep.recvChan srvDone s2NatHash 1 (St.waitSrvDone encPort)
      else failQuit 15 cliRc
    | _ => failQuit 15 99
  | St.waitSrvDone encPort =>
    match ev with
    | CapActorEvent.okWord srvRc =>
      if u64Eq srvRc 1 then
        CapActorStep.lookupEntry s2RemHelloAddr (St.waitPostLookup encPort)
      else failQuit 16 srvRc
    | _ => failQuit 16 99
  | St.waitPostLookup encPort =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.openChan s2NatHash 1 (St.waitOpenRemDone encPort)
    | _ => failQuit 17 0
  | St.waitOpenRemDone encPort =>
    match ev with
    | CapActorEvent.okWord remDone =>
      CapActorStep.spawnTypedCaps s2RemHelloAddr IxOS.Abi.capMaskNone
        [DynSpawnArg.chanSend remDone s2NatHash]
        (St.waitSpawnRem encPort remDone)
    | _ => failQuit 18 0
  | St.waitSpawnRem encPort remDone =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recvChan remDone s2NatHash 1 (St.waitRemDone encPort)
    | _ => failQuit 19 0
  | St.waitRemDone encPort =>
    match ev with
    | CapActorEvent.okWord remRc =>
      if u64Eq remRc 42 then
        CapActorStep.sendFrozen 0 NetCap.quitReq (St.waitQuitSend encPort remRc 0)
      else failQuit 20 remRc
    | _ => failQuit 20 99
  | St.waitQuitSend encPort remRc exitCode =>
    if u64Eq exitCode 0 then
      match ev with
      | CapActorEvent.okWord _ => CapActorStep.recv 1 (St.waitQuitResp encPort remRc 0)
      | _ => CapActorStep.exit 21
    else
      CapActorStep.sendFrozen 0 NetCap.quitReq (St.waitQuitResp encPort remRc exitCode)
  | St.waitQuitResp encPort remRc exitCode =>
    if u64Eq exitCode 0 then
      CapActorStep.log 785 encPort remRc (St.done 0)
    else
      CapActorStep.exit exitCode
  | St.done code =>
    CapActorStep.exit code

end SuiteBLauncherMod
EOF

echo "=== 1. Parallel Compile: 3 Pure-Ix Stage 2C Services + Pure-Ix Net Apps (ZERO C!) ==="
PIDS=()
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxDnsServiceMod.ixDnsResolverStep \
    --equations --out "$TMP/ix_dns_resolver.ixe" "$ROOT/demos/IxDnsServiceApp.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxCryptoServiceMod.ixCryptoProxyStep \
    --equations --out "$TMP/ix_crypto_proxy.ixe" "$ROOT/demos/IxCryptoServiceApp.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxVirtNetMod.ixVirtNetStep \
    --equations --out "$TMP/ix_virt_net.ixe" "$ROOT/demos/IxVirtNetApp.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxNetMod.ixNetUdpEchoStep,IxNetMod.ixNetHttpServerStep,IxNetMod.ixNetHttpClientStep \
    --equations --out "$TMP/ix_net_apps.ixe" "$ROOT/demos/IxNetApps.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts SuiteBLauncherMod.suiteBLauncherStep \
    --equations --out "$TMP/suiteb_launcher.ixe" "$TMP/SuiteBLauncher.lean" >/dev/null ) & PIDS+=($!)
wait_all "${PIDS[@]}"

PIDS=()
( "$IXCC" compile --ixos --replay-only "$TMP/ix_dns_resolver.ixe" \
    --root IxDnsServiceMod.ixDnsResolverStep -o "$TMP/ix_dns_resolver.o" --stats > "$TMP/stats_dns.log" 2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_crypto_proxy.ixe" \
    --root IxCryptoServiceMod.ixCryptoProxyStep -o "$TMP/ix_crypto_proxy.o" --stats > "$TMP/stats_crypto.log" 2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_virt_net.ixe" \
    --root IxVirtNetMod.ixVirtNetStep -o "$TMP/ix_virt_net.o" --stats > "$TMP/stats_virt.log" 2>&1 ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" \
    --root IxNetMod.ixNetUdpEchoStep -o "$TMP/ix_net_udp_echo.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" \
    --root IxNetMod.ixNetHttpServerStep -o "$TMP/ix_net_http_server.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/ix_net_apps.ixe" \
    --root IxNetMod.ixNetHttpClientStep -o "$TMP/ix_net_http_client.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "$TMP/suiteb_launcher.ixe" \
    --root SuiteBLauncherMod.suiteBLauncherStep -o "$TMP/suiteb_launcher.o" >/dev/null ) & PIDS+=($!)
wait_all "${PIDS[@]}"

"$PACK" pack "$TMP/ix_dns_resolver.o" -o "$TMP/ix_dns_resolver.ixsip" --init cx_init \
    --entry "cx_IxDnsServiceMod_ixDnsResolverStep.placed=${IX_DNS_RESOLVER_ADDR}:actor" \
      --param "chan-recv:${DNS_REQ_T}" --param "chan-send:${DNS_RESP_T}" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
      --param "frozen:${STREAM_CFG_T}" >/dev/null

"$PACK" pack "$TMP/ix_crypto_proxy.o" -o "$TMP/ix_crypto_proxy.ixsip" --init cx_init \
    --entry "cx_IxCryptoServiceMod_ixCryptoProxyStep.placed=${IX_CRYPTO_PROXY_ADDR}:actor" \
      --param "chan-recv:${TLS_REQ_T}" --param "chan-send:${TLS_RESP_T}" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" >/dev/null

"$PACK" pack "$TMP/ix_virt_net.o" -o "$TMP/ix_virt_net.ixsip" --init cx_init \
    --entry "cx_IxVirtNetMod_ixVirtNetStep.placed=${IX_VIRT_NET_ADDR}:actor" >/dev/null

"$PACK" pack "$TMP/ix_net_udp_echo.o" -o "$TMP/ix_net_udp_echo.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetUdpEchoStep.placed=${IX_NET_UDP_ECHO_ADDR}:actor" >/dev/null

"$PACK" pack "$TMP/ix_net_http_server.o" -o "$TMP/ix_net_http_server.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetHttpServerStep.placed=${IX_NET_HTTP_SERVER_ADDR}:actor" >/dev/null

"$PACK" pack "$TMP/ix_net_http_client.o" -o "$TMP/ix_net_http_client.ixsip" --init cx_init \
    --entry "cx_IxNetMod_ixNetHttpClientStep.placed=${IX_NET_HTTP_CLIENT_ADDR}:actor" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
      --param "chan-send:${NAT_IX_T}" --ret "${NAT_IX_T}" >/dev/null

"$PACK" pack "$TMP/suiteb_launcher.o" -o "$TMP/suiteb_launcher.ixsip" --init cx_init \
    --entry "cx_SuiteBLauncherMod_suiteBLauncherStep.placed=${S2C_CRYPTO_LAUNCHER_ADDR}:actor" >/dev/null

printf '  ix_dns_resolver.ixsip  = %7d bytes | %s\n' \
    "$(stat -c%s "$TMP/ix_dns_resolver.ixsip")" "$(grep -E '^ixos-fuel:' "$TMP/stats_dns.log" | head -n 1)"
printf '  ix_crypto_proxy.ixsip  = %7d bytes | %s\n' \
    "$(stat -c%s "$TMP/ix_crypto_proxy.ixsip")" "$(grep -E '^ixos-fuel:' "$TMP/stats_crypto.log" | head -n 1)"
printf '  ix_virt_net.ixsip      = %7d bytes | %s\n' \
    "$(stat -c%s "$TMP/ix_virt_net.ixsip")" "$(grep -E '^ixos-fuel:' "$TMP/stats_virt.log" | head -n 1)"

echo ""
echo "=== 2. Compile Freestanding C Harness SIPs & Verify ZERO libc Symbols (nm -u) ==="
CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -Werror -Wframe-larger-than=2048 -I$ROOT/tender"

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

cat > "$TMP/prod_hello.c" <<'EOF'
#include "ixos_abi.h"
uint64_t prod_hello_main(void *region_base) {
    (void)region_base;
    const char *msg = "STAGE2D_PROD_ED25519_SIP_OK\n";
    (void)ixos_io(IXOS_IO_WRITE, 1ULL, msg, 28ULL);
    return 0ULL;
}
EOF

cc -c $CFLAGS "$ROOT/demos/linux_net_sip.c"        -o "$TMP/linux_net.o"
cc -c $CFLAGS "$ROOT/demos/stage2_net_demo_sips.c" -o "$TMP/stage2_demo.o"
cc -c $CFLAGS "$TMP/hello_remote.c"                -o "$TMP/hello_remote.o"
cc -c $CFLAGS "$TMP/prod_hello.c"                  -o "$TMP/prod_hello.o"

for obj in "$TMP/linux_net.o" "$TMP/stage2_demo.o" "$TMP/hello_remote.o" "$TMP/prod_hello.o"; do
    BAD_SYMS="$(nm -u "$obj" | awk '{print $NF}' | grep -v '^ixos_' || true)"
    if [[ -n "$BAD_SYMS" ]]; then
        echo "FAIL: forbidden undefined symbols in $obj: $BAD_SYMS" >&2
        exit 1
    fi
done
echo "  all 4 C harness objects import ONLY ixos_* runtime stubs (0 libc calls)"

"$PACK" pack "$TMP/linux_net.o" -o "$TMP/linux_net.ixsip" \
    --entry "linux_net_main=${NET_SERVER_ADDR}:monadic" >/dev/null

"$PACK" pack "$TMP/stage2_demo.o" -o "$TMP/stage2_demo.ixsip" \
    --entry "stage2_mock_dns_server_main=${S2_MOCK_DNS_ADDR}:monadic" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
      --param "chan-send:${NAT_WORD_T}" --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2_enc_server_main=${S2_ENC_SERVER_ADDR}:monadic" \
      --param "chan-send:${NET_REQ_T}" --param "chan-recv:${NET_RESP_T}" \
      --param "chan-send:${NAT_WORD_T}" --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2_tls_client_main=${S2_TLS_CLIENT_ADDR}:monadic" \
      --param "chan-send:${TLS_REQ_T}" --param "chan-recv:${TLS_RESP_T}" \
      --param "word:${NAT_WORD_T}" --param "word:${NAT_WORD_T}" \
      --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2c_dns_orch_main=${S2C_DNS_ORCH_ADDR}:monadic" \
    --entry "stage2c_dns_client_main=${S2C_DNS_CLIENT_ADDR}:monadic" \
      --param "chan-send:${DNS_REQ_T}" --param "chan-recv:${DNS_RESP_T}" \
      --param "chan-send:${NAT_WORD_T}" \
    --entry "stage2_idle_reap_client_main=${S2_IDLE_REAP_ADDR}:monadic" >/dev/null

"$PACK" pack "$TMP/hello_remote.o" -o "$STORE/hello_remote.ixsip" \
    --entry "remote_hello_main=${REMOTE_HELLO_ADDR}:monadic" \
      --param "chan-send:${NAT_WORD_T}" >/dev/null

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
echo "=== 3. Boot 4-Core $(basename "$DAEMON") (Phase 1: Suites A, B, C, E) ==="
"$DAEMON" --cores 4 --slabs 64 --net-loopback --store-dir "$STORE" \
    --socket "$SOCK1" --dev-allow-unsigned >"$LOG1" 2>&1 &
DAEMON_PID=$!
ACTIVE_SOCK="$SOCK1"
for _ in $(seq 1 60); do [[ -S "$SOCK1" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK1" ]]; then
    echo "FAIL: daemon did not open $SOCK1" >&2
    cat "$LOG1" >&2 || true
    exit 1
fi

"$CTL" --socket "$SOCK1" account 1000 56 100 >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/linux_net.ixsip"          >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/stage2_demo.ixsip"        >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/ix_dns_resolver.ixsip"    >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/ix_crypto_proxy.ixsip"    >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/ix_virt_net.ixsip"        >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/ix_net_udp_echo.ixsip"    >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/ix_net_http_server.ixsip" >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/ix_net_http_client.ixsip" >/dev/null
"$CTL" --socket "$SOCK1" load "$TMP/suiteb_launcher.ixsip"    >/dev/null
# NOTE: `hello_remote.ixsip` is intentionally NOT preloaded!

echo ""
echo "=== Suite A: 100% Pure-Ix Isolated DNS Resolver SIP (ix_dns_resolver.ixsip) ==="
LOG_A=$(( $(wc -l < "$LOG1") + 1 ))
"$CTL" --socket "$SOCK1" spawn-net-bidir 0 \
    "$S2C_DNS_ORCH_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent "$SOCK1"
tail -n +"$LOG_A" "$LOG1"
tail -n +"$LOG_A" "$LOG1" | grep -Fq "STAGE2C_PURE_DNS_CLIENT_OK"
tail -n +"$LOG_A" "$LOG1" | grep -Fq "STAGE2C_DNS_ORCH_OK"
tail -n +"$LOG_A" "$LOG1" | grep -Fq "actor-log tag=760 v0=2 v1=3"
assert_zero_leaks "$SOCK1"

echo ""
echo "=== Suite B: 100% Pure-Ix AEAD + BLAKE3 Crypto Proxy SIP (ix_crypto_proxy.ixsip, capBitLoad) ==="
PRE_LK="$("$CTL" --socket "$SOCK1" lookup "$REMOTE_HELLO_ADDR")"
echo "  pre-fetch lookup REMOTE_HELLO_ADDR (MUST be NOT_FOUND): $PRE_LK"
echo "$PRE_LK" | grep -q "^OK NOT_FOUND"

LOG_B=$(( $(wc -l < "$LOG1") + 1 ))
"$CTL" --socket "$SOCK1" spawn-net-bidir 0 \
    "$S2C_CRYPTO_LAUNCHER_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent "$SOCK1"
tail -n +"$LOG_B" "$LOG1"
if tail -n +"$LOG_B" "$LOG1" | grep -Fq "actor-log tag=789"; then
    echo "FAIL: SuiteBLauncher reported an error (tag=789)!" >&2
    exit 1
fi
POST_LK="$("$CTL" --socket "$SOCK1" lookup "$REMOTE_HELLO_ADDR")"
echo "  post-fetch lookup REMOTE_HELLO_ADDR (MUST be FOUND):    $POST_LK"
echo "$POST_LK" | grep -q "^OK FOUND"
tail -n +"$LOG_B" "$LOG1" | grep -Fq "STAGE2B_TLS_CLIENT_OK"
tail -n +"$LOG_B" "$LOG1" | grep -Fq "REMOTE_ADMITTED_SIP_EXECUTED"
tail -n +"$LOG_B" "$LOG1" | grep -Fq "actor-log tag=780 v0=6 v1=1"
tail -n +"$LOG_B" "$LOG1" | grep -Eq "actor-log tag=785 v0=[0-9]+ v1=42"
assert_zero_leaks "$SOCK1"

echo ""
echo "=== Suite C: 100% Pure-Ix Zero-IoCap Virtual Switch SIP (ix_virt_net.ixsip — ZERO C!) ==="
LOG_C1=$(( $(wc -l < "$LOG1") + 1 ))
"$CTL" --socket "$SOCK1" spawn-bidir 0 \
    "$IX_NET_UDP_ECHO_ADDR" "$IX_VIRT_NET_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent "$SOCK1"
tail -n +"$LOG_C1" "$LOG1"
if tail -n +"$LOG_C1" "$LOG1" | grep -Fq "actor-log tag=739"; then
    echo "FAIL: pure-Ix UDP echo failed on pure-Ix ix_virt_net.ixsip!" >&2
    exit 1
fi
tail -n +"$LOG_C1" "$LOG1" | grep -Fq "actor-log tag=730 v0=15 v1=1"
tail -n +"$LOG_C1" "$LOG1" | grep -Eq "actor-log tag=770 v0=[0-9]+ v1=0"
assert_zero_leaks "$SOCK1"

LOG_C2=$(( $(wc -l < "$LOG1") + 1 ))
"$CTL" --socket "$SOCK1" spawn-bidir 0 \
    "$IX_NET_HTTP_SERVER_ADDR" "$IX_VIRT_NET_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent "$SOCK1"
tail -n +"$LOG_C2" "$LOG1"
if tail -n +"$LOG_C2" "$LOG1" | grep -Eq "actor-log tag=(719|729)"; then
    echo "FAIL: pure-Ix HTTP server/client failed on pure-Ix ix_virt_net.ixsip!" >&2
    exit 1
fi
tail -n +"$LOG_C2" "$LOG1" | grep -Fq "actor-log tag=720 v0=79 v1=5526"
tail -n +"$LOG_C2" "$LOG1" | grep -Fq "actor-log tag=710 v0=18088 v1=1"
tail -n +"$LOG_C2" "$LOG1" | grep -Eq "actor-log tag=770 v0=[0-9]+ v1=0"
assert_zero_leaks "$SOCK1"

echo ""
echo "=== Suite E: Hardening H.2 Active Idle-Socket Timeout Reaper (200ms self-attenuation) ==="
LOG_E=$(( $(wc -l < "$LOG1") + 1 ))
"$CTL" --socket "$SOCK1" spawn-net-bidir 0 \
    "$S2_IDLE_REAP_ADDR" "$NET_SERVER_ADDR" "$NET_REQ_T" "$NET_RESP_T" 8
wait_quiescent "$SOCK1"
tail -n +"$LOG_E" "$LOG1"
tail -n +"$LOG_E" "$LOG1" | grep -Fq "NET_IDLE_REAP_OK"
tail -n +"$LOG_E" "$LOG1" | grep -Fq "STAGE2_IDLE_REAP_CLIENT_OK"
assert_zero_leaks "$SOCK1"

stop_daemon

echo ""
echo "=== Suite D: Stage 2D Production Ed25519 .recheckCert Admission (NO --dev-allow-unsigned!) ==="
# Standard RFC 8032 Ed25519 32-byte test seeds
RFC8032_SEED1="9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
RFC8032_SEED2="4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"

# Suite D uses Ed25519 `keygen` and `--sign-recheck` (implemented in `ixos-compile`).
SIGN_PACK="$BIN/ixos-compile"

PINNED_VK="$("$SIGN_PACK" keygen "$RFC8032_SEED1")"
WRONG_VK="$("$SIGN_PACK" keygen "$RFC8032_SEED2")"
echo "  pinnedVk (SEED1) = $PINNED_VK"
echo "  wrongVk  (SEED2) = $WRONG_VK"
[[ ${#PINNED_VK} -eq 64 && "$PINNED_VK" != "$WRONG_VK" ]]

"$PACK" pack "$TMP/prod_hello.o" -o "$TMP/prod_unsigned.ixsip" \
    --entry "prod_hello_main=${PROD_HELLO_ADDR}:monadic" >/dev/null
"$SIGN_PACK" pack "$TMP/prod_hello.o" -o "$TMP/prod_signed_ok.ixsip" \
    --entry "prod_hello_main=${PROD_HELLO_ADDR}:monadic" \
    --sign-recheck "$RFC8032_SEED1" >/dev/null
"$SIGN_PACK" pack "$TMP/prod_hello.o" -o "$TMP/prod_signed_wrongkey.ixsip" \
    --entry "prod_hello_main=${PROD_HELLO_ADDR}:monadic" \
    --sign-recheck "$RFC8032_SEED2" >/dev/null

# Flip 1 bit in the final byte of the trailing 64-byte Ed25519 signature (valid wire format, invalid sig!)
python3 - "$TMP/prod_signed_ok.ixsip" "$TMP/prod_signed_tampered.ixsip" <<'PY'
import sys
data = bytearray(open(sys.argv[1], "rb").read())
data[-1] ^= 0x01
open(sys.argv[2], "wb").write(data)
PY

# Boot production daemon WITHOUT --dev-allow-unsigned!
"$DAEMON" --cores 4 --slabs 64 --socket "$SOCK2" --pinned-vk "$PINNED_VK" >"$LOG2" 2>&1 &
DAEMON_PID=$!
ACTIVE_SOCK="$SOCK2"
for _ in $(seq 1 60); do [[ -S "$SOCK2" ]] && break; sleep 0.05; done
if [[ ! -S "$SOCK2" ]]; then
    echo "FAIL: production daemon did not open $SOCK2" >&2
    cat "$LOG2" >&2 || true
    exit 1
fi

"$CTL" --socket "$SOCK2" account 1000 56 100 >/dev/null

# Negative control 1: unsigned `.devUnsigned` MUST be rejected!
if OUT_U="$("$CTL" --socket "$SOCK2" load "$TMP/prod_unsigned.ixsip" 2>&1)"; then
    echo "FAIL: unsigned .ixsip was unexpectedly admitted in production mode! Output: $OUT_U" >&2
    exit 1
fi
echo "  unsigned .ixsip rejected:     $OUT_U"
echo "$OUT_U" | grep -Fq "ERR admission rejected"

# Negative control 2: wrong-key Ed25519 `.recheckCert` MUST be rejected!
if OUT_W="$("$CTL" --socket "$SOCK2" load "$TMP/prod_signed_wrongkey.ixsip" 2>&1)"; then
    echo "FAIL: wrong-key .ixsip was unexpectedly admitted! Output: $OUT_W" >&2
    exit 1
fi
echo "  wrong-key .ixsip rejected:    $OUT_W"
echo "$OUT_W" | grep -Fq "ERR admission rejected"

# Negative control 3: 1-byte tampered Ed25519 signature MUST be rejected!
if OUT_T="$("$CTL" --socket "$SOCK2" load "$TMP/prod_signed_tampered.ixsip" 2>&1)"; then
    echo "FAIL: tampered-cert .ixsip was unexpectedly admitted! Output: $OUT_T" >&2
    exit 1
fi
echo "  tampered-cert .ixsip rejected: $OUT_T"
echo "$OUT_T" | grep -Fq "ERR admission rejected"

# Confirm PROD_HELLO_ADDR is still NOT in the Monitor after all 3 rejected loads!
"$CTL" --socket "$SOCK2" lookup "$PROD_HELLO_ADDR" | grep -q "^OK NOT_FOUND"

# Positive control: valid Ed25519-signed `.recheckCert` MUST be admitted and executed!
OUT_OK="$("$CTL" --socket "$SOCK2" load "$TMP/prod_signed_ok.ixsip")"
echo "  valid Ed25519 .ixsip admitted: $OUT_OK"
echo "$OUT_OK" | grep -q "^OK LOADED"

"$CTL" --socket "$SOCK2" spawn 0 "$PROD_HELLO_ADDR"
wait_quiescent "$SOCK2"
cat "$LOG2"
grep -Fq "STAGE2D_PROD_ED25519_SIP_OK" "$LOG2"
assert_zero_leaks "$SOCK2"

stop_daemon

echo ""
echo "=== STAGE 2C PURE-IX SERVICES + STAGE 2D PRODUCTION ED25519 + HARDENING H.2 DEMO PASSED ==="
