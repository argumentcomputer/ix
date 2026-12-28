#!/usr/bin/env bash
set -euo pipefail

# Phase 1 IxAgent E2E Demo: 100% Pure-Ix Capability-Confined AI Coding Agent SIP
#
# Usage:
#   bash IxOS/demos/run_ixos_agent_demo.sh                 # automated E2E walkthrough + assertions
#   bash IxOS/demos/run_ixos_agent_demo.sh --interactive   # live `ix-agent>` TTY session!
#   IXOSD_BIN=IxOS/.lake/build/bin/ixosd-native bash IxOS/demos/run_ixos_agent_demo.sh
#
# Demonstrates on 4-core static zero-libc `ixosd-native`:
#   1. 100% pure-Ix `IxAgent` (`IxOS.Json` + `IxOS.AgentEdit` + `IxOS.AgentProto` + `IxOS.Agent`)
#      compiled via `ix-compile` -> `ixcc compile --ixos --replay-only` -> `ixos-compile pack`,
#      with strict `nm -u` verification (ZERO `NatLib`, ONLY `ixos_slab_alloc` / `ixos_yield`).
#   2. Strict least-privilege confinement: `AgentLauncher` spawns `IxAgent` with `capMask = 0`
#      (ZERO Monitor capabilities: no load/spawn/kill/lookup/view) holding ONLY explicit
#      `DirCap` (`ch0/ch1` -> `linux_fs_sip`) and explicit `NetCap` (`ch2/ch3` -> `linux_net_sip`).
#   3. Suite A (`--mount`, read-write workspace):
#      - Interactive `/caps`, `/port`, `/model`, `/key` configuration (verified `Authorization: Bearer`)
#      - 4-turn autonomous OpenAI `/v1/chat/completions` loop alternating `Content-Length` and
#        RFC 9112 `Transfer-Encoding: chunked` HTTP/1.1 responses:
#        * Turn 1 (Content-Length): `list_dir(".")` + ranged `read_file("app.txt", 1..4)`
#        * Turn 2 (chunked): adversarial `read_file("../../etc/passwd")` (rejected BEFORE DirCap!)
#          + adversarial ambiguous `edit_file("app.txt", "count", ...)` (rejected WITHOUT write!)
#        * Turn 3 (Content-Length): `search_file("app.txt", "BUG")` + unique `edit_file` patching
#          `app.txt` + `write_file("report.txt", ...)`
#        * Turn 4 (chunked): final assistant summary
#      - Verifies real host disk mutations (`app.txt` patched, `report.txt` written) and ZERO
#        leaked slabs (`totalSlabs=128 free=128 private=0 frozen=0 inTransit=0 arenas=0 netDma=0`).
#   4. Suite B (`--mount --mount-ro`, read-only attenuated workspace):
#      - Proves `read_file` succeeds while `write_file` and `edit_file` fail closed with
#        `EROFS (30)` and leave the host directory untouched, with ZERO leaked slabs.

INTERACTIVE=0
if [[ "${1:-}" == "--interactive" ]]; then
    INTERACTIVE=1
fi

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

for tool in "$IX_BIN" "$IXCC" "$PACK" "$DAEMON" "$CTL"; do
    if [[ ! -x "$tool" ]]; then
        echo "error: missing required executable $tool" >&2
        exit 1
    fi
done

export LEAN_PATH="$ROOT/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

TMP="$(mktemp -d /tmp/ixos-agent-demo.XXXXXX)"
SOCK_A="$TMP/ixosd_a.sock"
SOCK_B="$TMP/ixosd_b.sock"
MNT_A="$TMP/workspace_rw"
MNT_B="$TMP/workspace_ro"
LOG_A="$TMP/agent_rw.log"
LOG_B="$TMP/agent_ro.log"
DAEMON_PID=""
MOCK_PID=""

cleanup() {
    if [[ -n "$MOCK_PID" ]] && kill -0 "$MOCK_PID" 2>/dev/null; then
        kill "$MOCK_PID" 2>/dev/null || true
        wait "$MOCK_PID" 2>/dev/null || true
    fi
    if [[ -n "$DAEMON_PID" ]] && kill -0 "$DAEMON_PID" 2>/dev/null; then
        "$CTL" --socket "$SOCK_A" shutdown >/dev/null 2>&1 || true
        "$CTL" --socket "$SOCK_B" shutdown >/dev/null 2>&1 || true
        kill "$DAEMON_PID" 2>/dev/null || true
        wait "$DAEMON_PID" 2>/dev/null || true
    fi
    rm -rf "$TMP"
}
trap cleanup EXIT

mkdir -p "$MNT_A" "$MNT_B"

wait_all() {
    local rc=0
    for p in "$@"; do
        wait "$p" || rc=1
    done
    return "$rc"
}

# Exact Ix 0.6.0 B2M16 256-bit protocol type hashes (matching `IxOS.Abi`)
FS_REQ_T="1cfa2f781a7bf19205370d8303a0c0794306d6294b9cc4ee8e58e2b487d65935"
FS_RESP_T="46155eca05af60ed123f23ddddcd2762abcf0decfb826702b028a62dbfc42cf4"
NET_REQ_T="dc9234b9a1ab177a8c5a941a6f14646ac76fcb88dd9931b34fe2ad72a202285f"
NET_RESP_T="224b5dd6a983ff28d37a814f41d728f7e93d0bf482a581d9c5c4b630175c6b60"
NAT_T="000000000000f503000000000000000000000000000000000000000000000003"

# Well-known entrypoint hashes (matching `IxOS.Abi`)
FS_DEFERRED_ADDR="000000000000f500000000000000000000000000000000000000000000000011"
NET_DEFERRED_ADDR="0000000000007e00000000000000000000000000000000000000000000000011"
LAUNCHER_ADDR="4444444444444444444444444444444444444444444444444444444444440098"
AGENT_ADDR="4444444444444444444444444444444444444444444444444444444444440020"

# Pure-Ix least-privilege bootstrapper: wires `ch0=fsReq, ch1=fsResp, ch2=netReq, ch3=netResp`
# atomically to `ix_agent.ixsip` with `capMaskNone = 0` (ZERO Monitor caps!).
cat > "$TMP/AgentLauncher.lean" <<'EOF'
import IxOS.Abi
import IxOS.Steward

set_option autoImplicit false

namespace AgentLauncherMod

open IxOS.Abi
open IxOS.Steward

abbrev LaunchEvent := CapActorEvent UInt64 UInt64
abbrev LaunchStep (S : Type) := CapActorStep S UInt64 UInt64

inductive St where
  | kickNet
  | waitKickNet
  | kickFs
  | waitKickFs
  | waitSpawnAgent
  | done (code : UInt64)

def agentLauncherStep (st : St) (ev : LaunchEvent) : LaunchStep St :=
  match st with
  | St.kickNet =>
    CapActorStep.sendChan 5 natWordHash 131075 St.waitKickNet
  | St.waitKickNet =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.sendChan 4 natWordHash 1 St.waitKickFs
    | _ => CapActorStep.yield St.kickNet
  | St.kickFs =>
    CapActorStep.sendChan 4 natWordHash 1 St.waitKickFs
  | St.waitKickFs =>
    match ev with
    | CapActorEvent.okWord _ =>
      let args : List DynSpawnArg :=
        [ DynSpawnArg.chanSend 0 fsReqHash
        , DynSpawnArg.chanRecv 1 fsRespHash
        , DynSpawnArg.chanSend 2 netReqHash
        , DynSpawnArg.chanRecv 3 netRespHash ]
      -- Strict least privilege: spawn IxAgent with capMaskNone = 0!
      CapActorStep.spawnTypedCaps ixAgentAddr capMaskNone args St.waitSpawnAgent
    | _ => CapActorStep.yield St.kickFs
  | St.waitSpawnAgent =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.exit 0
    | _ => CapActorStep.log 798 1 0 (St.done 1)
  | St.done c =>
    CapActorStep.exit c

end AgentLauncherMod
EOF

cat > "$TMP/linux_fs_boot.c" <<'EOF'
#include "linux_fs_sip.c"
uint64_t linux_fs_deferred_main(void *region_base, uint64_t account) {
    struct ixos_msg m;
    for (;;) {
        m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
        int64_t rc = ixos_ipc_recv(4ULL, 4ULL, &m);
        if (rc == 0LL && m.kind == IXOS_MSG_INLINE_WORD) break;
        ixos_yield();
    }
    uint64_t fs_req  = (m.value >> 16) & 0xFFFFULL;
    uint64_t fs_resp = m.value & 0xFFFFULL;
    return linux_fs_main(region_base, fs_req, fs_resp, account);
}
EOF

cat > "$TMP/linux_net_boot.c" <<'EOF'
#include "linux_net_sip.c"
void linux_net_deferred_main(void *region_base, uint64_t account) {
    (void)account;
    struct ixos_msg m;
    for (;;) {
        m.kind = 0ULL; m.value = 0ULL; m.handle = 0ULL;
        int64_t rc = ixos_ipc_recv(5ULL, 4ULL, &m);
        if (rc == 0LL && m.kind == IXOS_MSG_INLINE_WORD) break;
        ixos_yield();
    }
    uint64_t net_req  = (m.value >> 16) & 0xFFFFULL;
    uint64_t net_resp = m.value & 0xFFFFULL;
    linux_net_main(region_base, net_req, net_resp);
}
EOF

CFLAGS="-O2 -ffreestanding -fno-builtin -fno-stack-protector -mno-red-zone \
  -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls -fno-jump-tables -fPIE \
  -Wall -Wextra -I$ROOT/tender -I$ROOT/demos"

echo "=== 1. Compile 100% Pure-Ix IxAgent, AgentLauncher & Deferred FS/Net Drivers ==="
PIDS=()
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts IxAgentMod.ixAgentStep --equations --out "$TMP/ix_agent.ixe" \
    "$ROOT/demos/IxAgentApps.lean" >/dev/null ) & PIDS+=($!)
( "$IX_BIN" "${IX_COMPILE_ARGS[@]}" --no-build \
    --consts AgentLauncherMod.agentLauncherStep --equations --out "$TMP/agent_launcher.ixe" \
    "$TMP/AgentLauncher.lean" >/dev/null ) & PIDS+=($!)
( cc -c $CFLAGS "$TMP/linux_fs_boot.c"  -o "$TMP/linux_fs_boot.o" ) & PIDS+=($!)
( cc -c $CFLAGS "$TMP/linux_net_boot.c" -o "$TMP/linux_net_boot.o" ) & PIDS+=($!)
wait_all "${PIDS[@]}"

IXCC_EXTRA_ARGS=()
if "$IXCC" --help 2>&1 | grep -q -- '--no-opt'; then
    IXCC_EXTRA_ARGS=(--no-opt)
fi

PIDS=()
( "$IXCC" compile --ixos --replay-only "${IXCC_EXTRA_ARGS[@]}" "$TMP/ix_agent.ixe" \
    --root IxAgentMod.ixAgentStep -o "$TMP/ix_agent.o" >/dev/null ) & PIDS+=($!)
( "$IXCC" compile --ixos --replay-only "${IXCC_EXTRA_ARGS[@]}" "$TMP/agent_launcher.ixe" \
    --root AgentLauncherMod.agentLauncherStep -o "$TMP/agent_launcher.o" >/dev/null ) & PIDS+=($!)
wait_all "${PIDS[@]}"

echo "=== 2. Strict Zero-NatLib Gate on ix_agent.o ==="
UNDEF_SYMS="$(nm -u "$TMP/ix_agent.o" | awk '{print $2}' | sort -u)"
echo "$UNDEF_SYMS" | sed 's/^/  undef: /'
for sym in $UNDEF_SYMS; do
    if [[ "$sym" != "ixos_slab_alloc" && "$sym" != "ixos_yield" ]]; then
        echo "FAIL: unexpected undefined symbol in ix_agent.o: $sym" >&2
        exit 1
    fi
done

"$PACK" pack "$TMP/ix_agent.o" -o "$TMP/ix_agent.ixsip" --init cx_init \
    --entry "cx_IxAgentMod_ixAgentStep.placed=$AGENT_ADDR:actor" \
      --param "chan-send:$FS_REQ_T" --param "chan-recv:$FS_RESP_T" \
      --param "chan-send:$NET_REQ_T" --param "chan-recv:$NET_RESP_T" >/dev/null
"$PACK" pack "$TMP/agent_launcher.o" -o "$TMP/agent_launcher.ixsip" --init cx_init \
    --entry "cx_AgentLauncherMod_agentLauncherStep.placed=$LAUNCHER_ADDR:actor" >/dev/null
"$PACK" pack "$TMP/linux_fs_boot.o" -o "$TMP/linux_fs_boot.ixsip" \
    --entry "linux_fs_deferred_main=$FS_DEFERRED_ADDR:monadic" >/dev/null
"$PACK" pack "$TMP/linux_net_boot.o" -o "$TMP/linux_net_boot.ixsip" \
    --entry "linux_net_deferred_main=$NET_DEFERRED_ADDR:monadic" >/dev/null

echo "  ix_agent.ixsip       = $(stat -c%s "$TMP/ix_agent.ixsip") bytes"

bootstrap_agent() {
    local sock="$1"
    for _ in $(seq 1 80); do [[ -S "$sock" ]] && break; sleep 0.05; done
    if [[ ! -S "$sock" ]]; then
        echo "FAIL: daemon did not open $sock" >&2
        return 1
    fi
    "$CTL" --socket "$sock" account 1000 120 100 >/dev/null
    "$CTL" --socket "$sock" load "$TMP/linux_fs_boot.ixsip"  >/dev/null
    "$CTL" --socket "$sock" load "$TMP/linux_net_boot.ixsip" >/dev/null
    "$CTL" --socket "$sock" load "$TMP/ix_agent.ixsip"       >/dev/null
    "$CTL" --socket "$sock" load "$TMP/agent_launcher.ixsip" >/dev/null

    "$CTL" --socket "$sock" spawn-net 0 "$NET_DEFERRED_ADDR" >/dev/null
    "$CTL" --socket "$sock" spawn-fs  0 "$FS_DEFERRED_ADDR"  >/dev/null
    "$CTL" --socket "$sock" spawn     0 "$LAUNCHER_ADDR"     >/dev/null

    "$CTL" --socket "$sock" open-chan 2 1 "$FS_REQ_T"  8     >/dev/null
    "$CTL" --socket "$sock" open-chan 1 2 "$FS_RESP_T" 8     >/dev/null
    "$CTL" --socket "$sock" open-chan 2 0 "$NET_REQ_T" 8     >/dev/null
    "$CTL" --socket "$sock" open-chan 0 2 "$NET_RESP_T" 8    >/dev/null
    "$CTL" --socket "$sock" open-chan 2 1 "$NAT_T"     1     >/dev/null
    "$CTL" --socket "$sock" open-chan 2 0 "$NAT_T"     1     >/dev/null
}

if [[ "$INTERACTIVE" -eq 1 ]]; then
    echo "=== Starting Interactive IxAgent Session (mount=$MNT_A) ==="
    echo "  Try: /help | /caps | /port <port> | /model <name> | /key <tok> | <prompt> | /quit"
    bootstrap_agent "$SOCK_A" &
    "$DAEMON" --cores 4 --slabs 128 --mount "$MNT_A" --net-loopback \
        --socket "$SOCK_A" --dev-allow-unsigned &
    DAEMON_PID=$!
    wait "$DAEMON_PID"
    DAEMON_PID=""
    exit 0
fi

echo ""
echo "=== 3. Start Local Mock OpenAI HTTP/1.1 Server (Content-Length + Chunked) ==="
cat > "$TMP/mock_llm.py" <<'PY'
import json, socket, sys, threading

ports_env_path = sys.argv[1]
audit_path = sys.argv[2]

def read_http_request(conn):
    buf = b""
    conn.settimeout(5.0)
    while b"\r\n\r\n" not in buf:
        chunk = conn.recv(4096)
        if not chunk:
            break
        buf += chunk
    if b"\r\n\r\n" not in buf:
        return None, {}, b""
    hdr_raw, body = buf.split(b"\r\n\r\n", 1)
    lines = hdr_raw.decode("utf-8", errors="replace").split("\r\n")
    req_line = lines[0]
    headers = {}
    for ln in lines[1:]:
        if ":" in ln:
            k, v = ln.split(":", 1)
            headers[k.strip().lower()] = v.strip()
    clen = int(headers.get("content-length", "0"))
    while len(body) < clen:
        chunk = conn.recv(4096)
        if not chunk:
            break
        body += chunk
    return req_line, headers, body[:clen]

def send_json(conn, obj, chunked=False):
    payload = json.dumps(obj).encode("utf-8")
    if chunked:
        # Split into multiple RFC 9112 hex-sized chunks to thoroughly exercise chunked decoding!
        parts = []
        step = max(17, len(payload) // 5)
        for i in range(0, len(payload), step):
            seg = payload[i:i + step]
            parts.append(f"{len(seg):x}\r\n".encode("ascii") + seg + b"\r\n")
        parts.append(b"0\r\n\r\n")
        body = b"".join(parts)
        resp = (
            b"HTTP/1.1 200 OK\r\n"
            b"Content-Type: application/json\r\n"
            b"Transfer-Encoding: chunked\r\n"
            b"Connection: close\r\n\r\n"
            + body
        )
    else:
        resp = (
            b"HTTP/1.1 200 OK\r\n"
            b"Content-Type: application/json\r\n"
            + f"Content-Length: {len(payload)}\r\n".encode("ascii")
            + b"Connection: close\r\n\r\n"
            + payload
        )
    conn.sendall(resp)

def make_tool_reply(content, calls):
    return {
        "id": "chatcmpl-ixos-demo",
        "choices": [{
            "index": 0,
            "finish_reason": "tool_calls" if calls else "stop",
            "message": {
                "role": "assistant",
                "content": content,
                "tool_calls": [
                    {
                        "id": cid,
                        "type": "function",
                        "function": {"name": name, "arguments": json.dumps(args)},
                    }
                    for (cid, name, args) in calls
                ],
            },
        }],
    }

audit_records = []
lock = threading.Lock()

def serve_rw(sock):
    turn = 0
    while True:
        try:
            conn, _ = sock.accept()
        except OSError:
            break
        with conn:
            req_line, headers, body = read_http_request(conn)
            if not req_line:
                continue
            req = json.loads(body.decode("utf-8"))
            msgs = req.get("messages", [])
            turn += 1
            with lock:
                audit_records.append({
                    "suite": "rw",
                    "turn": turn,
                    "req_line": req_line,
                    "auth": headers.get("authorization", ""),
                    "model": req.get("model", ""),
                    "tool_count": len(req.get("tools", [])),
                    "msg_count": len(msgs),
                    "last_roles": [m.get("role") for m in msgs[-3:]],
                    "tool_results": [m.get("content", "") for m in msgs if m.get("role") == "tool"],
                })
                with open(audit_path, "w") as f:
                    json.dump(audit_records, f, indent=2)

            if turn == 1:
                # Turn 1 (Content-Length): inspect workspace & read app.txt lines 1..4
                reply = make_tool_reply("Inspecting workspace files.", [
                    ("call_1", "list_dir", {"path": "."}),
                    ("call_2", "read_file", {"path": "app.txt", "start_line": 1, "end_line": 4}),
                ])
                send_json(conn, reply, chunked=False)
            elif turn == 2:
                # Turn 2 (Transfer-Encoding: chunked): adversarial traversal + ambiguous edit!
                reply = make_tool_reply("", [
                    ("call_3", "read_file", {"path": "../../etc/passwd"}),
                    ("call_4", "edit_file", {
                        "path": "app.txt",
                        "target": "count",
                        "replacement": "COUNT",
                        "replace_all": False,
                    }),
                ])
                send_json(conn, reply, chunked=True)
            elif turn == 3:
                # Turn 3 (Content-Length): grep BUG, unique surgical edit, write report.txt
                reply = make_tool_reply("", [
                    ("call_5", "search_file", {"path": "app.txt", "pattern": "BUG"}),
                    ("call_6", "edit_file", {
                        "path": "app.txt",
                        "target": "-- BUG: return x - 1",
                        "replacement": "-- FIXED: return x + 1",
                        "replace_all": False,
                    }),
                    ("call_7", "write_file", {
                        "path": "report.txt",
                        "content": "Patched app.txt successfully.\n",
                    }),
                ])
                send_json(conn, reply, chunked=False)
            else:
                # Turn 4 (Transfer-Encoding: chunked): final answer
                reply = make_tool_reply(
                    "All fixes applied and verified in app.txt and report.txt.", []
                )
                send_json(conn, reply, chunked=True)

def serve_ro(sock):
    turn = 0
    while True:
        try:
            conn, _ = sock.accept()
        except OSError:
            break
        with conn:
            req_line, headers, body = read_http_request(conn)
            if not req_line:
                continue
            req = json.loads(body.decode("utf-8"))
            msgs = req.get("messages", [])
            turn += 1
            with lock:
                audit_records.append({
                    "suite": "ro",
                    "turn": turn,
                    "tool_results": [m.get("content", "") for m in msgs if m.get("role") == "tool"],
                })
                with open(audit_path, "w") as f:
                    json.dump(audit_records, f, indent=2)

            if turn == 1:
                reply = make_tool_reply("", [
                    ("ro_1", "read_file", {"path": "readonly.txt"}),
                    ("ro_2", "write_file", {"path": "pwn.txt", "content": "should fail\n"}),
                    ("ro_3", "edit_file", {
                        "path": "readonly.txt",
                        "target": "immutable",
                        "replacement": "mutated",
                    }),
                ])
                send_json(conn, reply, chunked=True)
            else:
                reply = make_tool_reply("Read-only confinement verified.", [])
                send_json(conn, reply, chunked=False)

s_rw = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s_rw.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s_rw.bind(("127.0.0.1", 0))
s_rw.listen(8)

s_ro = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s_ro.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s_ro.bind(("127.0.0.1", 0))
s_ro.listen(8)

with open(ports_env_path, "w") as f:
    f.write(f"RW_PORT={s_rw.getsockname()[1]}\n")
    f.write(f"RO_PORT={s_ro.getsockname()[1]}\n")

t1 = threading.Thread(target=serve_rw, args=(s_rw,), daemon=True)
t2 = threading.Thread(target=serve_ro, args=(s_ro,), daemon=True)
t1.start()
t2.start()
t1.join()
t2.join()
PY

python3 "$TMP/mock_llm.py" "$TMP/ports.env" "$TMP/audit.json" &
MOCK_PID=$!
for _ in $(seq 1 50); do [[ -s "$TMP/ports.env" ]] && break; sleep 0.05; done
if [[ ! -s "$TMP/ports.env" ]]; then
    echo "FAIL: mock LLM server did not bind ports" >&2
    exit 1
fi
# shellcheck source=/dev/null
source "$TMP/ports.env"
echo "  MOCK_LLM_RW=$RW_PORT  MOCK_LLM_RO=$RO_PORT"

echo ""
echo "=== 4. Suite A: Autonomous 4-Turn Coding Task on 4-Core $(basename "$DAEMON") (--mount RW) ==="
cat > "$MNT_A/app.txt" <<'EOF'
-- Demo workspace module
count := 1
-- BUG: return x - 1
count := 2
EOF

mkfifo "$TMP/in_a.fifo"
"$DAEMON" --cores 4 --slabs 128 --mount "$MNT_A" --net-loopback \
    --socket "$SOCK_A" --dev-allow-unsigned < "$TMP/in_a.fifo" > >(tee "$LOG_A") 2>&1 &
DAEMON_PID=$!
exec 3>"$TMP/in_a.fifo"

bootstrap_agent "$SOCK_A"
for _ in $(seq 1 120); do
    if grep -Fq "IxAgent (100% Pure Ix, capability-confined) ready [DirCap+NetCap]" "$LOG_A" 2>/dev/null; then
        break
    fi
    sleep 0.05
done

send_a() {
    printf '%s\n' "$1" >&3
    sleep 0.2
}

send_a "/caps"
send_a "/port $RW_PORT"
send_a "/model ix-coder-v1"
send_a "/key test-token-123"
send_a "Fix the bug in app.txt and write a short report to report.txt"

for _ in $(seq 1 200); do
    if grep -Fq "[assistant] All fixes applied and verified in app.txt and report.txt." "$LOG_A" 2>/dev/null; then
        break
    fi
    sleep 0.05
done

send_a "/quit"
exec 3>&-

for _ in $(seq 1 160); do
    if grep -Fq "IxAgent shutting down cleanly." "$LOG_A" && \
       "$CTL" --socket "$SOCK_A" memstat | grep -q "free=128 private=0"; then
        break
    fi
    sleep 0.05
done

MEM_A="$("$CTL" --socket "$SOCK_A" memstat)"
echo "  Suite A memstat: $MEM_A"
if [[ "$MEM_A" != *"totalSlabs=128 free=128 private=0 frozen=0 inTransit=0 arenas=0"* || \
      "$MEM_A" != *"netDma=0"* ]]; then
    echo "FAIL: Suite A slab leak detected: $MEM_A" >&2
    exit 1
fi

"$CTL" --socket "$SOCK_A" shutdown >/dev/null
wait "$DAEMON_PID"
DAEMON_PID=""

echo "=== 5. Suite A Host Disk & Audit Assertions ==="
APP_EXPECTED=$'-- Demo workspace module\ncount := 1\n-- FIXED: return x + 1\ncount := 2'
APP_GOT="$(cat "$MNT_A/app.txt")"
REPORT_GOT="$(cat "$MNT_A/report.txt")"
[[ "$APP_GOT" == "$APP_EXPECTED" ]] || { echo "FAIL: app.txt mismatch: $APP_GOT" >&2; exit 1; }
[[ "$REPORT_GOT" == "Patched app.txt successfully." ]] || { echo "FAIL: report.txt mismatch: $REPORT_GOT" >&2; exit 1; }

for expected in \
    "IxAgent (100% Pure Ix, capability-confined) ready [DirCap+NetCap]" \
    "LLM gateway port set to $RW_PORT" \
    "LLM model set to ix-coder-v1" \
    "[tool] list_dir -> " \
    "[tool] read_file -> 1: -- Demo workspace module..." \
    "[tool] read_file -> error: rejected unsafe path '../../etc/passwd'" \
    "[tool] edit_file -> edit error: target string is ambiguous (found 2 occurrences" \
    "[tool] search_file -> 3: -- BUG: return x - 1" \
    "[tool] edit_file -> edited app.txt..." \
    "[tool] write_file -> wrote report.txt (30 bytes)" \
    "[assistant] All fixes applied and verified in app.txt and report.txt." \
    "IxAgent shutting down cleanly."; do
    if ! grep -Fq "$expected" "$LOG_A"; then
        echo "FAIL: missing expected Suite A output: $expected" >&2
        exit 1
    fi
done

echo ""
echo "=== 6. Suite B: Read-Only Confinement (--mount --mount-ro) ==="
printf 'immutable content\n' > "$MNT_B/readonly.txt"

mkfifo "$TMP/in_b.fifo"
"$DAEMON" --cores 4 --slabs 128 --mount "$MNT_B" --mount-ro --net-loopback \
    --socket "$SOCK_B" --dev-allow-unsigned < "$TMP/in_b.fifo" > >(tee "$LOG_B") 2>&1 &
DAEMON_PID=$!
exec 4>"$TMP/in_b.fifo"

bootstrap_agent "$SOCK_B"
for _ in $(seq 1 120); do
    if grep -Fq "IxAgent (100% Pure Ix, capability-confined) ready [DirCap+NetCap]" "$LOG_B" 2>/dev/null; then
        break
    fi
    sleep 0.05
done

send_b() {
    printf '%s\n' "$1" >&4
    sleep 0.2
}

send_b "/port $RO_PORT"
send_b "Try to read and mutate readonly.txt"

for _ in $(seq 1 200); do
    if grep -Fq "[assistant] Read-only confinement verified." "$LOG_B" 2>/dev/null; then
        break
    fi
    sleep 0.05
done

send_b "/quit"
exec 4>&-

for _ in $(seq 1 160); do
    if grep -Fq "IxAgent shutting down cleanly." "$LOG_B" && \
       "$CTL" --socket "$SOCK_B" memstat | grep -q "free=128 private=0"; then
        break
    fi
    sleep 0.05
done

MEM_B="$("$CTL" --socket "$SOCK_B" memstat)"
echo "  Suite B memstat: $MEM_B"
if [[ "$MEM_B" != *"totalSlabs=128 free=128 private=0 frozen=0 inTransit=0 arenas=0"* || \
      "$MEM_B" != *"netDma=0"* ]]; then
    echo "FAIL: Suite B slab leak detected: $MEM_B" >&2
    exit 1
fi

"$CTL" --socket "$SOCK_B" shutdown >/dev/null
wait "$DAEMON_PID"
DAEMON_PID=""

[[ ! -e "$MNT_B/pwn.txt" ]] || { echo "FAIL: pwn.txt created under --mount-ro!" >&2; exit 1; }
[[ "$(cat "$MNT_B/readonly.txt")" == "immutable content" ]] || {
    echo "FAIL: readonly.txt mutated under --mount-ro!" >&2; exit 1
}

for expected in \
    "[tool] read_file -> immutable content" \
    "[tool] write_file -> fs error: EROFS (30)" \
    "[tool] edit_file -> fs error: EROFS (30)" \
    "[assistant] Read-only confinement verified."; do
    if ! grep -Fq "$expected" "$LOG_B"; then
        echo "FAIL: missing expected Suite B output: $expected" >&2
        exit 1
    fi
done

# Verify HTTP audit trail (Bearer auth, 7 tool schemas, exact tool results echoed back!)
python3 - "$TMP/audit.json" <<'PY'
import json, sys
recs = json.load(open(sys.argv[1]))
rw = [r for r in recs if r["suite"] == "rw"]
ro = [r for r in recs if r["suite"] == "ro"]
assert len(rw) == 4, f"expected 4 RW turns, got {len(rw)}"
assert all(r["auth"] == "Bearer test-token-123" for r in rw), "missing Bearer auth header"
assert all(r["model"] == "ix-coder-v1" for r in rw), "wrong model field"
assert all(r["tool_count"] == 7 for r in rw), "expected 7 tool schemas"
final_tools = rw[-1]["tool_results"]
assert any("rejected unsafe path '../../etc/passwd'" in t for t in final_tools), final_tools
assert any("ambiguous (found 2 occurrences" in t for t in final_tools), final_tools
assert any("3: -- BUG: return x - 1" in t for t in final_tools), final_tools
assert any("- -- BUG: return x - 1" in t and "+ -- FIXED: return x + 1" in t for t in final_tools), final_tools
assert len(ro) == 2, f"expected 2 RO turns, got {len(ro)}"
assert any("EROFS (30)" in t for t in ro[-1]["tool_results"]), ro[-1]["tool_results"]
print("  HTTP/OpenAI audit assertions PASSED (4 RW turns + 2 RO turns, Bearer auth, chunked + Content-Length)")
PY

echo ""
echo "=== PHASE 1 IXAGENT PURE-IX AI CODING AGENT E2E DEMO PASSED ==="
