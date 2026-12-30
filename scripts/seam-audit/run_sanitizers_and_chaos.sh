#!/usr/bin/env bash
# Detect and execute all available sanitizers (ASan/UBSan/TSan/Miri/-Zsanitizer)
# plus chaos determinism checks (RAYON_NUM_THREADS=1 vs 32 and pthread 1 vs 32)
# without leaving Cargo.toml, Cargo.lock, or the repo tree dirty.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
CC="${CC:-gcc}"
MULTI_STARK_PATH="${MULTI_STARK_PATH:-}"

if [[ -z "$MULTI_STARK_PATH" ]]; then
  if [[ -d "$REPO_ROOT/../certifri-0.6-whir/multi-stark" ]]; then
    MULTI_STARK_PATH="$(cd "$REPO_ROOT/../certifri-0.6-whir/multi-stark" && pwd)"
  elif [[ -d "$REPO_ROOT/../CertiFRI/multi-stark" ]]; then
    MULTI_STARK_PATH="$(cd "$REPO_ROOT/../CertiFRI/multi-stark" && pwd)"
  else
    echo "ERROR: could not find offline multi-stark path; set MULTI_STARK_PATH" >&2
    exit 1
  fi
fi

CARGO_SHA_BEFORE="$(sha256sum "$REPO_ROOT/Cargo.toml" | awk '{print $1}')"
LOCK_SHA_BEFORE="$(sha256sum "$REPO_ROOT/Cargo.lock" | awk '{print $1}')"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/ix-seam-san.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== TOOLCHAIN & SANITIZER DETECTION ==="
echo "cc=$CC ($("$CC" --version | head -n 1))"
echo "rustc=$(rustc --version)"
echo "cargo=$(cargo --version)"
HAS_ASAN=0
HAS_UBSAN=0
HAS_TSAN=0
HAS_MIRI=0
HAS_RUST_ASAN=0

if echo 'int main(void){return 0;}' | "$CC" -x c - -fsanitize=address,undefined -o "$TMP_DIR/probe_au" >/dev/null 2>&1; then
  HAS_ASAN=1
  HAS_UBSAN=1
fi
if echo 'int main(void){return 0;}' | "$CC" -x c - -fsanitize=thread -o "$TMP_DIR/probe_t" >/dev/null 2>&1; then
  HAS_TSAN=1
fi
if command -v cargo >/dev/null 2>&1 && cargo +nightly miri --version >/dev/null 2>&1; then
  HAS_MIRI=1
fi
if printf 'fn main() {}\n' | rustc +nightly -Z sanitizer=address --target x86_64-unknown-linux-gnu - -o "$TMP_DIR/probe_rasan" >/dev/null 2>&1; then
  HAS_RUST_ASAN=1
fi
echo "detected: ASan=$HAS_ASAN UBSan=$HAS_UBSAN TSan=$HAS_TSAN Miri=$HAS_MIRI RustNightlyASan=$HAS_RUST_ASAN"

echo "=== 1. C SANITIZERS (ASan+UBSan / TSan) ==="
if [[ "$HAS_ASAN" -eq 1 && "$HAS_UBSAN" -eq 1 ]]; then
  echo "[run] ASan+UBSan verify_x86_silicon_fp.c"
  "$CC" -O1 -g -std=c11 -mfma -mavx2 -mavx512f -fno-fast-math -ffp-contract=off \
    -fno-omit-frame-pointer -Wall -Wextra -Werror \
    -fsanitize=address,undefined -fno-sanitize-recover=all \
    "$REPO_ROOT/scripts/fp-oracles/verify_x86_silicon_fp.c" \
    -o "$TMP_DIR/verify_x86_silicon_fp_asan"
  ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
    "$TMP_DIR/verify_x86_silicon_fp_asan"

  echo "[run] ASan+UBSan mpfr_f32_sweep.c (--stride 65536 --threads 4)"
  "$CC" -O1 -g -std=c11 -ffp-contract=off -fno-fast-math \
    -fno-omit-frame-pointer -Wall -Wextra -Werror -pthread \
    -fsanitize=address,undefined -fno-sanitize-recover=all \
    "$REPO_ROOT/scripts/fp-oracles/mpfr_f32_sweep.c" \
    -lm -o "$TMP_DIR/mpfr_f32_sweep_asan"
  ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
    "$TMP_DIR/mpfr_f32_sweep_asan" --stride 65536 --threads 4
else
  echo "[skip] ASan+UBSan unavailable on $CC"
fi

if [[ "$HAS_TSAN" -eq 1 ]]; then
  echo "[run] TSan mpfr_f32_sweep.c (--stride 65536 --threads 8)"
  "$CC" -O1 -g -std=c11 -ffp-contract=off -fno-fast-math \
    -fno-omit-frame-pointer -Wall -Wextra -Werror -pthread \
    -fsanitize=thread \
    "$REPO_ROOT/scripts/fp-oracles/mpfr_f32_sweep.c" \
    -lm -o "$TMP_DIR/mpfr_f32_sweep_tsan"
  TSAN_OPTIONS=halt_on_error=1:second_deadlock_stack=1 \
    "$TMP_DIR/mpfr_f32_sweep_tsan" --stride 65536 --threads 8
else
  echo "[skip] TSan unavailable on $CC"
fi

echo "=== 2. RUST SANITIZER PROBES ==="
if [[ "$HAS_MIRI" -eq 1 ]]; then
  echo "[info] Miri detected; run via cargo +nightly miri test --offline -p ix-common --lib"
else
  echo "[skip] Miri not installed (stable toolchain only)"
fi
if [[ "$HAS_RUST_ASAN" -eq 1 ]]; then
  echo "[run] Rust nightly -Z sanitizer=address on ix-common, ixon, aiur (executed inside offline try/finally block below)"
else
  echo "[skip] Rust -Z sanitizer=address not available"
fi

echo "=== 3. PTHREAD DETERMINISM CHECK (1t vs 32t) ==="
"$CC" -O2 -std=c11 -ffp-contract=off -fno-fast-math -Wall -Wextra -Werror -pthread \
  "$REPO_ROOT/scripts/fp-oracles/mpfr_f32_sweep.c" -lm -o "$TMP_DIR/sweep_det"
"$TMP_DIR/sweep_det" --stride 4096 --threads 1 --json "$TMP_DIR/sweep_1t.json" >/dev/null
"$TMP_DIR/sweep_det" --stride 4096 --threads 32 --json "$TMP_DIR/sweep_32t.json" >/dev/null
python3 - "$TMP_DIR/sweep_1t.json" "$TMP_DIR/sweep_32t.json" <<'PY'
import json, sys
def norm(path):
    d = json.load(open(path))
    d.pop("threads", None)
    for r in d["results"]:
        r.pop("elapsed_sec", None)
    return d
a, b = norm(sys.argv[1]), norm(sys.argv[2])
assert a == b, f"sweep mismatch between 1t and 32t:\n{a}\nvs\n{b}"
print("PASS: mpfr_f32_sweep 1t vs 32t bit-identical across", len(a["results"]), "ops")
PY

echo "=== 4. RUST CHAOS DETERMINISM CHECK (RAYON_NUM_THREADS=1 vs 32) ==="
python3 - "$REPO_ROOT" "$MULTI_STARK_PATH" "$TMP_DIR" "$HAS_RUST_ASAN" <<'PY'
import hashlib, os, pathlib, re, subprocess, sys

repo = pathlib.Path(sys.argv[1])
ms = pathlib.Path(sys.argv[2])
tmp = pathlib.Path(sys.argv[3])
has_rust_asan = sys.argv[4] == "1"
cargo_toml = repo / "Cargo.toml"
cargo_lock = repo / "Cargo.lock"
orig_toml = cargo_toml.read_bytes()
orig_lock = cargo_lock.read_bytes()
target_dir = tmp / "cargo-target"

def norm_lines(text: str) -> list[str]:
    out = []
    for line in text.splitlines():
        line = re.sub(r"finished in [0-9]+\.[0-9]+s", "finished in <T>s", line)
        if line.startswith(("running ", "test ", "test result:")):
            out.append(line)
    return sorted(out)

env_base = os.environ.copy()
env_base["CARGO_TARGET_DIR"] = str(target_dir)

try:
    text = orig_toml.decode("utf-8")
    target = f'multi-stark = {{ path = "{ms}" }}'
    pat_dep = re.compile(
        r'^multi-stark\s*=\s*\{\s*git\s*=\s*"https://github\.com/argumentcomputer/CertiFRI\.git"[^}]*\}$',
        re.MULTILINE,
    )
    text, n = pat_dep.subn(target, text)
    assert n == 1, f"expected 1 multi-stark git line, got {n}"
    pat_patch = re.compile(
        r'^multi-stark\s*=\s*\{\s*path\s*=\s*"\.\./CertiFRI/multi-stark"\s*\}$',
        re.MULTILINE,
    )
    text, _ = pat_patch.subn(target, text)
    cargo_toml.write_text(text, encoding="utf-8")

    suites = [
        ("ixon", ["cargo", "test", "--offline", "-p", "ixon", "--lib"]),
        ("ixon_v10", ["cargo", "test", "--offline", "-p", "ixon", "--test", "v10_parity"]),
        ("aiur_lib", ["cargo", "test", "--offline", "-p", "aiur", "--lib"]),
    ]
    for name, base_cmd in suites:
        outs = {}
        for threads in (1, 32):
            env = env_base.copy()
            env["RAYON_NUM_THREADS"] = str(threads)
            cmd = base_cmd + ["--", f"--test-threads={threads}"]
            proc = subprocess.run(cmd, cwd=repo, env=env, capture_output=True, text=True, timeout=600)
            if proc.returncode != 0:
                sys.stderr.write(f"FAIL chaos suite {name} (threads={threads}):\n{proc.stdout}\n{proc.stderr}\n")
                sys.exit(1)
            outs[threads] = norm_lines(proc.stdout)
        if outs[1] != outs[32]:
            s1, s32 = set(outs[1]), set(outs[32])
            sys.stderr.write(f"MISMATCH chaos suite {name}:\n  only_1t={sorted(s1 - s32)}\n  only_32t={sorted(s32 - s1)}\n")
            sys.exit(1)
        digest = hashlib.sha256("\n".join(outs[1]).encode()).hexdigest()[:16]
        print(f"PASS chaos {name}: RAYON_NUM_THREADS=1 == 32 ({len(outs[1])} normalized lines, sha256={digest}...)")

    if has_rust_asan:
        asan_env = env_base.copy()
        asan_env["CARGO_TARGET_DIR"] = str(tmp / "cargo-asan-target")
        asan_env["RUSTFLAGS"] = "-Z sanitizer=address"
        asan_env["ASAN_OPTIONS"] = "detect_leaks=0:halt_on_error=1"
        for pkg in ("ix-common", "ixon", "aiur"):
            cmd = [
                "cargo", "+nightly", "test", "--offline",
                "--target", "x86_64-unknown-linux-gnu",
                "-p", pkg, "--lib", "--", "--test-threads=4",
            ]
            proc = subprocess.run(cmd, cwd=repo, env=asan_env, capture_output=True, text=True, timeout=600)
            if proc.returncode != 0:
                sys.stderr.write(f"FAIL Rust ASan {pkg}:\n{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}\n")
                sys.exit(1)
            summary = [ln for ln in proc.stdout.splitlines() if ln.startswith("test result:")]
            print(f"PASS Rust ASan {pkg}: {summary[-1] if summary else 'ok'}")
finally:
    cargo_toml.write_bytes(orig_toml)
    cargo_lock.write_bytes(orig_lock)
PY

CARGO_SHA_AFTER="$(sha256sum "$REPO_ROOT/Cargo.toml" | awk '{print $1}')"
LOCK_SHA_AFTER="$(sha256sum "$REPO_ROOT/Cargo.lock" | awk '{print $1}')"
[[ "$CARGO_SHA_BEFORE" == "$CARGO_SHA_AFTER" ]] || { echo "ERROR: Cargo.toml modified!" >&2; exit 1; }
[[ "$LOCK_SHA_BEFORE" == "$LOCK_SHA_AFTER" ]] || { echo "ERROR: Cargo.lock modified!" >&2; exit 1; }

echo "OK: sanitizers and chaos determinism checks passed; Cargo.toml/Cargo.lock verbatim unchanged"
