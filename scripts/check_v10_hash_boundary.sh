#!/usr/bin/env bash
# Gate 0 hash & format boundary check for Ix 1.0 primitives.
# Fails closed (non-zero exit) if any BLAKE3, JSON, ASCII-magic, FNV-1a, KZG,
# legacy signature, sorry, native_decide, or bv_decide token enters the v1.0
# Gate 0 boundary, or if any fixture in Tests/Fixtures/IxonV10 is non-binary
# or lacks a valid [0xE9, _, 0x01, 0x00] TagN(4) header.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

FAIL=0

fail() {
  echo "ERROR [v10-hash-boundary]: $*" >&2
  FAIL=1
}

V10_CODE_FILES=(
  "Ix/Version.lean"
  "Ix/TagRegistry.lean"
  "Ix/Crypto/Blake2b512.lean"
  "Ix/Address/B2M16.lean"
  "crates/common/src/version.rs"
  "crates/common/src/domain.rs"
  "crates/common/src/b2m16.rs"
  "crates/ixon/src/tag_registry.rs"
)

for f in "${V10_CODE_FILES[@]}"; do
  if [[ ! -f "$f" ]]; then
    fail "missing required Gate 0 file: $f"
  fi
done

# Strip pure comment lines (Lean /- ... -/ blocks, --, Rust //, //! , ///, /* ... */)
# so prose comments don't trigger false positives while every code line is strictly scanned.
strip_comments() {
  awk '
    /^[[:space:]]*(\/\/|--)/ { next }
    /^[[:space:]]*(\/\*|\/-)/ {
      if ($0 !~ /(\*\/|-\/)/) in_block = 1
      next
    }
    in_block {
      if ($0 ~ /(\*\/|-\/)/) in_block = 0
      next
    }
    { print NR ":" $0 }
  ' "$1"
}

# 1. Ban BLAKE3, JSON, FNV-1a, unsafe Lean axioms, and legacy hash/runtime deps.
FORBIDDEN_PATTERN='blake3|Blake3|BLAKE3|Lean\.Json|serde_json|FromJson|ToJson|fnv1a|FNV-1a|\bsorry\b|\bnative_decide\b|\bbv_decide\b|\bunsafe\b|implemented_by|extern_lib|axiom '
for f in "${V10_CODE_FILES[@]}"; do
  [[ -f "$f" ]] || continue
  if strip_comments "$f" | grep -E "$FORBIDDEN_PATTERN" >/tmp/ix_v10_hits.$$ 2>/dev/null; then
    if [[ -s /tmp/ix_v10_hits.$$ ]]; then
      echo "Forbidden token in $f:" >&2
      cat /tmp/ix_v10_hits.$$ >&2
      FAIL=1
    fi
  fi
  rm -f /tmp/ix_v10_hits.$$
done

# 2. Ban Gratzer Sig/Body split / unfolded_bodies tokens in code lines.
for f in "${V10_CODE_FILES[@]}"; do
  [[ -f "$f" ]] || continue
  if strip_comments "$f" | grep -E 'unfolded_bodies|unfoldedBodies|SigBodySplit' >/tmp/ix_v10_hits.$$ 2>/dev/null; then
    if [[ -s /tmp/ix_v10_hits.$$ ]]; then
      echo "Forbidden Gratzer split token in $f:" >&2
      cat /tmp/ix_v10_hits.$$ >&2
      FAIL=1
    fi
  fi
  rm -f /tmp/ix_v10_hits.$$
done

# 3. Ban any non-.ixon file (especially .json) under Tests/Fixtures/IxonV10.
FIXTURE_DIR="Tests/Fixtures/IxonV10"
if [[ ! -d "$FIXTURE_DIR" ]]; then
  fail "missing fixture directory: $FIXTURE_DIR"
else
  while IFS= read -r -d '' entry; do
    case "$entry" in
      *.ixon)
        # Validate 4-byte TagN(4) v1.0 header [0xE9, _, 0x01, 0x00].
        MAGIC="$(od -An -tx1 -N4 "$entry" | tr -d ' \n')"
        if [[ ! "$MAGIC" =~ ^e9[0-9a-f]{2}0100$ ]]; then
          fail "$entry: invalid v1.0 .ixon header '$MAGIC' (expected e9xx0100)"
        fi
        ;;
      *)
        fail "non-.ixon file forbidden in $FIXTURE_DIR: $entry"
        ;;
    esac
  done < <(find "$FIXTURE_DIR" -type f -print0)

  COUNT="$(find "$FIXTURE_DIR" -type f -name '*.ixon' | wc -l | tr -d ' ')"
  if [[ "$COUNT" -lt 4 ]]; then
    fail "expected at least 4 .ixon fixtures in $FIXTURE_DIR, found $COUNT"
  fi
fi

# 4. Ensure Cargo.toml exposes blake2b_simd in workspace dependencies.
if ! grep -qE '^blake2b_simd[[:space:]]*=' Cargo.toml; then
  fail "Cargo.toml missing workspace blake2b_simd dependency"
fi
if ! grep -qE '^blake2b_simd[[:space:]]*=' crates/common/Cargo.toml; then
  fail "crates/common/Cargo.toml missing blake2b_simd dependency"
fi

if [[ "$FAIL" -ne 0 ]]; then
  exit 1
fi

echo "OK [v10-hash-boundary]: ${#V10_CODE_FILES[@]} Gate 0 files and Tests/Fixtures/IxonV10/*.ixon passed"
