#!/usr/bin/env bash
# Use committed inputs only, including this script and its calling action.
set -euo pipefail
inputs=(
  lean-toolchain lake-manifest.json lakefile.lean
  Ix IxCK IxCC/IxCC IxCC/IxMP IxCC/lakefile.lean IxCC/lake-manifest.json
  IxCCAiur Aiur
  crates/ixon crates/ffi crates/common crates/aiur crates/ix-prover
  Cargo.toml Cargo.lock .cargo rust-toolchain.toml
  .github/actions/ensure-ixvm-c
  tools/formal-aiur.keys tools/ixvm-c.pin.json tools/ixvm-c.certified-bindings.json
)
if git cat-file -e HEAD:tools/ixvm-c-pgo.json 2>/dev/null; then
  inputs+=(tools/ixvm-c-pgo.json)
fi
git rev-parse "${inputs[@]/#/HEAD:}" | sha256sum | cut -d' ' -f1
