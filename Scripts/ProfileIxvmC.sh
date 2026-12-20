#!/usr/bin/env bash
# Compute execution counts on a separate training package. Review the
# resulting JSON before using it for a release compilation.
set -euo pipefail

if [[ $# != 2 ]]; then
  echo "usage: bash Scripts/ProfileIxvmC.sh TRAINING.ixa WORKDIR" >&2
  exit 2
fi
package=$(realpath "$1")
mkdir -p "$2"
work=$(realpath "$2")
cd "$(dirname "$0")/.."
ix=.lake/build/bin/ix
blake=.lake/packages/Blake3/.lake/build/lib
"$ix" compile --local --anon --no-build --no-equations \
  -o "$work/base.ixe" Scripts/IxCCAiur/ProfileSample.lean
lake env lean --load-dynlib="$blake/libBlake3_Blake3.so" \
  --load-dynlib="$blake/libBlake3_Blake3Rust.so" -DwarningAsError=true \
  --run Scripts/IxCCAiur/ProfileImage.lean "$work/base.ixe" "$work/training.ixe"
.lake/build/bin/ixck check --anon "$work/training.ixe"
IX_SHARD_ORDER=bisection "$ix" shard split --shards 31 --backend ixvm-c \
  -o "$work/training.ixes" "$work/training.ixe"
target/release/ix-prover profile-compiled "$package" "$work/training.ixe" \
  "$work/training.ixes" "$work/profile.json"
