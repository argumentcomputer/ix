#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

SDM_URL="https://github.com/intel/SDM"
SDM_COMMIT="35eface1b7ee003a1cda95005ec5fd83de658a64"

if [[ -d sdm/.git ]]; then
  if [[ "$(git -C sdm rev-parse HEAD)" == "$SDM_COMMIT" ]]; then
    exit 0
  fi
  echo "tools/ixcc-sdm/tool/sdm is not at the pinned commit $SDM_COMMIT; remove it and retry" >&2
  exit 1
fi
if [[ -e sdm ]]; then
  echo "Cannot create tools/ixcc-sdm/tool/sdm: something else is already there" >&2
  exit 1
fi

SDM_TMP="$(mktemp -d ./sdm-download.XXXXXX)"
trap 'rm -rf -- "$SDM_TMP"' EXIT
git -C "$SDM_TMP" init --quiet
git -C "$SDM_TMP" remote add origin "$SDM_URL"
git -C "$SDM_TMP" sparse-checkout set data
git -C "$SDM_TMP" fetch --quiet --depth 1 origin "$SDM_COMMIT"
git -C "$SDM_TMP" checkout --quiet FETCH_HEAD
mv "$SDM_TMP" sdm
trap - EXIT
