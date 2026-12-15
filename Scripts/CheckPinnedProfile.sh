#!/usr/bin/env bash
# Reproduce the IX-20 key diagnostics from the two pinned compiled programs.
# Prerequisites: lake build formal-keys and the corresponding .ixa files; the
# script builds its own executable (check-pinned-profile).
# Pass both paths explicitly to use a cache outside .lake/aiur.
set -euo pipefail
if (( $# != 0 && $# != 2 )); then
  echo "usage: $0 [IXVM.ixa AGGREGATION.ixa]" >&2
  exit 2
fi
if (( $# == 2 )); then
  vm=$(realpath -e "$1")
  aggr=$(realpath -e "$2")
fi
cd "$(dirname "$0")/.."
if (( $# == 0 )); then
  vm=".lake/aiur/ixvm-c-$(awk '$1=="ixvm-c" {print $2}' tools/formal-aiur.keys).ixa"
  aggr=".lake/aiur/stark-export-fixed-ixvm-$(awk '$1=="aggregation-c" {print $2}' tools/formal-aiur.keys).ixa"
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# The diagnostics are their own executable: ix's link closure does not contain
# Ix.Cert.MultiStark.BatchLogDeg23, and the shipped verifier gets no diagnostic
# dependency.
lake build check-pinned-profile
check=.lake/build/bin/check-pinned-profile
lake env .lake/build/bin/formal-keys --export "$work" --ixvm-c "$vm" --aggr-c "$aggr"
x=$work/ixvm-c.rust.key.bin
y=$work/aggregation-c.rust.key.bin
"$check" "$vm" "$x" "$aggr" "$y"

# Use the other valid input in exactly one slot. A decode or file error must
# not count as a successful test of a digest check.
reject_swapped() {
  local expected=$1
  shift
  if "$check" "$@" >"$work/rejection.log" 2>&1; then
    echo "accepted a substitution, expected $expected" >&2
    exit 1
  fi
  if ! grep -Fq "$expected digest mismatch:" "$work/rejection.log"; then
    cat "$work/rejection.log" >&2
    exit 1
  fi
}
reject_swapped "ixvm-c package" "$aggr" "$x" "$aggr" "$y"
reject_swapped "ixvm-c key" "$vm" "$y" "$aggr" "$y"
reject_swapped "aggregation-c package" "$vm" "$x" "$vm" "$y"
reject_swapped "aggregation-c key" "$vm" "$x" "$aggr" "$x"
echo "All four package and key substitutions rejected."
