#!/usr/bin/env bash
# Run a Route D-checked EP1 verifier ELF (Scripts/VerifyEp1Elf.sh) on one frame and turn its
# verdict into an exit status: 0 when it accepts, 1 when it rejects, 2 on a usage error.
#
# The ELF itself exits 0 and prints `#0` when it rejects a frame. The theorem Route D applies,
# `IxCC.Correct.Ep1Bridge.verify_sound` with `verifyEp1*Pinned_sound_bits_124_ep1`, concerns the
# runs that exit 0 with standard output exactly `#1` and a newline, and nothing else; this wrapper
# accepts exactly those runs. It passes no arguments to the ELF, as the theorem requires.
#
# Usage: Scripts/Ep1/accept.sh ELF FRAME
# FRAME is `[u32 LE len][vk][u32 LE len][claims][u32 LE len][compact]`
# (`Ix.Cert.MultiStark.OuterCompiled.encodeEp1Frame`; Scripts/Ep1/MakeEp1Frame.lean writes one).
set -uo pipefail

if (( $# != 2 )); then
  echo "usage: $0 ELF FRAME" >&2
  exit 2
fi
elf=$1
frame=$2
if [[ ! -x $elf || ! -r $frame ]]; then
  echo "$0: need an executable ELF and a readable frame" >&2
  exit 2
fi

stdout=$(mktemp)
trap 'rm -f "$stdout"' EXIT
"$elf" <"$frame" >"$stdout"
status=$?
if (( status == 0 )) && [[ $(od -An -tx1 "$stdout" | tr -d ' \n') == 23310a ]]; then
  echo "accepted: $elf exited 0 and printed #1"
  exit 0
fi
echo "rejected: $elf exited $status and printed $(head -c 64 "$stdout" | od -An -c | tr -s ' ')" >&2
exit 1
