#!/usr/bin/env bash
# Rebuild both EP1 closures and apply the pinned key-pinning theorem to a grounded stdin ELF.
# Prerequisites at the repository root: lake build ix Ix.Cert.MultiStark.OuterCompiledPinnedSound
# Usage: Scripts/VerifyEp1Elf.sh [--profile compact|balanced] [existing-ELF|--closures-only]
set -euo pipefail

profile=compact
while (( $# > 0 )); do
  case "$1" in
    --profile)
      if (( $# < 2 )); then
        echo "usage: $0 [--profile compact|balanced] [existing-ELF|--closures-only]" >&2
        exit 2
      fi
      profile=$2
      shift 2
      ;;
    --profile=*)
      profile=${1#--profile=}
      shift
      ;;
    -h|--help)
      echo "usage: $0 [--profile compact|balanced] [existing-ELF|--closures-only]" >&2
      exit 0
      ;;
    *)
      break
      ;;
  esac
done

if (( $# > 1 )); then
  echo "usage: $0 [--profile compact|balanced] [existing-ELF|--closures-only]" >&2
  exit 2
fi

root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
elf=${1:-"$work/ep1"}
if (( $# == 1 )) && [[ "$elf" != --closures-only ]]; then elf=$(realpath -e "$elf"); fi
cd "$root"

# Consumer pins for the strict key-pinning EP1 verifier theorem (`OuterCompiledPinnedSound`).
# Both profiles pin the exact 1-hop `compiled-trace-v1` outer verifying-key BLAKE3 digest
# derived from `tools/formal-aiur.keys` inside the compiled binary (`OuterCompiledPinned`).
# Only the public claim commitment requires independent validation by the relying party.
case "$profile" in
  compact)
    # CLI default: `stark compact 1 compiled-trace-v1` (`ULTRA_COMPACT_400KB_ZK`)
    # Pinned `blake3(vkBytes)` = f04d5de183bf034531db8f81e12c899ded09c7889889f19d5597d6b08a003e5a
    target=b5544ba5348597de8269bdab04be9de32c57e0c4fb673f8f1993ee5174de572f
    env_root=984265ad1d906b9edfd79a7b6ea5388208f4baf3078962d76493404ae4964463
    thm_digest=07388eee449c1ef3ff4ba8fed7bcecfb195e04fd429a3669df3ba91e42e73b57
    spec=a2de8fc55d3e502564c9d0c0c51e01544c487a800140ff9e476074dffb683eaf
    verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned
    ;;
  balanced)
    # `stark balanced 1 compiled-trace-v1` (`COMPACT_400KB_BALANCED`)
    # Pinned `blake3(vkBytes)` = c033feca35ce357c5bddd8e30e2c7ee604664b46e178d93c489cb2984beae071
    target=311fbf60251e7cd58ba45cf79851d36d320262dbc7cfec6d18ed670f731167ca
    env_root=cf2da2db17c086c0e4dd30036b4cbc18ff4229f3869be9cfe5c8b2af480ba4b2
    thm_digest=fcf6a1c3c864d8db4d395248c050f714865826c27379701a4cd5d18abf3d7f0d
    spec=67e0c269e29f6147538e82d09e653d7c554bf2c493e3b9f9e7f75264df425f8b
    verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned
    ;;
  *)
    echo "unknown profile '$profile' (expected compact or balanced)" >&2
    exit 2
    ;;
esac

lake env lean -R Scripts/Ep1 -o "$work/Ep1Helpers.olean" Scripts/Ep1/Ep1Helpers.lean
# Preserve the name table so IxCC can resolve the Array equation proposals.
# Automatic ingress infers word and definition equations only.
lake env .lake/build/bin/ix compile --no-build --consts "$verifier" --equations \
  --out "$work/bin.ixe" Scripts/Ep1/Ep1Helpers.lean
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"' _ "$work" \
  .lake/build/bin/ix compile --no-build \
  --consts "$verifier,${verifier}_sound_bits_124_ep1,ep1GetDNil,ep1GetDZero" \
  --equations --anon --out "$work/thm.ixe" Scripts/Ep1/Ep1Theorem.lean

cd IxCC
# Link the proof-side consumer natively, using exactly the import closure
# in Lake's setup file. Keep the compiler's production import graph separate.
module=IxCCCorrect.Ep1Bridge.Shipped
base=.lake/build/ir/${module//.//}
lake build ixcc IxCCCorrect
jq -r '.importArts | keys[] | "+" + . + ":o.export"' "$base.setup.json" >"$work/modules"
mapfile -t mods <"$work/modules"
lake build "+$module:o.export" "${mods[@]}"
jq -r '.importArts[][0][0] | sub("/lib/lean/";"/ir/") | sub("\\.olean$";".c.o.export") | @json' \
  "$base.setup.json" >"$work/objects.rsp"
printf '"%s.c.o.export"\n' "$base" >>"$work/objects.rsp"
lake env lean -c "$work/route.c" tools/VerifyRouteD.lean
lake env leanc -O2 -o "$work/route" "$work/route.c" "@$work/objects.rsp"

ulimit -s 262144
if (( $# == 0 )); then
  .lake/build/bin/ixcc compile "$work/bin.ixe" --equations "$work/bin.ixe.equations.json" \
    --root "$verifier" -o "$work/ep1.o" \
    --exe "$elf" --stdin --rc on --opt --embed-cert
fi
"$work/route" "$elf" "$work/bin.ixe" "$work/thm.ixe" "$target" "$env_root" "$thm_digest" "$spec"
if [[ "$elf" != --closures-only ]]; then
  echo "Applied ${verifier}_sound_bits_124_ep1 to the stdin bytes in every model of the pinned theorem environment."
  echo "A modeled exit 0 printing #1 implies strict ${profile} acceptance with pinned tools/formal-aiur.keys VK digest."
  echo "The 124-bit ROM conclusion requires outerKeyCheck; bind the intended public claims independently."
fi
