#!/usr/bin/env bash
# Rebuild both EP1 closures, compile the grounded stdin ELF of a key-pinning EP1 verifier, keep it,
# and apply the pinned theorem to it with the Route D checker (IxCC/tools/VerifyRouteD.lean).
# Prerequisites at the repository root: lake build ix Ix.Cert.MultiStark.OuterCompiledPinnedSound
#
# Usage:
#   Scripts/VerifyEp1Elf.sh [--profile compact|balanced] [--out ELF] [--check-digest] [existing-ELF]
#   Scripts/VerifyEp1Elf.sh [--profile compact|balanced] --closures-only
#   Scripts/VerifyEp1Elf.sh [--profile compact|balanced] --derive-pins
#
# Without an ELF argument the script compiles the ELF to --out (default
# .lake/ep1/ep1-<profile>.elf) and keeps it; with one it checks that file. A successful check
# prints the ELF's BLAKE3 digest. --check-digest also requires that digest to equal the profile's
# line in Scripts/Ep1/elf-digests.txt. --closures-only checks the two closures against the pins
# without an executable. --derive-pins prints the four Route D pins of the current sources (needed
# after a key rotation; see `lake exe ep1-pinned-keys`) and checks nothing.
# The ELF accepts a frame by exiting 0 and printing `#1`: run it through Scripts/Ep1/accept.sh.
# Exit status: 0 on success, 2 on a usage error, 3 when Route D rejects, 4 when --check-digest fails.
set -euo pipefail

usage="usage: $0 [--profile compact|balanced] [--out ELF] [--check-digest] [existing-ELF|--closures-only|--derive-pins]"
profile=compact
out=
check_digest=0
while (( $# > 0 )); do
  case "$1" in
    --profile)
      if (( $# < 2 )); then echo "$usage" >&2; exit 2; fi
      profile=$2
      shift 2
      ;;
    --profile=*)
      profile=${1#--profile=}
      shift
      ;;
    --out)
      if (( $# < 2 )); then echo "$usage" >&2; exit 2; fi
      out=$2
      shift 2
      ;;
    --out=*)
      out=${1#--out=}
      shift
      ;;
    --check-digest)
      check_digest=1
      shift
      ;;
    -h|--help)
      echo "$usage" >&2
      exit 0
      ;;
    *)
      break
      ;;
  esac
done

if (( $# > 1 )); then
  echo "$usage" >&2
  exit 2
fi

root=$(cd "$(dirname "$0")/.." && pwd)
mode=build
case "${1:-}" in
  --closures-only) mode=closures ;;
  --derive-pins) mode=derive ;;
  "") ;;
  *) mode=check ;;
esac
if [[ $mode != build && -n $out ]]; then
  echo "--out applies only when the script compiles the ELF" >&2
  exit 2
fi
if [[ $mode != build && $mode != check ]] && (( check_digest )); then
  echo "--check-digest needs an ELF" >&2
  exit 2
fi

# Consumer pins for the strict key-pinning EP1 verifier theorem (`OuterCompiledPinnedSound`).
# Both profiles pin, inside the compiled binary, BLAKE3 of the 1-hop `compiled-trace-v1` outer
# key bytes whose `shrinker_vk_digest` `tools/formal-aiur.keys` pins (`OuterCompiledPinned`);
# `lake exe ep1-pinned-keys` ties the two and evaluates the theorem's `outerKeyCheck` hypothesis
# on those keys. Only the public claim commitment requires independent validation.
# NOT YET RE-DERIVED: the four Route D pins of each profile below name the closures built before
# the Lean pins moved to the digests in these comments, so Route D rejects them (exit 3) until
# they are replaced by the output of --derive-pins on a build of this tree.
case "$profile" in
  compact)
    # CLI default: `stark compact 1 compiled-trace-v1` (`ULTRA_COMPACT_400KB_ZK`)
    # Pinned `blake3(vkBytes)` = e7b0eade7a4b8936deab09c7a237fc719e4973c5c0704553b525e370af3b8484
    target=b5544ba5348597de8269bdab04be9de32c57e0c4fb673f8f1993ee5174de572f
    env_root=984265ad1d906b9edfd79a7b6ea5388208f4baf3078962d76493404ae4964463
    thm_digest=07388eee449c1ef3ff4ba8fed7bcecfb195e04fd429a3669df3ba91e42e73b57
    spec=a2de8fc55d3e502564c9d0c0c51e01544c487a800140ff9e476074dffb683eaf
    verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned
    ;;
  balanced)
    # `stark balanced 1 compiled-trace-v1` (`COMPACT_400KB_BALANCED`)
    # Pinned `blake3(vkBytes)` = 9f47247711ece9747328628b018be0e54725fd0ce7aa5b4e9e8e6dfe6e588e2a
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
theorem=${verifier}_sound_bits_124_ep1

case $mode in
  build)
    elf=${out:-"$root/.lake/ep1/ep1-$profile.elf"}
    mkdir -p "$(dirname "$elf")"
    elf=$(realpath -m "$elf")
    ;;
  check) elf=$(realpath -e "$1") ;;
  closures) elf=--closures-only ;;
  derive) elf= ;;
esac

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$root"

lake env lean -R Scripts/Ep1 -o "$work/Ep1Helpers.olean" Scripts/Ep1/Ep1Helpers.lean
# Preserve the name table so IxCC can resolve the Array equation proposals.
# Automatic ingress infers word and definition equations only.
lake env .lake/build/bin/ix compile --no-build --consts "$verifier" --equations \
  --report "$work/bin.report.json" --out "$work/bin.ixe" Scripts/Ep1/Ep1Helpers.lean
thm_consts="$verifier,$theorem,ep1GetDNil,ep1GetDZero"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"' _ "$work" \
  .lake/build/bin/ix compile --no-build --consts "$thm_consts" \
  --equations --anon --out "$work/thm.ixe" Scripts/Ep1/Ep1Theorem.lean
if [[ $mode == derive ]]; then
  # The theorem's address is that of its anonymous content; read it from a named copy.
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"' _ "$work" \
    .lake/build/bin/ix compile --no-build --consts "$thm_consts" \
    --equations --out "$work/thm-named.ixe" Scripts/Ep1/Ep1Theorem.lean
fi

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

if [[ $mode == derive ]]; then
  lake env lean -c "$work/pins.c" ../Scripts/Ep1/Ep1Pins.lean
  lake env leanc -O2 -o "$work/pins" "$work/pins.c" "@$work/objects.rsp"
  cd "$root"
  echo "Route D pins of the current sources ($profile):"
  echo "    target=$(lake env .lake/build/bin/ix addr-of "$verifier" --ixe "$work/bin.ixe" 2>/dev/null)"
  "$work/pins" "$work/bin.ixe" "$work/thm.ixe"
  echo "    spec=$(lake env .lake/build/bin/ix addr-of "$theorem" --ixe "$work/thm-named.ixe" 2>/dev/null)"
  echo "Review the theorem at spec, then commit these four values above and re-run without --derive-pins."
  exit 0
fi

lake env lean -c "$work/route.c" tools/VerifyRouteD.lean
lake env leanc -O2 -o "$work/route" "$work/route.c" "@$work/objects.rsp"

ulimit -s 262144
if [[ $mode == build ]]; then
  .lake/build/bin/ixcc compile "$work/bin.ixe" --equations "$work/bin.ixe.equations.json" \
    --root "$verifier" -o "$work/ep1.o" \
    --exe "$elf" --stdin --rc on --opt --embed-cert
fi
set +e
"$work/route" "$elf" "$work/bin.ixe" "$work/thm.ixe" "$target" "$env_root" "$thm_digest" "$spec" \
  | tee "$work/route.out"
rc=${PIPESTATUS[0]}
set -e
if (( rc != 0 )); then exit 3; fi
if [[ $elf == --closures-only ]]; then exit 0; fi

digest=$(sed -n 's/^ELF BLAKE3 \([0-9a-f]\{64\}\)$/\1/p' "$work/route.out")
echo "ELF $elf: $(stat -c %s "$elf") bytes, BLAKE3 $digest"
echo "Applied ${theorem} to the stdin bytes in every model of the pinned theorem environment."
echo "A modeled exit 0 printing #1 implies strict ${profile} acceptance under the pinned outer key."
echo "The 124-bit ROM conclusion also needs outerKeyCheck of that key, which lake exe ep1-pinned-keys evaluates."
echo "Bind the intended public claims independently."
if (( check_digest )); then
  want=$(awk -v p="$profile" '$1 == p { print $2 }' "$root/Scripts/Ep1/elf-digests.txt")
  if [[ -z $digest || $digest != "$want" ]]; then
    echo "ELF BLAKE3 ${digest:-(none)} differs from Scripts/Ep1/elf-digests.txt ($profile: ${want:-no line})" >&2
    exit 4
  fi
  echo "ELF BLAKE3 matches Scripts/Ep1/elf-digests.txt."
fi
