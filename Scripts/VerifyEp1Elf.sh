#!/usr/bin/env bash
# Rebuild both EP1 closures, compile the grounded stdin ELF of a key-pinning EP1 verifier, keep it,
# and apply the pinned theorem to it with the Route D checker (IxCC/tools/VerifyRouteD.lean).
# Prerequisites at the repository root: lake build ix Ix.Cert.MultiStark.OuterCompiledPinnedSound
# (for a tiling2-* profile: Ix.Cert.MultiStark.OuterTiling2CompiledPinnedSound)
#
# Usage:
#   Scripts/VerifyEp1Elf.sh [--profile PROFILE] [--region BYTES|default] [--stack BYTES] [--out ELF]
#                           [--check-digest] [existing-ELF]
#   Scripts/VerifyEp1Elf.sh [--profile PROFILE] --closures-only
#   Scripts/VerifyEp1Elf.sh [--profile PROFILE] --derive-pins
#
# PROFILE is compact or balanced (1-hop compiled-trace-v1 outer keys) or tiling2-compact or
# tiling2-balanced (the terminal outer keys of the 4-hop lean-tiling2-v1 ladder, tools/ep1-tiling2).
#
# --region and --stack set the executable's memory region and stack (`ixcc compile --region`,
# `--stack`). The ELF reads standard input into the last region/32 bytes of the region and refuses
# larger input (exit 76), so the default region of ixcc, 64 MiB, admits frames under 2 MiB. A 1-hop
# frame is about 8 MB (a 559 KB key and a 7.4 MB proof), so the 1-hop profiles default to
# --region 1073741824 (32 MiB of input, 992 MiB of heap); the tiling2 profiles keep ixcc's default.
# --region default selects ixcc's default. The layout changes the ELF's bytes but not the Route D pins.
#
# Without an ELF argument the script compiles the ELF to --out (default
# .lake/ep1/ep1-<profile>.elf) and keeps it; with one it checks that file. A successful check
# prints the ELF's BLAKE3 digest. --check-digest also requires that digest to equal the line
# `<key> <blake3> <bytes>` in Scripts/Ep1/elf-digests.txt, recorded once two builds of the ELF gave
# the same bytes; the key is the profile, followed by `:region=BYTES` and `:stack=BYTES` when
# those are passed to ixcc. --closures-only checks the two closures against the pins
# without an executable. --derive-pins prints the four Route D pins of the current sources (needed
# after a key rotation; see `lake exe ep1-pinned-keys`) and checks nothing; it needs `ix`, `jq` and
# `b3sum` but no IxCC build (about 3 minutes and 12 GB). IX and B3SUM override the `ix` executable
# (default .lake/build/bin/ix) and the BLAKE3 tool.
# The ELF accepts a frame by exiting 0 and printing `#1`: run it through Scripts/Ep1/accept.sh.
# Exit status: 0 on success, 2 on a usage error, 3 when Route D rejects, 4 when --check-digest fails.
set -euo pipefail

usage="usage: $0 [--profile compact|balanced|tiling2-compact|tiling2-balanced] [--region BYTES|default] [--stack BYTES] [--out ELF] [--check-digest] [existing-ELF|--closures-only|--derive-pins]"
profile=compact
out=
check_digest=0
region=
stack=
while (( $# > 0 )); do
  case "$1" in
    --region|--stack)
      if (( $# < 2 )); then echo "$usage" >&2; exit 2; fi
      if [[ $1 == --region ]]; then region=$2; else stack=$2; fi
      shift 2
      ;;
    --region=*)
      region=${1#--region=}
      shift
      ;;
    --stack=*)
      stack=${1#--stack=}
      shift
      ;;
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
# The four Route D pins of each profile are the output of --derive-pins for these Lean pins (the
# same derivation reproduces all eight earlier pins from the earlier Lean pins). Route D accepted
# them against the ELFs whose digests Scripts/Ep1/elf-digests.txt records.
case "$profile" in
  compact)
    # CLI default: `stark compact 1 compiled-trace-v1` (`ULTRA_COMPACT_400KB_ZK`)
    # Pinned `blake3(vkBytes)` = e7b0eade7a4b8936deab09c7a237fc719e4973c5c0704553b525e370af3b8484
    target=bd20333b2f8278e8e5d2ef2c219d53eeb5b84e373213c4294d65602ec1e5a31d
    env_root=5a9bb2256cbb95c8e4a8ee06b6e573161b0322ac94f721f01d34bf5c0533bd11
    thm_digest=af9264882c1a6dd9f9530344f715233390281f31faff6f47545d555948e421d8
    spec=90300ffef0c4f06f4ebf2f6f9b04d56cc401f729622c91039b97b9dffe0aaaaa
    verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned
    ;;
  balanced)
    # `stark balanced 1 compiled-trace-v1` (`COMPACT_400KB_BALANCED`)
    # Pinned `blake3(vkBytes)` = 9f47247711ece9747328628b018be0e54725fd0ce7aa5b4e9e8e6dfe6e588e2a
    target=8cbb2e90073ba305f065c59e94791ff6be36a8c14ce0d65ba63278cf771f84d9
    env_root=8e9d6acc5983a1cb4a94c632c6a072044cf5c4f1d57f1be308db3cf6d561320e
    thm_digest=be2846a675d522fd088b0062c94c2e8354c4c08ad880914b9ac13fa8a70b6545
    spec=25f6c754aa1015fc81410e25903fa41d826aba706e24d8b350a4bd2f1f6ba6a3
    verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned
    ;;
  tiling2-compact)
    # `stark compact 4 lean-tiling2-v1`: tools/ep1-tiling2/outer-stark-compact.vk
    # Pinned `blake3(vkBytes)` = cde5d905d8fb15367368ce831b12b03ef9b4c56205d6ca398afbce42d9352889
    # The four pins are the output of --derive-pins (for a tiling2-* profile, empty until that has
    # been run and reviewed); spec is verifyEp1Tiling2CompactPinned_sound_bits_124_ep1.
    target=97c2d3d2968e89c15fb11f014e402a70b1f3799a72ec73d819ffd6bb16d8e593
    env_root=0cf3b65bef754318d9f1347007168851ea641fbf93a265e5938c6d9a1474540b
    thm_digest=c2c2fa6d6bc697a8399ec37a95f674c7a52e8d9588f73953dc89df823fb834f6
    spec=8612be0e2616c54b6ef4638c3ff59729c9834a256b855d430f8c8989473cbc01
    verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned
    helpers=Scripts/Ep1/Ep1Tiling2Helpers.lean
    theorem_src=Scripts/Ep1/Ep1Tiling2Theorem.lean
    ;;
  tiling2-balanced)
    # `stark balanced 4 lean-tiling2-v1`: tools/ep1-tiling2/outer-stark-balanced.vk
    # Pinned `blake3(vkBytes)` = 5337669562e0111f4e2844461e00de9d265556ad35b2e328a462050d472d2077
    # spec is verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1.
    target=f032ca3411372e245ebee9933a17e91411e3ad127b1a5dc0da2dfc203530346f
    env_root=92eb1c6bd96125ee555a5293d9be75eb24dce8c3508849c9e875c6815a81f14e
    thm_digest=3ed05a6548484a98c53656a17eed58b6b92441ce8028fb4a91f1d5e4263cddb9
    spec=b3c35201ff75fd3cf2f08eeb50c2b1f7a0102041a09a24dda534eb71f655af6f
    verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned
    helpers=Scripts/Ep1/Ep1Tiling2Helpers.lean
    theorem_src=Scripts/Ep1/Ep1Tiling2Theorem.lean
    ;;
  *)
    echo "unknown profile '$profile' (expected compact, balanced, tiling2-compact or tiling2-balanced)" >&2
    exit 2
    ;;
esac
theorem=${verifier}_sound_bits_124_ep1
helpers=${helpers:-Scripts/Ep1/Ep1Helpers.lean}
theorem_src=${theorem_src:-Scripts/Ep1/Ep1Theorem.lean}
# The executable's layout (see the header) and the digest-file key it selects.
if [[ -z $region ]]; then
  case $profile in
    compact|balanced) region=1073741824 ;;
    *) region=default ;;
  esac
fi
layout=()
digest_key=$profile
for opt in region stack; do
  val=${!opt}
  if [[ -z $val || ( $opt == region && $val == default ) ]]; then continue; fi
  if [[ ! $val =~ ^[1-9][0-9]*$ ]]; then
    echo "--$opt takes a number of bytes, not '$val'" >&2
    exit 2
  fi
  layout+=("--$opt" "$val")
  digest_key+=":$opt=$val"
done
if [[ $mode != derive && -z $target ]]; then
  echo "profile $profile has no Route D pins yet: run --derive-pins, review the theorem, commit the pins" >&2
  exit 2
fi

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

ix=$(realpath -e "${IX:-.lake/build/bin/ix}")
lake env lean -R Scripts/Ep1 -o "$work/$(basename "$helpers" .lean).olean" "$helpers"
# Preserve the name table so IxCC can resolve the Array equation proposals.
# Automatic ingress infers word and definition equations only.
lake env "$ix" compile --no-build --consts "$verifier" --equations \
  --report "$work/bin.report.json" --out "$work/bin.ixe" "$helpers"
thm_consts="$verifier,$theorem,ep1GetDNil,ep1GetDZero"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"' _ "$work" \
  "$ix" compile --no-build --consts "$thm_consts" \
  --equations --anon --out "$work/thm.ixe" "$theorem_src"

if [[ $mode == derive ]]; then
  # Constant addresses are those of anonymous content, so the theorem's is read from a named
  # copy of the same closure. The compile report's root is the canonical root of the binary
  # environment, which Route D compares with env_root.
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"' _ "$work" \
    "$ix" compile --no-build --consts "$thm_consts" \
    --equations --out "$work/thm-named.ixe" "$theorem_src"
  b3=${B3SUM:-b3sum}
  d_target=$(lake env "$ix" addr-of "$verifier" --ixe "$work/bin.ixe")
  d_env_root=$(jq -er .root "$work/bin.report.json")
  d_thm_digest=$("$b3" "$work/thm.ixe" | cut -d' ' -f1)
  d_spec=$(lake env "$ix" addr-of "$theorem" --ixe "$work/thm-named.ixe")
  echo "Route D pins of the current sources ($profile):"
  echo "    target=$d_target"
  echo "    env_root=$d_env_root"
  echo "    thm_digest=$d_thm_digest"
  echo "    spec=$d_spec"
  echo "Review the theorem at spec, commit these four values above, then run without --derive-pins."
  exit 0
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

lake env lean -c "$work/route.c" tools/VerifyRouteD.lean
lake env leanc -O2 -o "$work/route" "$work/route.c" "@$work/objects.rsp"

ulimit -s 262144
if [[ $mode == build ]]; then
  .lake/build/bin/ixcc compile "$work/bin.ixe" --equations "$work/bin.ixe.equations.json" \
    --root "$verifier" -o "$work/ep1.o" \
    --exe "$elf" --stdin --rc on --opt --embed-cert "${layout[@]}"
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
echo "A modeled exit 0 printing #1 implies strict ${profile#tiling2-} acceptance under the pinned outer key."
case "$profile" in
  tiling2-*)
    echo "The 124-bit ROM conclusion is about the terminal outer circuit only, and also needs the key checks:"
    echo "lake exe ep1-tiling2-pinned-keys evaluates outerKeyCheckPinnedVk; the fixed-root hypothesis is evaluated by no run."
    ;;
  *)
    echo "The 124-bit ROM conclusion also needs outerKeyCheck of that key, which lake exe ep1-pinned-keys evaluates."
    ;;
esac
echo "Bind the intended public claims independently."
if (( check_digest )); then
  want=$(awk -v p="$digest_key" '$1 == p { print $2 }' "$root/Scripts/Ep1/elf-digests.txt")
  if [[ -z $digest || $digest != "$want" ]]; then
    echo "ELF BLAKE3 ${digest:-(none)} differs from Scripts/Ep1/elf-digests.txt ($digest_key: ${want:-no line})" >&2
    exit 4
  fi
  echo "ELF BLAKE3 matches Scripts/Ep1/elf-digests.txt."
fi
