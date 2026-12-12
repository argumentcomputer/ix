#!/usr/bin/env bash
# Rebuild both EP1 closures and apply the pinned theorem to a grounded stdin ELF.
# Prerequisites at the repository root: lake build ix Ix.Cert.MultiStark.OuterCompiledSound
# Usage: Scripts/VerifyEp1Elf.sh [existing-ELF|--closures-only]
set -euo pipefail
if (( $# > 1 )); then
  echo "usage: $0 [existing-ELF|--closures-only]" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
elf=${1:-"$work/ep1"}
if (( $# == 1 )) && [[ "$elf" != --closures-only ]]; then elf=$(realpath -e "$elf"); fi
cd "$root"

# Consumer pins for this balanced-profile theorem. The STARK key and claim
# are inputs of the frame and require separate checks by the relying party.
target=2c9595d87a21c94983f1dc5fbcf87df3c1f7106668ef632cc311a6ab2051a7d7
env_root=f2f835c93371461881c4e0c40d50b220cc5399406f9f252dba891a10b8d57266
thm_digest=aa3463510f2961629844e2049a3c28f121ad09fa970c2db7287962b4bcc19a41
spec=14914b0e38b5576c6ceb7a9e3f0cae28da64a8af39b1057c9a19908eb20eb3f1
verifier=Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled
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
  echo "A modeled exit 0 printing #1 implies balanced acceptance for the decoded frame."
  echo "The 124-bit ROM conclusion requires outerKeyCheck. Bind the intended key and claims independently."
fi
