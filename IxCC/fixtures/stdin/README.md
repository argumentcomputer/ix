# Standard-input fixture

`XorZero.lean` defines `entry : ByteArray → Bool`. The executable reads standard
input and prints `#1` followed by a newline when the byte-wise XOR is zero,
including empty input. Otherwise it prints `#0` and a newline.

The anonymous, role-bound `xor.ixe` includes the checked `natBeq` entry, its
equation and the four limb representation equations. Exporting only `entry`
leaves the grounded compiler without the checked `natBeq` implementation.
The temporary source below prepends one import to the original source.
The named twin lets the producer resolve `entry`. The self-contained executable
is verified against both the expected entry and the expected environment.

## Reproduce and verify

Run from the Ix checkout root on Linux x86-64 with the pinned Lean 4.37.1
toolchain and ix 0.6.0. These commands create a private temporary directory
and compare its output with the fixture. They leave the fixture untouched.

```bash
set -euo pipefail
root=$(pwd -P)
lake build ix
lake -d IxCC build ixcc IxCC.Nat.Proof.LibEqns
export LEAN_PATH="$(lake -d IxCC env printenv LEAN_PATH)"
ix="$root/.lake/build/bin/ix"
ixcc="$root/IxCC/.lake/build/bin/ixcc"
fixture="$root/IxCC/fixtures/stdin"
work=$(mktemp -d)
cd "$work"

{
  printf '%s\n' 'import IxCC.Nat.Proof.LibEqns'
  cat "$fixture/XorZero.lean"
} > XorZeroBundled.lean

seeds='entry,IxCC.NatEntry.beq,IxCC.NatEntry.beq_eqn'
seeds+=',IxCC.NatRep.toLimbs_zero_eqn,IxCC.NatRep.toLimbs_succ_eqn'
seeds+=',IxCC.NatRep.ofLimbs_nil_eqn,IxCC.NatRep.ofLimbs_cons_eqn'
args=(compile --no-build --consts "$seeds" --equations --word-equations)
"$ix" "${args[@]}" --anon --out xor.ixe XorZeroBundled.lean
"$ix" "${args[@]}" --out xor.named.ixe XorZeroBundled.lean

target=ef13f5a0c837e6e2c201f9b3351f5cc7e362cc01ec581eee3f38ae16c4bf9626d9243412001230abc53c41108346a9fbb89c43442d6d1129f63836146839bb57
environment=e9b0b45f3a4d79b4e44721de538867b437ef0ab28fa02bf37f279601ccd671e7b0f208d4cefbf5e8fa2f36593fe46d46a5ba51c680ab90caea13331f50923c65
test "$("$ix" env addr entry --ixe xor.named.ixe)" = "$target"
cmp "$fixture/xor.ixe" xor.ixe
printf '%s  xor.ixe\n' '5bad97e7076bf35893356250139833b621b5a2050241fde9c7d29961f4bd29e3' | sha256sum -c -

"$ixcc" compile xor.ixe --root "entry=$target" --stdin --grounded \
  --embed-cert --exe xor.elf
"$ixcc" verify-exe xor.elf --grounded --expect-target "$target" \
  --expect-env "$environment"

printf '#1\n' > zero.expected
printf '#0\n' > nonzero.expected
./xor.elf < /dev/null | cmp - zero.expected
printf '\001\002\003' | ./xor.elf | cmp - zero.expected
printf '\001\002' | ./xor.elf | cmp - nonzero.expected
```
