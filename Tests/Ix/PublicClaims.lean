import Ix.Cli.FormalAiur
import Ix.Cli.PureStarkVerifier

/-! The statement fixes the width independently of the packers. Check both host
entry points and the serialized claim supplied to the verifier. -/

namespace Tests.Ix.PublicClaims

open Ix.Cli

private def expectedRow (entry : UInt8) (digests : Array Address) : IO ByteArray := do
  let mut wire := ByteArray.empty
  for tag in #[1, 2 + 16 * digests.size, 1, entry.toNat] do
    wire := wire.push (UInt8.ofNat tag) ++ ⟨Array.replicate 7 0⟩
  for d in digests do
    unless d.hash.size == 64 do throw (IO.userError "expected a 64-byte B2M16 address")
    for i in [:16] do
      wire := wire ++ d.hash.extract (4 * i) (4 * i + 4) ++ ⟨#[0, 0, 0, 0]⟩
  return wire

def run : IO Unit := do
  let hash := fun (s : String) => Address.b2m16Pure s.toUTF8
  let claim : Ix.Claim :=
    .check { spec := hash "spec", binding := hash "binding", axioms := none } (hash "constant") none
  let bytes := Ix.Claim.ser claim
  let allowed := Aggr.allowedBlob "leaf key".toUTF8 7 "aggregation key".toUTF8 11
  let c := Address.b2m16Pure bytes
  let a := Address.b2m16Pure allowed
  let leaf := PureStarkVerifier.ixvmClaimsBytes 7 claim
  let root := PureStarkVerifier.aggrClaimsBytes allowed 11 bytes
  unless leaf == (← expectedRow 7 #[c]) && leaf == FormalAiur.ixvmClaimsBytes 7 claim &&
      root == (← expectedRow 11 #[a, c]) && allowed.size == 144 do
    throw (IO.userError "the serialized public inputs must recover every B2M16 byte in order")
  unless BatchVerifier.isDirectIxvmClaims leaf && !BatchVerifier.isDirectIxvmClaims root do
    throw (IO.userError "wrong direct or recursive claim layout")
  for i in [:64] do
    let changed := c.hash.set! i (c.hash[i]! ^^^ 1)
    if IxVM.ClaimHarness.packedDigestKey ⟨changed⟩ == IxVM.ClaimHarness.packedDigestKey c then
      throw (IO.userError s!"claim packing ignored byte {i}")

end Tests.Ix.PublicClaims
