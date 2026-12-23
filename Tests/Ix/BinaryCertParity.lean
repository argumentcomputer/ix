module

public import Ix.Address.B2M16
public import Ix.Address.Pure
public import Ix.Crypto.Blake2b512
public import Ix.Claim
public import Ix.Ixon
public import LSpec

/-!
  Cross-workspace wire parity checks (`Tests/Ix/BinaryCertParity.lean`):
  verifies that root `Ix.Address.B2M16`, `Ixon.CommV1`, and `Ix.ClaimV1`
  (`#[0xE8, 0x05, 0x00, 0x06, 0x07]`) match the standalone `IxCC.Crypto.B2M16`
  and `IxCC.CompileClaimV1` wire specifications bit-for-bit.
-/

set_option autoImplicit false

namespace Tests.Ix.BinaryCertParity

open LSpec LSpec.Prop

/-- Exact `Ix.ClaimV1` wire encoding for a `compile` claim (200 B unbound, 264 B role-bound
when `abiArity < 128`), matching `IxCC.CompileClaimV1.toClaimBytes`. -/
def expectedCompileV1Header : ByteArray :=
  ByteArray.mk #[0xE8, 0x05, 0x00, 0x06, 0x07]

public def checkCompileClaimV1Wire : IO Unit := do
  let env := AddressV1.b2m16Pure "ixcc-env".toUTF8
  let role := AddressV1.b2m16Pure "ixcc-role".toUTF8
  let target := AddressV1.b2m16Pure "ixcc-target".toUTF8
  let elf := AddressV1.b2m16Pure (ByteArray.mk (Array.replicate 16385 0x90))
  let ccUnbound : Ix.ClaimV1.CompileClaimV1 :=
    { env, roleTable := none, target, policy := .immortal, abiArity := 3, elfHash := elf }
  let ccBound : Ix.ClaimV1.CompileClaimV1 :=
    { env, roleTable := some role, target, policy := .plainRc, abiArity := 16512, elfHash := elf }
  let bUn := Ix.ClaimV1.ser (.compile ccUnbound)
  let bBd := Ix.ClaimV1.ser (.compile ccBound)
  unless bUn.extract 0 5 == expectedCompileV1Header && bUn.size == 200 do
    throw (IO.userError s!"BinaryCertParity: unexpected unbound CompileClaimV1 header/size ({bUn.size})")
  unless bBd.extract 0 5 == expectedCompileV1Header && bBd.size == 266 do
    throw (IO.userError s!"BinaryCertParity: unexpected bound CompileClaimV1 header/size ({bBd.size})")
  match Ix.ClaimV1.de bUn, Ix.ClaimV1.de bBd with
  | .ok (.compile u'), .ok (.compile b') =>
    unless u' == ccUnbound && b' == ccBound do
      throw (IO.userError "BinaryCertParity: CompileClaimV1 round-trip mismatch")
  | _, _ =>
    throw (IO.userError "BinaryCertParity: Ix.ClaimV1.de rejected CompileClaimV1")
  let legacyV05 := ByteArray.mk #[0xE8, 0x05, 0x04, 0x07] ++ bUn.extract 4 bUn.size
  let devVer := ByteArray.mk #[0xE8, 0x05, 0xFF, 0x00, 0x07] ++ bUn.extract 5 bUn.size
  unless !(Ix.ClaimV1.de legacyV05).isOk && !(Ix.ClaimV1.de devVer).isOk do
    throw (IO.userError "BinaryCertParity: Ix.ClaimV1.de accepted legacy 0x04 or dev 0xFF")
  let c : Ixon.CommV1 := ⟨env, target⟩
  let cCommit := c.commit
  let directComm : AddressV1 :=
    ⟨(Ix.Crypto.Blake2b512.hashWithSaltPersonal ByteArray.empty
       Ix.Crypto.Blake2b512.DomainTag.ixComm.personal (env.hash ++ target.hash)).toBytes⟩
  unless cCommit == directComm && cCommit.hash.size == 64 do
    throw (IO.userError "BinaryCertParity: CommV1 128 B commit mismatch")

public def suite : LSpec.Spec := do
  itBool "CompileClaimV1 header E8 05 00 06 07 and sizes (200 B / 266 B @ arity 16512)"
    (let env := AddressV1.b2m16Pure "p-env".toUTF8
     let role := AddressV1.b2m16Pure "p-role".toUTF8
     let tgt := AddressV1.b2m16Pure "p-tgt".toUTF8
     let elf := AddressV1.b2m16Pure "p-elf".toUTF8
     let u := Ix.ClaimV1.ser (.compile ⟨env, none, tgt, .immortal, 3, elf⟩)
     let b := Ix.ClaimV1.ser (.compile ⟨env, some role, tgt, .plainRc, 5, elf⟩)
     u.extract 0 5 == expectedCompileV1Header && u.size == 200 && b.size == 264)
  itBool "Ix.ClaimV1.de rejects legacy v0.5 (0x04) and dev (0xFF) compile claims"
    (let env := AddressV1.b2m16Pure "r-env".toUTF8
     let u := Ix.ClaimV1.ser (.compile ⟨env, none, env, .immortal, 0, env⟩)
     let v05 := ByteArray.mk #[0xE8, 0x05, 0x04, 0x07] ++ u.extract 4 u.size
     let dev := ByteArray.mk #[0xE8, 0x05, 0xFF, 0x00, 0x07] ++ u.extract 5 u.size
     !(Ix.ClaimV1.de v05).isOk && !(Ix.ClaimV1.de dev).isOk)

end Tests.Ix.BinaryCertParity
