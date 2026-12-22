module
public import IxCK.Address.Core
public import Ix.Address.B2M16
public import Blake3.Pure

public section

/-! # Pure addresses (`v1.0` `B2M16` + legacy `v0.5` `BLAKE3`)

- `AddressV1.b2m16Pure` computes the universal `Ix 1.0` 64-byte `BLAKE2b-512`
  `B2M16` content address in pure Lean (zero foreign code, zero `native_decide`).
- `Address.blake3Pure` remains for read-only `v0.5` archive verification and
  migration until Wave-3 removes remaining `v0.5` callers. -/

/-- Compute the legacy `v0.5` Blake3 hash of a `ByteArray` in pure Lean. -/
def Address.blake3Pure (x : ByteArray) : Address := ⟨(Blake3.Pure.hash x).val⟩

/-- Compute the `Ix 1.0` 64-byte `B2M16` (`BLAKE2b-512` 16 KiB Merkle) content
address of `x` in pure Lean with zero foreign code. -/
def AddressV1.b2m16Pure (x : ByteArray) : AddressV1 :=
  ⟨(Ix.Address.B2M16.root x).toBytes⟩

/-- Compute both the `Ix 1.0` `B2M16` address and its `E9 08` pre-order outboard. -/
def AddressV1.b2m16PureAndOutboard (x : ByteArray) : AddressV1 × ByteArray :=
  let (r, ob) := Ix.Address.B2M16.hashAndOutboard x
  (⟨r.toBytes⟩, ob)

/-- Every `AddressV1.b2m16Pure` digest has exact width 64 bytes. -/
theorem AddressV1.b2m16Pure_size (x : ByteArray) :
    (AddressV1.b2m16Pure x).hash.size = 64 :=
  Ix.Crypto.Blake2b512.Digest64.toBytes_size _

end
