module
public import IxCK.Address.Core
public import Ix.Address.B2M16
public import Ix.Address.B2M16Fast
public import Blake3.Pure

public section

/-! # Pure addresses (`Ix 0.6/1.0` 64-byte `B2M16` + legacy `v0.5` `BLAKE3`)

- `Address.b2m16Pure` (aliased as `AddressV1.b2m16Pure`) computes the universal
  64-byte `BLAKE2b-512` `B2M16` content address in pure Lean (zero foreign code,
  zero `native_decide`).
- `AddressV05.blake3Pure` remains strictly for read-only `v0.5` archive
  migration (`Ix.Migrate.V05ToV10`).
- `Address.blake3Pure` is a transition alias pointing definitionally to
  `Address.b2m16Pure`. -/

/-- Compute the universal `Ix 0.6/1.0` 64-byte `B2M16` (`BLAKE2b-512` 16 KiB Merkle)
content address of `x` in pure Lean with zero foreign code. -/
def Address.b2m16Pure (x : ByteArray) : Address :=
  ⟨(Ix.Address.B2M16.root x).toBytes⟩

/-- Kernel-verified zero-allocation replacement for `Address.b2m16Pure`
(standard axioms only; zero FFI, zero `@[implemented_by]`). -/
@[csimp] theorem Address.b2m16Pure_eq_fast :
    @Address.b2m16Pure = @Ix.Address.B2M16Fast.b2m16PureFast := by
  funext x
  exact (Ix.Address.B2M16Fast.b2m16PureFast_eq x).symm

/-- Compute both the 64-byte `B2M16` address and its `E9 08` pre-order outboard. -/
def Address.b2m16PureAndOutboard (x : ByteArray) : Address × ByteArray :=
  let (r, ob) := Ix.Address.B2M16.hashAndOutboard x
  (⟨r.toBytes⟩, ob)

/-- Every `Address.b2m16Pure` digest has exact width 64 bytes. -/
theorem Address.b2m16Pure_size (x : ByteArray) :
    (Address.b2m16Pure x).hash.size = 64 :=
  Ix.Crypto.Blake2b512.Digest64.toBytes_size _

/-- Compatibility aliases (`AddressV1 := Address`). -/
abbrev AddressV1.b2m16Pure := Address.b2m16Pure
abbrev AddressV1.b2m16PureAndOutboard := Address.b2m16PureAndOutboard
abbrev AddressV1.b2m16Pure_size := Address.b2m16Pure_size

/-- Legacy `v0.5` 32-byte Blake3 hash in pure Lean (migration-only). -/
def AddressV05.blake3Pure (x : ByteArray) : AddressV05 := ⟨(Blake3.Pure.hash x).val⟩

/-- Transition alias definitionally equal to `Address.b2m16Pure` (`64 B` `B2M16`). -/
abbrev Address.blake3Pure := Address.b2m16Pure

end
