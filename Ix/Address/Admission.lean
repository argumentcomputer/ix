module
public import Ix.Address.Pure

public section

/-! # The admission hash (`64 B` `B2M16`, zero `@[implemented_by]`)

`Address.admissionHash` is the content hash the root library instantiates the
certified Ixon entries at (`Ixon.Authenticated`). Both logically and at
runtime it is pure RFC 7693 `BLAKE2b-512` `B2M16` (`Address.b2m16Pure`) with
**zero `@[implemented_by]` substitutions** and **zero foreign code**, emptying
`Ix.Kernel.Audit.assumedSubstitutions := #[]`. -/

/-- Admission hash: pure RFC 7693 `BLAKE2b-512` `B2M16` (zero FFI, zero substitution). -/
@[expose] def Address.admissionHash (x : ByteArray) : Address :=
  Address.b2m16Pure x

/-- The admission hash is pure `B2M16`. -/
theorem Address.admissionHash_eq : Address.admissionHash = Address.b2m16Pure := rfl

/-- Every admission-hash digest has exact width 64 bytes. -/
theorem Address.admissionHash_size (x : ByteArray) :
    (Address.admissionHash x).hash.size = 64 :=
  Address.b2m16Pure_size x

/-- Compatibility aliases (`AddressV1 := Address`). -/
abbrev AddressV1.admissionHash := Address.admissionHash
abbrev AddressV1.admissionHash_eq := Address.admissionHash_eq
abbrev AddressV1.admissionHash_size := Address.admissionHash_size

end
