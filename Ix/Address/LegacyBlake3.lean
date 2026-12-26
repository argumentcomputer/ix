module
public import Ix.Address
public import Blake3.Rust

public section

/-! Legacy `v0.5` 32-byte BLAKE3 host helpers (`AddressV05.ofHasher`,
`AddressV05.blake3`) over the Rust BLAKE3 backend. Split out of `Ix.Address`
so pure `B2M16` library targets do not depend on the `Blake3.Rust` FFI crate. -/

/-- Finalize a Rust BLAKE3 hasher to a legacy 32-byte `AddressV05`. -/
def AddressV05.ofHasher (h : Blake3.Rust.Hasher) : AddressV05 :=
  ⟨(Blake3.Rust.Hasher.finalizeWithLength h 32 AddressV05.digestLen_lt_wordBound).val⟩

/-- Compute the legacy `v0.5` 32-byte BLAKE3 hash of a `ByteArray`. -/
def AddressV05.blake3 (x : ByteArray) : AddressV05 :=
  AddressV05.ofHasher ((Blake3.Rust.Hasher.init ()).update x)

end
