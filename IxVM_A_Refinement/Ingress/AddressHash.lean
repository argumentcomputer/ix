import Ix.Address.Admission

/-! # 64-byte `B2M16` addresses for `IxVM_A_Refinement.Ingress`

`ixAddr` reads 64 bytes (`Vector UInt8 64`) as a canonical `Ix 0.6/1.0` `Address`;
`b2m16Pure_eq` and `admissionHash_eq` relate `Address.b2m16Pure` / `Address.admissionHash`
to `Cryptix.B2M16.root` without depending on any circuit program.
`ixAddrV05` / `blake3PureV05_eq` are retained solely for legacy `v0.5` archive migration. -/

namespace IxVM.Refinement.Ingress

/-- The 64-byte `Ix 0.6/1.0` address with these bytes. -/
def ixAddr (d : Vector UInt8 64) : Address := ⟨⟨d.toArray⟩⟩

/-- Every `ixAddr` carries exact width 64 bytes. -/
theorem ixAddr_size (d : Vector UInt8 64) : (ixAddr d).hash.size = 64 :=
  d.size_toArray

/-- `ixAddr` is injective on 64-byte vectors. -/
theorem ixAddr_inj {a b : Vector UInt8 64} (h : ixAddr a = ixAddr b) : a = b := by
  cases a with | mk da ha =>
  cases b with | mk db hb =>
  have harr : da = db := congrArg (fun x => x.hash.data) h
  subst harr
  rfl

/-- Convert a `Cryptix.CertiBlake2b.Digest64` into a 64-byte `Vector UInt8 64`. -/
def digest64ToVec (d : Cryptix.CertiBlake2b.Digest64) : Vector UInt8 64 :=
  ⟨d.toBytes.data, d.toBytes_size⟩

/-- The 64-byte `B2M16` digest of `bytes` as a `Vector UInt8 64`. -/
def b2m16Digest (bytes : List UInt8) : Vector UInt8 64 :=
  digest64ToVec (Cryptix.B2M16.root ⟨bytes.toArray⟩)

/-- `ixAddr` of `digest64ToVec d` is `⟨d.toBytes⟩`. -/
theorem ixAddr_digest64ToVec (d : Cryptix.CertiBlake2b.Digest64) :
    ixAddr (digest64ToVec d) = ⟨d.toBytes⟩ := rfl

/-- `Address.b2m16Pure` is `ixAddr` of the 64-byte `B2M16` digest. -/
theorem b2m16Pure_eq (bytes : List UInt8) :
    Address.b2m16Pure ⟨bytes.toArray⟩ = ixAddr (b2m16Digest bytes) := rfl

/-- Transition alias: `Address.blake3Pure` is definitionally `Address.b2m16Pure` (`64 B` `B2M16`). -/
theorem blake3Pure_eq (bytes : List UInt8) :
    Address.blake3Pure ⟨bytes.toArray⟩ = ixAddr (b2m16Digest bytes) := rfl

/-- `Address.admissionHash` equals `ixAddr` of the 64-byte `B2M16` digest (zero `@[implemented_by]`). -/
theorem admissionHash_eq (bytes : List UInt8) :
    Address.admissionHash ⟨bytes.toArray⟩ = ixAddr (b2m16Digest bytes) := rfl

/-- Every `Address.b2m16Pure` / `Address.admissionHash` output has exact size 64 bytes. -/
theorem b2m16Pure_size (bytes : List UInt8) :
    (Address.b2m16Pure ⟨bytes.toArray⟩).hash.size = 64 :=
  Address.b2m16Pure_size ⟨bytes.toArray⟩

/-- Single-chunk (`≤ 16,384` B) `Address.b2m16Pure` reduces directly to `IxB2mLeaf` with `isRoot = true`. -/
theorem b2m16Pure_single_chunk (bytes : List UInt8)
    (hlen : bytes.length ≤ Cryptix.B2M16.chunkSize) :
    Address.b2m16Pure ⟨bytes.toArray⟩ =
      ixAddr (digest64ToVec (Cryptix.B2M16.hashLeaf ⟨bytes.toArray⟩ 0 true)) := by
  have hba : (⟨bytes.toArray⟩ : ByteArray).size ≤ Cryptix.B2M16.chunkSize := by
    simpa [ByteArray.size] using hlen
  have hcc : Cryptix.B2M16.chunkCount (⟨bytes.toArray⟩ : ByteArray).size = 1 := by
    unfold Cryptix.B2M16.chunkCount Cryptix.B2M16.chunkSize at *
    by_cases hz : (⟨bytes.toArray⟩ : ByteArray).size = 0
    · simp [hz]
    · simp [hz]; omega
  have hcl : Cryptix.B2M16.chunkLen (⟨bytes.toArray⟩ : ByteArray).size 0 =
      (⟨bytes.toArray⟩ : ByteArray).size := by
    unfold Cryptix.B2M16.chunkLen Cryptix.B2M16.chunkSize at *
    by_cases hz : (⟨bytes.toArray⟩ : ByteArray).size = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
      by_cases hfull : 16384 ≤ (⟨bytes.toArray⟩ : ByteArray).size
      · simp [hfull]; omega
      · have hpos : 0 < (⟨bytes.toArray⟩ : ByteArray).size := by omega
        simp [hfull, hpos]
  have hext : (⟨bytes.toArray⟩ : ByteArray).extract 0 (⟨bytes.toArray⟩ : ByteArray).size =
      ⟨bytes.toArray⟩ := by
    simp [ByteArray.extract, ByteArray.copySlice, ByteArray.size]
  unfold Address.b2m16Pure Cryptix.B2M16.root Cryptix.B2M16.hashAndOutboard
  rw [hcc]
  simp only [Cryptix.B2M16.hashSubtree, Nat.le_refl, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
    hcl, hext]
  rfl

/-- Legacy `v0.5` 32-byte address helper (migration-only). -/
def ixAddrV05 (d : Vector UInt8 32) : AddressV05 := ⟨⟨d.toArray⟩⟩

/-- Legacy `v0.5` `AddressV05.blake3Pure` equals `ixAddrV05 (Blake3.Pure.digest bytes)`. -/
theorem blake3PureV05_eq (bytes : List UInt8) :
    AddressV05.blake3Pure ⟨bytes.toArray⟩ = ixAddrV05 (Blake3.Pure.digest bytes) := by
  simp [AddressV05.blake3Pure, Blake3.Pure.hash, ixAddrV05]

end IxVM.Refinement.Ingress
