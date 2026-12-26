import Ix.IxVM_A.V05

/-! # Legacy v0.5 32-byte BLAKE3 addresses for `IxVM_A_Refinement.Ingress`

`ixAddr` reads 32 bytes (`Vector UInt8 32`) as a legacy v0.5 `Address`;
`blake3Pure_eq` relates `IxVM.V05.blake3` to `Blake3.Pure.digest` without depending on any
circuit program. -/

namespace IxVM.Refinement.Ingress

/-- The legacy v0.5 32-byte address with these bytes. -/
def ixAddr (d : Vector UInt8 32) : Address := ⟨⟨d.toArray⟩⟩

/-- Every `ixAddr` carries exact width 32 bytes. -/
theorem ixAddr_size (d : Vector UInt8 32) : (ixAddr d).hash.size = 32 :=
  d.size_toArray

/-- `ixAddr` is injective on 32-byte vectors. -/
theorem ixAddr_inj {a b : Vector UInt8 32} (h : ixAddr a = ixAddr b) : a = b := by
  cases a with | mk da ha =>
  cases b with | mk db hb =>
  have harr : da = db := congrArg (fun x => x.hash.data) h
  subst harr
  rfl

/-- `IxVM.V05.blake3` is `ixAddr` of the pure 32-byte BLAKE3 digest. -/
theorem blake3Pure_eq (bytes : List UInt8) :
    IxVM.V05.blake3 ⟨bytes.toArray⟩ = ixAddr (Blake3.Pure.digest bytes) := by
  simp [IxVM.V05.blake3, Blake3.Pure.hash, ixAddr]

end IxVM.Refinement.Ingress
