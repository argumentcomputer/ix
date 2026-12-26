import Ix.Address.Pure
import Ix.IxVM_A.Refinement.Address64

/-! # Native 64-byte `B2M16` addresses for `IxVM_A_Refinement.Ingress`

`ixAddr` reads 64 bytes (`Vector UInt8 64`) as a live `Address`;
`blake3Pure_eq` relates `Address.blake3Pure` (`= Address.b2m16Pure`) to
`Cryptix.B2M16.root` without depending on any circuit program. -/

namespace IxVM.Refinement.Ingress

/-- The 64-byte `B2M16` address with these bytes. -/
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

/-- Convert a `Cryptix.CertiBlake2b.Digest64` into its 64-byte vector. -/
def digest64ToVec (d : Cryptix.CertiBlake2b.Digest64) : Vector UInt8 64 :=
  ⟨d.toBytes.data, d.toBytes_size⟩

/-- `Address.blake3Pure` (`= Address.b2m16Pure`) is `ixAddr` of the pure 64-byte `B2M16` digest. -/
theorem blake3Pure_eq (bytes : List UInt8) :
    Address.blake3Pure ⟨bytes.toArray⟩ =
      ixAddr (digest64ToVec (Cryptix.B2M16.root ⟨bytes.toArray⟩)) :=
  rfl

end IxVM.Refinement.Ingress
