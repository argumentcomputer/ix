module
public import Lean.ToExpr
public import Ix.Common
public import IxCK.Address.Core
public import Ix.Address.Pure

public section

/-! The host-facing address module: the pure 64-byte `B2M16` key from
`IxCK.Address.Core`, `Lean.ToExpr` instances, and `Address.b2m16` (pure 64-byte
`B2M16`, strictly outside kernel admission). Legacy 32-byte `AddressV05.blake3`
over `Blake3.Rust` lives in `Ix.Address.LegacyBlake3`.

Certified code imports `IxCK.Address.Core` (no hashing), `Ix.Address.Pure`
(`Address.b2m16Pure`), or `Ix.Address.Admission` (`Address.admissionHash`,
which is pure `Address.b2m16Pure` with zero `@[implemented_by]`). -/

deriving instance Lean.ToExpr for ByteArray
deriving instance Lean.ToExpr for Address
deriving instance Lean.ToExpr for AddressV05

/-- Compute the 64-byte `B2M16` content address of a `ByteArray` (host API). -/
def Address.b2m16 (x : ByteArray) : Address := Address.b2m16Pure x

/-- Transition alias routing all `Address.blake3` callers onto 64-byte `B2M16`. -/
abbrev Address.blake3 := Address.b2m16

/-- The 32-byte legacy BLAKE3 digest length is below the platform's word bound,
by cases on the word size (`System.Platform.numBits` is 32 or 64), avoiding
`native_decide` on legacy `AddressV05` calls. -/
theorem AddressV05.digestLen_lt_wordBound : 32 < 2 ^ System.Platform.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

/-- Legacy alias for `AddressV05.digestLen_lt_wordBound`. -/
abbrev Address.digestLen_lt_wordBound := AddressV05.digestLen_lt_wordBound

end
