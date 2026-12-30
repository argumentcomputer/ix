import IxCC.Ixon.PureHash

/-!
# Content hashing (`64 B` `B2M16`, pure `Init`-only Lean)

`Address.b2m16` (aliased as `Address.blake3` for transition compatibility) is
the content hash of every address IxCC computes: object and blob authentication,
Merkle roots, projection keys, resource commitments. It is pure `B2M16`
(`Address.b2m16Pure`, `IxCC.Ixon.PureHash`), with zero foreign code, zero
`native_decide`, and zero `Blake3` package dependency.
-/

namespace IxCC.Ixon

/-- `B2M16` of arbitrary bytes as a 64-byte `Address`: pure `Init`-only Lean. -/
def Address.b2m16 (x : ByteArray) : Address := Address.b2m16Pure x

/-- Compatibility alias definitionally equal to `Address.b2m16`. -/
abbrev Address.blake3 := Address.b2m16

/-- `Address.b2m16` is pure `B2M16`. -/
theorem Address.b2m16_eq_pure : Address.b2m16 = Address.b2m16Pure := rfl

/-- Compatibility lemma (`Address.blake3 = Address.blake3Pure`). -/
theorem Address.blake3_eq_pure : Address.blake3 = Address.blake3Pure := rfl

namespace Address

/-- The exact pairwise cryptographic premise used by semantic-address
theorems. It deliberately does not assert impossible global injectivity of a
fixed-width hash. -/
def B2M16NoCollision (left right : ByteArray) : Prop :=
  Address.b2m16 left = Address.b2m16 right → left = right

abbrev Blake3NoCollision := B2M16NoCollision

end Address

end IxCC.Ixon
