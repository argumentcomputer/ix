import IxCK.Address.Core
import Aiur.AST
import Aiur.Library.U32.Goldilocks

set_option autoImplicit false

/-! # Packed claim digest (`IxVM.Refinement.Digest`)

Neutral definition of the 8-word Goldilocks packed BLAKE3 digest argument shared between
`Ix.IxVM.Refinement.Statement`, `Ix.Cert.IxVMBridge.ClaimsBytes`, and `IxVM-C` /
compression proof modules without pulling in the Aiur-authored `IxVM-A` program tree. -/

namespace IxVM.Refinement

/-- `verify_claim`'s public input: the claim digest as eight field elements. -/
abbrev Digest := Fin 8 → Aiur.Library.U32.Goldilocks.F

/-- **A digest as `verify_claim`'s public input**: eight words, word `i` the
little-endian value of bytes `4i … 4i+3` (`Blake3::pack_digest` of the
digest's words; `IxVM.ClaimHarness.packedDigestKey` on the host). Each word
is below `2^32`, so packing is injective on 32-byte digests. -/
def packDigest (a : Address) : Digest := fun i =>
  let byte (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
  ((byte (4 * i.val) + 256 * byte (4 * i.val + 1) + 65536 * byte (4 * i.val + 2) +
    16777216 * byte (4 * i.val + 3) : Nat) : Aiur.Library.U32.Goldilocks.F)

/-- The source value of a `[Field; 8]` argument. -/
def digestValue (d : Digest) : Aiur.SourceValue Aiur.Library.U32.Goldilocks.F :=
  .tuple (List.ofFn fun i => .field (d i))

end IxVM.Refinement
