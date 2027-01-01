import Ix.Cert.MultiStark.OuterCompiled.Defs
import Ix.Cert.MultiStark.OuterCompiled.ProofsBase
import Ix.Cert.MultiStark.OuterCompiled.ProofsWire
import Ix.Cert.MultiStark.OuterCompiled.ProofsKey
import Ix.Cert.MultiStark.OuterCompiled.ProofsCompact
import Ix.Cert.MultiStark.OuterCompiled.ProofsFri
import Ix.Cert.MultiStark.OuterCompiled.ProofsStark

/-! # Compiled x86-64 Twin of the Endpoint 1 Balanced Outer Verifier (`Ix.Cert.MultiStark.OuterCompiled`)

Umbrella module re-exporting the monomorphized, first-order, structurally-recursive Endpoint 1
balanced outer verifier twin and its Path 1A exact semantic equality proofs against
`Ix.Cert.MultiStark.OuterCompact.outerAccepts false "balanced"`:

* `OuterCompiled.Defs`: pure executable definitions (`F32`, `E32`, `B3`, wire decoders/encoders,
  `v6` challenger, pruned MMCS, multi-arity tensor FRI, STARK verifier, and `verifyEp1BalancedCompiled`).
* `OuterCompiled.ProofsBase`: basic arithmetic/byte lemmas, `F32`/`E32` field bridges, conversion
  embeddings (`ofG`, `ofE`, `ofKey`, `ofSystem`, `ofProof`), BLAKE3, and `v6` challenger proofs.
* `OuterCompiled.ProofsWire`: indexed `ByteArray` wire decoder combinators and `decodeClaims32_eq`.
* `OuterCompiled.ProofsKey`: key decoding (`readKeyRaw32_eq`), validation (`keyCheck32_eq`), and
  system construction (`keyToSystem32_eq`).
* `OuterCompiled.ProofsCompact`: compact `v6` proof decoding and canonical re-encoding
  (`decodeCompactV6_32_eq`).
* `OuterCompiled.ProofsFri`: pruned Merkle multi-openings (`F32` & `E32`) and multi-arity
  tensor-batched FRI verification proofs.
* `OuterCompiled.ProofsStark`: single-proof STARK verification (`verifyTensorMultiArity32_eq`),
  key wire bounds, `verifyCompactBalanced32_eq`, and `verifyEp1BalancedCompiled_eq`.
-/
