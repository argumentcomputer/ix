import IxCCAiur.Compression.CompressWrapCoreSpec
import IxCCAiur.Blake3Spec

namespace WireBridge.Blake3Block

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.AiurBackend.Blake3Spec
open StarkWire CompressWrapSpec

variable {F : Type} [Field F] [DecidableEq F] {s : Generic.Source F}
variable (fieldOk : Aiur.Library.U32.Compatible F) (checked : checkBlake3World s = true)

include fieldOk checked

/-- The Aiur compression call refines one seven-round source operation. The full 64-bit
counter includes the chunk index for multi-chunk inputs. -/
theorem compress (cv : Digest32) (block : Block16) (counter : UInt64) (len flags : Nat)
    (hl : len < 256) (hf : flags < 256) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world "Blake3::compress_init"
      [vecV (digest32ToCV cv), vecV (block16ToPure block), u64v counter,
       .field (len : F), .field (flags : F)] h r h') :
    r = vecV (digest32ToCV (blake3Compress cv block counter.toUInt32
      (counter >>> 32).toUInt32 len.toUInt32 flags.toUInt32)) ∧ h' = h := by
  rw [blake3Compress_eq_pure]
  exact (Blake3Contracts.ofCheck fieldOk checked).compress_init hl hf ev

/-- A v6 Merkle parent is one fixed-size compression with its domain-specific IV and
flags. The result is the eight words of the verifier's parent digest in wire order. -/
theorem merkleParent (a b : DigestBytes) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn s.world "Blake3::compress_init"
      [vecV (digest32ToCV v6MerkleCompressCv), vecV (digestBytesToCV a ++ digestBytesToCV b),
       u64v 0, .field 64, .field 75] h r h') :
    r = vecV (digestBytesToCV (v6MerkleCompress a b)) ∧ h' = h := by
  unfold v6MerkleCompress
  rw [digest32ToDigestBytes_toCV]
  apply compress fieldOk checked v6MerkleCompressCv _ 0 64 75 (by decide) (by decide)
  exact ev

end WireBridge.Blake3Block
