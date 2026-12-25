import IxCCAiur.Compression.WireBridge.Batch

/-! # Inputs on which the two wire decoders disagree (`WireBridge.Differences`)

Concrete byte strings the mirror's decoders accept and CertiFRI's reject, one per kind of
difference that the agreement theorems of `WireBridge.Key` and `WireBridge.Batch` have to work
around:

* `keyShortBigConst`: a key with one circuit whose only node is the constant `5` under the large
  constant tag `1`. `readSystem` accepts it; CertiFRI's raw decoder `key` (and so `decodeKey`)
  rejects it, since a value below `2 ^ 16` has a small encoding.
* `batchActiveTwo`: a pinned batch with one header whose activation byte is `2`.
  `readBatchProof 1` accepts it; `decodeBatchPinned` rejects it, since `2` is not a `bool`. This
  is why `readBatchProof_decodeBatchPinned` needs `BatchCanonical`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder

/-- A dense `v6` key (layout `7`): canonical graph digest and stage-1 pinning, one circuit of one
node, the constant `5` written with the large-constant tag `1`, no fixed trace. -/
def keyShortBigConst : List UInt8 :=
  let c : KeyCircuit := ⟨1, 0, 0, 1, 1, 0, ⟨#[.const (Goldilocks.ofNat 5)], #[], #[]⟩⟩
  let header := (vkDigestOf #[c] #[0]).toBytes.data.toList
  [7, 0, 3, 0, 1, 0] ++ header ++ ([1, 0] ++ List.replicate 12 0) ++ [1, 0, 1, 0] ++
    -- main width, fixed width, fixed height, degree, group size, node count, prefix length
    [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] ++
    -- node 0: tag 1, value 5 as a `u64`
    [1, 5, 0, 0, 0, 0, 0, 0, 0] ++
    -- no zeros, no lookups, no fixed commitment, no fixed index
    [0, 0, 0, 0, 0, 255, 255]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem readSystem_accepts_short_big_const :
    (readSystem (ofBytes keyShortBigConst)).ok = 1 := by decide +kernel

theorem key_rejects_short_big_const :
    (runList key keyShortBigConst).isNone = true := by decide

/-- A pinned batch: one header with activation byte `2`, a one-root stage-1 cap of zeros, no log
heights and no claims; no messages, no shard proofs, no pinned values. -/
def batchActiveTwo : List UInt8 :=
  [1, 0, 0, 0, 0, 0, 0, 0] ++
    [1, 0, 0, 0, 0, 0, 0, 0, 2] ++
    [1, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 32 0 ++
    List.replicate 8 0 ++ List.replicate 8 0 ++
    List.replicate 8 0 ++ List.replicate 8 0 ++ List.replicate 8 0

theorem readBatchProof_accepts_active_two :
    (readBatchProof 1 (ofBytes batchActiveTwo)).ok = 1 := by decide

theorem pinnedBatch_rejects_active_two :
    (runList pinnedBatch batchActiveTwo).isNone = true := by decide

end WireBridge
