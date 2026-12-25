import Cryptix.CertiFRI.P3.WireZk
import Cryptix.CertiFRI.P3.Blake3

set_option autoImplicit false

/-! # One-hop wide shrinker key digests

The command-line verifier and the outer key builders share the pinned
entry index and digest encoding. Computing the digest needs only the
decoded key and the entry index, so the verifier can remain independent
of the recursive program's source and compilation. -/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The callable number of the recursive verifier's entry. -/
def recursionEntryIndex : Nat := 0

/-- The `derive_key` context of the shrinker key digest (`AIUR_SHRINKER_VK_CONTEXT`). -/
def shrinkerVkContext : String := "ix/stark-shrinker/aiur-wide/v3/vk"

/-- **The preimage of the `shrinker_vk_digest` of a transparent outer key** in the pinned
configuration (`compute_aiur_shrinker_vk_digest`): envelope version `3`, mode `--stark-128`
(tag `1`), protocol `6`, extension degree `3`, tensor batching, the `compact-v1` codec, one hop,
`compiled-trace-v1` (tag `2`), the pinned key policy (tag `0`); the commitment and FRI
parameters, randomizer width `0` and least log degree `0` as `u16`; the entry's claim words `0`
and `1` (`CALL` channel `1`, the entry index) as `u64`; no hop-1 pin; the key's digest and its
fixed-trace roots. -/
def outerShrinkerVkPreimage (k : Key) (entryIdx : Nat) : List UInt8 :=
  encU16 3 ++ encU8 1 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 1 ++ encU8 2 ++
    encU8 0 ++
    ([k.params.logBlowup, k.params.capHeight, k.params.logFinalPolyLen, k.params.maxLogArity,
      k.params.numQueries, k.params.commitPowBits, k.params.queryPowBits, 0, 0].flatMap encU16) ++
    encU64 1 ++ encU64 entryIdx ++ encU8 0 ++ encDigest k.vkDigest ++
    (match k.preprocessedCommit with
      | none => encU8 0
      | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)

/-- **The `shrinker_vk_digest` of a transparent outer key** in the pinned configuration. -/
def outerShrinkerVkDigest (k : Key) (entryIdx : Nat) : Digest :=
  Blake3.deriveKey shrinkerVkContext ⟨(outerShrinkerVkPreimage k entryIdx).toArray⟩

/-- **The preimage of the `shrinker_vk_digest` of a hiding outer key** in the pinned
configuration: `outerShrinkerVkPreimage` with mode `--stark-128-zk` (tag `2`) and the key's
randomizer width and least log trace height. -/
def outerZkShrinkerVkPreimage (k : ZkKey) (entryIdx : Nat) : List UInt8 :=
  let p := k.key.params
  encU16 3 ++ encU8 2 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 1 ++ encU8 2 ++
    encU8 0 ++
    ([p.logBlowup, p.capHeight, p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits,
      p.queryPowBits, k.randomizerWidth, k.minLogDegree].flatMap encU16) ++
    encU64 1 ++ encU64 entryIdx ++ encU8 0 ++ encDigest k.key.vkDigest ++
    (match k.key.preprocessedCommit with
      | none => encU8 0
      | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)

/-- **The `shrinker_vk_digest` of a hiding outer key** in the pinned configuration. -/
def outerZkShrinkerVkDigest (k : ZkKey) (entryIdx : Nat) : Digest :=
  Blake3.deriveKey shrinkerVkContext ⟨(outerZkShrinkerVkPreimage k entryIdx).toArray⟩

end Ix.Cert.ProgramBridge
