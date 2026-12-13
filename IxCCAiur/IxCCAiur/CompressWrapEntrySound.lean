import IxCCAiur.HopEntrySound
import IxCCAiur.Compression.CompressWrapEntry
import IxCCAiur.Compression.CompressWrapSpec

set_option autoImplicit false

namespace IxCC.AiurBackend.HopEntrySound

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.IxVMBridge (Digest8)
open IxVM.Refinement (digestValue)
open CertifiedPassChain CompiledSourceLink

/-- An accepted compiled first hop has byte streams satisfying the aggregate-root verifier's
specification for the same public statement. The translation witness identifies the source
root with the entry selected for this build. -/
theorem compressWrap_eval_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked (recursiveAbi "CompressWrap::verify_root") front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (hfront : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (harity : rootDeclaredArityOk front.levels.src i 5 = true)
    (hsat : RootSatOf c.levels.src c.sourceId c.srcWit VerifierEntries.verifyCompressWrap)
    {a b : Digest8} {h h' : Heap CompiledSourceLink.F}
    (ev : EvalFn c.linked.prepared.environment.source.world "CompressWrap::verify_root"
      [digestValue a, digestValue b] h (.tuple []) h') :
    let r := digest32OfDigest8 a
    let s := digest32OfDigest8 b
    ∃ kb cb pb : List UInt8, kb.length < 2 ^ 32 ∧ cb.length < 2 ^ 32 ∧ pb.length < 2 ^ 32 ∧
      CompressWrapSpec.CompressWrapAccepted
        r.w0 r.w1 r.w2 r.w3 r.w4 r.w5 r.w6 r.w7
        s.w0 s.w1 s.w2 s.w3 s.w4 s.w5 s.w6 s.w7
        (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) := by
  obtain ⟨kb, cb, pb, hkb, hcb, hpb, accepted⟩ :=
    entry_eval_sound_of_rootSat_checked c hNoFuel hfront harity hsat ev
  exact ⟨kb, cb, pb, hkb, hcb, hpb, CompressWrapSpec.verifyRootBytes_sound accepted⟩

/-- info: 'IxCC.AiurBackend.HopEntrySound.compressWrap_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrap_eval_sound

end IxCC.AiurBackend.HopEntrySound
