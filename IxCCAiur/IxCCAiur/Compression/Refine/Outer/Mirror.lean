import IxCCAiur.Compression.WireBridge.RecursionEntry
import Ix.Cert.ProgramBridge.OuterSourceSound

set_option autoImplicit false

/-! # The continuation of the outer statement: the recursion entry's mirror

`Ix.Cert.ProgramBridge.outerVerify_source_sound` ends at an observed derivation of
`MultiStark::verify_multi_stark_proof [a, b]` on the two digests the outer claim carries, with the
field-argument bound on the retained functions. `RecursionEntryMirror a b` is what the refinement
of that derivation to the mirror concludes: the system, claims and proof bytes the derivation reads
are accepted by `RecursionEntryPure.verifyMultiStarkProofPure` at system and claims digests whose
words are `a` and `b`. `RecursionEntryH2 retained` is `Ix.Cert.ProgramBridge.RecursionMirrorH2`
at that statement: the refinement lemma `verify_multi_stark_proof → mirror`, abstracted as a
hypothesis here (and discharged unconditionally in `Refine.Outer.EntryH2`).

`outerSource_recursionEntry`: under it, an outer preamble satisfying `OuterSourceHolds` whose
claim carries `a` and `b` has bytes `kb`, `cb`, `pb` accepted by the mirror, with
`packDigest8 (BLAKE3 kb) = a` and `packDigest8 (BLAKE3 cb) = b` (`recursionEntry_digests`).
-/

namespace Refine.Outer

open StarkWire RecursionEntryPure WireBridge
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement (packDigest8V05)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire

/-- **The mirror statement of the recursion entry on two digests**: some system, claims and proof
bytes, each fewer than `2 ^ 64`, are accepted by `verifyMultiStarkProofPure` at system and claims
digests whose words are `a` and `b`. -/
def RecursionEntryMirror (a b : Digest8) : Prop :=
  ∃ (kb cb pb : ByteArray) (sd cd : Digest32Words),
    kb.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧ digest8OfWords sd = a ∧ digest8OfWords cd = b ∧
    verifyMultiStarkProofPure sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1

/-- **The refinement of `verify_multi_stark_proof` to its mirror**, at the field-argument bound on
the functions `retained`. -/
abbrev RecursionEntryH2 (retained : String → Prop) : Prop :=
  RecursionMirrorH2 retained RecursionEntryMirror

/-- **An outer preamble satisfying the source statement has mirror-accepted bytes** whose BLAKE3
digests pack to the two digests of its claim, given the refinement of the recursion entry. -/
theorem outerSource_recursionEntry {key : Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    {L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    (H2 : RecursionEntryH2 L.cert.compiled.Retained)
    {pre : BatchPreamble Goldilocks Digest} (h : OuterSourceHolds L pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)]) :
    ∃ kb cb pb : ByteArray,
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ packDigest8V05 (AddressV05.blake3Pure cb) = b ∧
      ∃ sd cd : Digest32Words, verifyMultiStarkProofPure sd cd (ofBytes kb.data.toList)
        (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
  obtain ⟨kb, cb, pb, sd, cd, hks, hcs, hsd, hcd, hacc⟩ := outerSource_mirror H2 h hclaims
  obtain ⟨hk, hc⟩ := recursionEntry_digests hacc hks hcs
  exact ⟨kb, cb, pb, hk.trans hsd, hc.trans hcd, sd, cd, hacc⟩

end Refine.Outer
