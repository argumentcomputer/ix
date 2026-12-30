import IxCCAiur.Compression.Refine.EndToEnd.WideFirstHopMultiHopE2E
import IxCCAiur.Compression.Refine.Outer.WideCompressWrapRefines

/-!
# The wide pinned first hop of the shipped program, with its source refinement proved (`Refine.EndToEnd.ShippedWideFirstHopE2E`)

`WideFirstHopMultiHopE2E` composes ladders whose first hop is a `CompressWrapWidePinnedHop`, and
that hop carries the field `prov : WideStatementRootMirrorProvider …` as a hypothesis. This file
proves that field for the shipped program:

* `wideStatementRootMirrorProvider_of_matches`: for a preparation of
  `MultiStark.compressWrapProgram` with `MultiStarkSource.WideCW.Matches` and a certificate on
  which `retainedOkB retainedNamesRec` passes, the provider holds
  (`Refine.Outer.verify_root_compressWrap_wide_source_lenient`).
* `ShippedWidePinnedHop`: the wide pinned hop at the shipped program
  `MultiStark.compressWrapProgram`, as a package with no provider field. It has the program, the
  entry and the claim of hop 1 of the shipped ladder; its link is the unsegmented `OuterLink` with
  no batch messages, and the shipped hop 1 is a segmented batch with boundary messages, so this
  package is not that hop (see the module docstring of `WideFirstHopMultiHopE2E`; the source
  refinement proved here does not depend on the lowering and serves a segmented hop as well). In
  place of the provider it has `hm : MultiStarkSource.WideCW.Matches prep` and
  `hret : retainedOkB retainedNamesRec LO.cert = true`,
  the two hypotheses of the same kind that every shipped tiling2 hop carries
  (`ShippedSinglePinnedHop.hm`, `.hret`). `Scripts/CheckWideHopPins.lean` evaluates both on the
  prepared program and the certificate Lean builds for it.
* `shipped_wide_threeStage_multihop_heterogeneous_pcd_compose` and its four-hop instance: the
  combinators of `WideFirstHopMultiHopE2E` over `ShippedWidePinnedHop`.

What stays a hypothesis of the wide hop is what stays one for every hop package: the link `LO`
and the key facts `hdec`, `hsys`, `hkc`. They cannot hold of the pinned hop-1 key, which is
segmented (see the module docstring of `WideFirstHopMultiHopE2E`).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.ShippedWideFirstHopE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E
open Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
open Refine.EndToEnd.FrontendMultiHopE2E
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.WideFirstHopMultiHopE2E

/-- **The provider of the shipped wide program.** For a preparation of
`MultiStark.compressWrapProgram` whose prepared program is `MultiStarkSource.WideCW.program` and a
certificate that retains the functions of `retainedNamesRec`, every observed derivation of
`CompressWrap::verify_root` whose calls satisfy the field-argument bound on the certificate's
retained functions satisfies `CompressWrapMirrorLenient`. -/
theorem wideStatementRootMirrorProvider_of_matches
    {prep : Aiur.Modules.Prepared MultiStark.compressWrapProgram}
    (hm : MultiStarkSource.WideCW.Matches prep)
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source MultiStark.compressWrapEntry id}
    (hret : retainedOkB retainedNamesRec cert = true) :
    WideStatementRootMirrorProvider prep.environment.source MultiStark.compressWrapEntry
      cert.compiled.Retained where
  refines := fun hobs hfb =>
    Refine.Outer.verify_root_compressWrap_wide_source_lenient hm hobs
      (fun name hn j => hfb name (retainedOkB_spec hret name hn) j)

/-- **The wide pinned hop at the shipped program**: the one-shard pinned multi-arity hop with the
wide (unsegmented, no-message) link of `CompressWrap::verify_root` of
`MultiStark.compressWrapProgram`. It has the program, entry and claim of hop 1 of the shipped
ladder (`tools/ep1-tiling2/manifest.json`) and not its circuits, which are a segmented batch. The
fields are those of `CompressWrapWidePinnedHop` with the
source fixed to a matching preparation and the Boolean `hret` in place of the provider. -/
structure ShippedWidePinnedHop where
  prep : Aiur.Modules.Prepared MultiStark.compressWrapProgram
  hm : MultiStarkSource.WideCW.Matches prep
  idx : ℕ
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS1 : Pf.bounds.shards = 1
  hM0 : Pf.bounds.messages = 0
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterLink prep.environment.source MultiStark.compressWrapEntry key sys T idx
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))
  hret : retainedOkB retainedNamesRec LO.cert = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

namespace ShippedWidePinnedHop

/-- The wide pinned hop of `WideFirstHopMultiHopE2E`, its provider proved. -/
def toWidePinnedHop (h : ShippedWidePinnedHop) : CompressWrapWidePinnedHop where
  source := h.prep.environment.source
  entry := MultiStark.compressWrapEntry
  idx := h.idx
  balance := h.balance
  Pf := h.Pf
  pre := h.pre
  hpre := h.hpre
  hS1 := h.hS1
  hM0 := h.hM0
  vkBytes := h.vkBytes
  key := h.key
  sys := h.sys
  T := h.T
  LO := h.LO
  prov := wideStatementRootMirrorProvider_of_matches h.hm h.hret
  hdec := h.hdec
  hsys := h.hsys
  hkc := h.hkc

theorem toWidePinnedHop_vkBytes (h : ShippedWidePinnedHop) :
    h.toWidePinnedHop.vkBytes = h.vkBytes := rfl

theorem toWidePinnedHop_idx (h : ShippedWidePinnedHop) : h.toWidePinnedHop.idx = h.idx := rfl

end ShippedWidePinnedHop

/-- **The combinator on a ladder with the wide pinned first hop and `m + 1` shipped hops.** No
provider hypothesis: the wide hop's source refinement is
`wideStatementRootMirrorProvider_of_matches`. -/
theorem shipped_wide_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (h0 : ShippedWidePinnedHop) (tail : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (wideFirstLadder h0.toWidePinnedHop tail) kA TA sysA kV TV
      sysV idxV rowCap AggrRel InnerFails :=
  shipped_wideFirst_threeStage_multihop_heterogeneous_pcd_compose h0.toWidePinnedHop tail hInner

/-- **The combinator on the four-hop ladder with the wide pinned first hop** (wide, tiling2,
tiling2, outer), the wide hop's source refinement proved. -/
theorem shipped_wide_threeStage_4hop_heterogeneous_pcd_compose
    (h1 : ShippedWidePinnedHop) (h2 h3 : ShippedPinnedHop) (h4 : ShippedNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderHeterogeneousPcdConclusion (shippedFourHopLadder h1.toWidePinnedHop h2 h3 h4) kA TA sysA
      kV TV sysV idxV rowCap AggrRel InnerFails :=
  shipped_wideFirst_threeStage_4hop_heterogeneous_pcd_compose h1.toWidePinnedHop h2 h3 h4 hInner

/-- The statement the combinator proves of the first hop of the four-hop ladder: the wide
mirror statement at the hop's entry index. -/
theorem shippedFourHopLadder_zero_stmt (h1 : ShippedWidePinnedHop) (h2 h3 : ShippedPinnedHop)
    (h4 : ShippedNarrowHop) (pre : BatchPreamble Goldilocks Digest) :
    (shippedFourHopLadder h1.toWidePinnedHop h2 h3 h4 0).Stmt pre =
      OuterWideCompressWrapMirrorLenientHolds h1.idx pre := rfl

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.ShippedWideFirstHopE2E.wideStatementRootMirrorProvider_of_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wideStatementRootMirrorProvider_of_matches

/-- info: 'Refine.EndToEnd.ShippedWideFirstHopE2E.shipped_wide_threeStage_4hop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_wide_threeStage_4hop_heterogeneous_pcd_compose

end Refine.EndToEnd.ShippedWideFirstHopE2E
