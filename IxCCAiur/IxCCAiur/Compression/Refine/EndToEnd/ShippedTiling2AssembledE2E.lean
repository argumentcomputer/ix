import IxCCAiur.Compression.Refine.EndToEnd.LadderPinnedKeyE2E
import Ix.Cert.ProgramBridge.OuterTiling2Assemble

/-!
# The shipped four-hop shape on hop packages built from checks

The shipped ladder is: a first hop with the wide claim, two pinned Option B (`MixedCompact`)
tiling2 hops, and a terminal tiling2 hop (`shippedTail`). This file

* builds the three kinds of Option B hop package from a record of link checks
  (`Ix.Cert.ProgramBridge.Tiling2MixedLinkChecks`: export data, key-side bounds, the conclusions of
  the circuit check and of the fixed-trace construction) and the key facts of the hop
  (`mixedPinnedHopOfChecks`, `mixedTransparentHopOfChecks`, `mixedZkHopOfChecks`), so that no field
  of a package is left that is not either such a check or data read from the bundle;
* states the conclusion for that shape in one theorem,
  `shipped_mixed_4hop_spec_liveOuterClaim_and_keys`: the three-stage bound with the live event and
  the hop specifications exposed (`LadderSpecE2E`), and, for every hop, that its pinned key bytes
  are its specification's key at keyed BLAKE3 (`LadderPinnedKeyE2E`).

The first hop is any `LadderHop` with the wide claim; for the shipped ladder it is the stated
segmented hop, which supplies `hw` and `hk1`.
-/

set_option autoImplicit false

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
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E (InnerPcd123Bound)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.WideFirstHopMultiHopE2E
open Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E
open Refine.EndToEnd.LadderSpecE2E
open Refine.EndToEnd.LadderPinnedKeyE2E

namespace Refine.EndToEnd.ShippedTiling2AssembledE2E

/-! ## Hop packages from checks -/

/-- **A pinned Option B hop (hops 2 and 3) from the checks of its link.** Every argument is data
read from the bundle, a Boolean evaluated on it, or a field of `c`. -/
def mixedPinnedHopOfChecks (outerProg : ShippedCompressWrapMultiHopE2E.ShippedOuterProgram)
    (prep : Aiur.Modules.Prepared outerProg.prog) (hm : outerProg.Matches prep)
    (balance : Bool) (Pf : Profile) (pre : Preset)
    (hpre : pre = .balanced ∨ pre = .ultraZk) (hS1 : Pf.bounds.shards = 1)
    (hM0 : Pf.bounds.messages = 0) (hrej : Pf.rejectInactivePreprocessed = true)
    (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (c : Tiling2MixedLinkChecks sys T)
    (hsrc : c.base.source = prep.environment.source)
    (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
    (hfind : prep.find? outerProg.entry = some sel) (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained c.base = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true) :
    ShippedMixedStrictPinnedHop where
  outerProg := outerProg
  prep := prep
  hm := hm
  balance := balance
  Pf := Pf
  pre := pre
  hpre := hpre
  hS1 := hS1
  hM0 := hM0
  hrej := hrej
  vkBytes := vkBytes
  key := key
  sys := sys
  T := T
  LO := c.link
  hsrc := hsrc
  sel := sel
  hfind := hfind
  hres := hres
  hret := hret
  hdec := hdec
  hsys := hsys
  hkc := hkc

/-- **A transparent Option B terminal hop from the checks of its link.** -/
def mixedTransparentHopOfChecks (outerProg : ShippedCompressWrapMultiHopE2E.ShippedOuterProgram)
    (prep : Aiur.Modules.Prepared outerProg.prog) (hm : outerProg.Matches prep)
    (profile : String) (Pf : Profile) (pre : Preset)
    (hP : outerProfileStrict false profile = some Pf) (hpre : outerPreset profile = some pre)
    (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (c : Tiling2MixedLinkChecks sys T)
    (hsrc : c.base.source = prep.environment.source)
    (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
    (hfind : prep.find? outerProg.entry = some sel) (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained c.base = true)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ShippedMixedStrictTransparentHop where
  outerProg := outerProg
  prep := prep
  hm := hm
  profile := profile
  Pf := Pf
  pre := pre
  hP := hP
  hpre := hpre
  vkBytes := vkBytes
  key := key
  sys := sys
  T := T
  LO := c.link
  hsrc := hsrc
  sel := sel
  hfind := hfind
  hres := hres
  hret := hret
  hdec := hdec
  hsys := hsys
  hk := hk
  hT := hT
  hRoot := hRoot

/-- **A hiding Option B terminal hop from the checks of its link.** `claims` and `proof` are one
accepted proof of the bundle (the package's field `hacc`). -/
def mixedZkHopOfChecks (outerProg : ShippedCompressWrapMultiHopE2E.ShippedOuterProgram)
    (prep : Aiur.Modules.Prepared outerProg.prog) (hm : outerProg.Matches prep)
    (profile : String) (vkBytes claims proof : ByteArray) (key : ZkKey)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (c : Tiling2MixedLinkChecks sys T)
    (hsrc : c.base.source = prep.environment.source)
    (sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances)
    (hfind : prep.find? outerProg.entry = some sel) (hres : sel.resolved.name = outerProg.entry)
    (hret : tiling2RetainedOkB outerProg.retained c.base = true)
    (hacc : outerAcceptsStrict true profile vkBytes claims proof = true)
    (hk : outerZkKeyCheckPinnedVk profile vkBytes = true)
    (hdec : decodeZkKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hT : fixedTraceOkZk sys T = true)
    (hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    ShippedMixedStrictZkPinnedVkHop where
  outerProg := outerProg
  prep := prep
  hm := hm
  profile := profile
  vkBytes := vkBytes
  claims := claims
  proof := proof
  key := key
  sys := sys
  T := T
  LO := c.link
  hsrc := hsrc
  sel := sel
  hfind := hfind
  hres := hres
  hret := hret
  hacc := hacc
  hk := hk
  hdec := hdec
  hsys := hsys
  hT := hT
  hRoot := hRoot

/-! ## The shipped shape -/

/-- **The three tiling2 hops of the shipped ladder**: two pinned Option B hops and a terminal hop
(transparent or hiding, Option B or C). -/
def shippedTail (h2 h3 : ShippedMixedStrictPinnedHop) (h4 : ShippedNarrowHop) :
    Fin 3 → ShippedMultiHop :=
  ![.pinnedIntermediate (.mixedStrictPinned h2), .pinnedIntermediate (.mixedStrictPinned h3),
    .terminalUnpinned h4]

/-- **The shipped four-hop shape: the bound with the live event and the specifications exposed,
and the pinned keys.** For a first hop `h1` with the wide claim whose pinned key is its
specification's key at keyed BLAKE3, two pinned Option B tiling2 hops and a terminal hop:

1. the three-stage conclusion of `LadderSpecE2E` at the hops' own specifications
   (`fun i => (hops i).spec`), with the live outer-claim event;
2. for every hop, `PinnedKeyIsModelKey`.

With `h2`, `h3` built by `mixedPinnedHopOfChecks` and `h4` by `mixedTransparentHopOfChecks` or
`mixedZkHopOfChecks`, the hypotheses about hops 2 to 4 are the arguments of those functions. -/
theorem shipped_mixed_4hop_spec_liveOuterClaim_and_keys
    (h1 : LadderHop) {idx1 : ℕ} (hw : h1.wideIdx? = some idx1) (hk1 : PinnedKeyIsModelKey h1)
    (h2 h3 : ShippedMixedStrictPinnedHop) (h4 : ShippedNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    LadderSpecLivePcdConclusion
      (firstLadder (m := 2) h1 (shippedTail h2 h3 h4))
      (fun i => (firstLadder (m := 2) h1 (shippedTail h2 h3 h4) i).spec)
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
      ((i : Fin 3) → Tiling2RootSpec (shippedTail h2 h3 h4 i).toCompressWrapNarrowHop.base)
      (WideFirstLiveOuterClaimHolds h1.vkBytes idx1 (shippedTail h2 h3 h4))
      (WideFirstLiveOuterClaimUnchained h1.vkBytes (shippedTail h2 h3 h4)) ∧
    ∀ i : Fin 4, PinnedKeyIsModelKey (firstLadder (m := 2) h1 (shippedTail h2 h3 h4) i) :=
  ⟨first_spec_threeStage_multihop_liveOuterClaim_pcd_compose (m := 2) h1 hw
      (shippedTail h2 h3 h4) hInner,
    pinnedKeyIsModelKey_firstLadder (m := 2) h1 (shippedTail h2 h3 h4) hk1⟩

/-- The link of a hop built by `mixedPinnedHopOfChecks` is the link of its checks. -/
theorem mixedPinnedHopOfChecks_LO (outerProg) (prep) (hm) (balance) (Pf) (pre) (hpre) (hS1) (hM0)
    (hrej) (vkBytes) (key) (sys) (T) (c : Tiling2MixedLinkChecks sys T) (hsrc) (sel) (hfind)
    (hres) (hret) (hdec) (hsys) (hkc) :
    (mixedPinnedHopOfChecks outerProg prep hm balance Pf pre hpre hS1 hM0 hrej vkBytes key sys T
      c hsrc sel hfind hres hret hdec hsys hkc).LO = c.link :=
  rfl

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.ShippedTiling2AssembledE2E.mixedPinnedHopOfChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedPinnedHopOfChecks

/-- info: 'Refine.EndToEnd.ShippedTiling2AssembledE2E.mixedTransparentHopOfChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedTransparentHopOfChecks

/-- info: 'Refine.EndToEnd.ShippedTiling2AssembledE2E.mixedZkHopOfChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedZkHopOfChecks

/-- info: 'Refine.EndToEnd.ShippedTiling2AssembledE2E.shipped_mixed_4hop_spec_liveOuterClaim_and_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_mixed_4hop_spec_liveOuterClaim_and_keys

end Refine.EndToEnd.ShippedTiling2AssembledE2E
