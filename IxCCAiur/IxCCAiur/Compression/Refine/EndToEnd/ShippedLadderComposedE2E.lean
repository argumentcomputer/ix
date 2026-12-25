import IxCCAiur.Compression.Refine.EndToEnd.ShippedTiling2AssembledE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedSegFirstHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.MatchesOfBEq
import Ix.Cert.ProgramBridge.Tiling2Check.Compose

/-!
# The shipped four-hop ladder from what the runs evaluate

`ShippedTiling2AssembledE2E.shipped_mixed_4hop_spec_liveOuterClaim_and_keys` states the bound of
the shipped four-hop shape (a first hop with the wide claim, two pinned Option B tiling2 hops, a
terminal tiling2 hop) on hop packages. This file builds every package from runs:

* **hop 1**, the segmented batch `CompressWrap::verify_root` hop, is lane `hop1seg`'s
  `shippedSegPinnedHop_of_run` (the values and Booleans of `Scripts/CheckHop1SegLink.lean`), put
  into the ladder through `LadderHop.stated`;
* **hops 2 and 3**, pinned `FixedHop::verify_root` hops whose program is fixed by the previous
  hop's key bytes, are `tiling2PinnedHop_of_run`;
* **hop 4**, the transparent terminal `FixedHop::verify_root` hop, is
  `tiling2TransparentHop_of_run`;

and `shipped_ladder_4hop_of_runs` states the four-hop conclusion with every hypothesis of one of
three kinds:

1. a named Boolean equal to `true` on values a runner computes from the key files and tiling
   inputs (`Scripts/CheckTiling2Links.lean` for hops 2 to 4, `Scripts/CheckHop1SegLink.lean` for
   hop 1);
2. an equation saying that a value is what a named function returns on those files (`decodeKey`,
   `toPinnedSystem`, `toSystem`, `buildTiling2Mixed`, `prep.find?`, `outerProfileStrict`,
   `outerPreset`, and hop 1's `buildExportedOf`, `exportExecution`, `segOuterKeyOfCertOf`);
3. one named assumption that is not a check: `hInner : InnerPcd123Bound …`, the bound of the inner
   recursion (which itself takes `ChildKnowledgeAfter` with its knowledge error `κ`).

The profiles `Pf2`, `Pf3` of the pinned hops are universally quantified: the theorem holds for
every profile that passes the hop's Booleans, and its event is acceptance under that profile. That
the profile is the one the next hop's circuit implements is not stated here.

The conclusion is about a prover who outputs a claim and a proof for every hop, all accepted
(`LadderSpecE2E`, `t2-interface.md` section 13.4); a holder of only the last proof is lane
`lastproof`'s statement.
-/

set_option autoImplicit false

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (callableIndexFast)
open Ix.Cert.Aggr.Recursion (ByteNode)
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E (InnerPcd123Bound)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
open Refine.EndToEnd.WideFirstHopMultiHopE2E
open Refine.EndToEnd.ShippedWideFirstHopLiveClaimE2E
open Refine.EndToEnd.LadderSpecE2E
open Refine.EndToEnd.LadderPinnedKeyE2E
open Refine.EndToEnd.ShippedTiling2AssembledE2E
open Refine.EndToEnd.SegFirstHopE2E
open Refine.EndToEnd.MatchesOfBEq

namespace Refine.EndToEnd.ShippedLadderComposedE2E

/-! ## Hops 2 and 3: pinned tiling2 hops -/

/-- **A pinned tiling2 hop of the shipped ladder (hop 2 or 3) from a run.** The hop's program is
`FixedHopKey.program predKey`, `predKey` the previous hop's key bytes. Every hypothesis is a
Boolean a run evaluates or an equation naming the function that computes a value:

* `hsz`, `hmb` (the `matches` line, `==` on the prepared program and tables), `hres`, `hret`;
* `hE`: the export is what `buildTiling2Mixed` returns on the hop's source and tiling input;
* `hfind`, `hdec`, `hsys`: the entry selection, the decoded key, its pinned system;
* `hw`, `hck`, `hsysOk`, `hgate`: the cheap conjuncts of CertiFRI's pinned key check;
* `hB`, `hSem`: the key-side bounds and the circuit semantics of every key circuit (lane
  `t2sem`'s closed-form Boolean on the builder's own width, shard count, offsets, bus entries,
  wide units and tables; the shard circuits' closed form is proved from the builder);
* `hroot`: the root Boolean (shape, powers of two, and the key's commitment equal to the
  streamed root of the hop's fixed matrices);
* `hprof`: the profile facts of the package. -/
theorem tiling2PinnedHop_of_run (predKey : ByteArray)
    (hsz : decide (predKey.size < 2 ^ 64) = true)
    (prep : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    (hmb : (prep.environment.source.program == Refine.Outer.NarrowFixedHop.program predKey &&
      prep.environment.source.tables == Refine.Outer.NarrowFixedHop.coreTables predKey) = true)
    (input : Tiling2Input) (E : Tiling2MixedExport)
    (hE : buildTiling2Mixed prep.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input = .ok E)
    (sel : Aiur.Modules.Selection (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances)
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel)
    (hres : (sel.resolved.name == _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) = true)
    (hret : tiling2RetainedOkB Refine.retainedNames E.base = true)
    (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hw : key.wireOk = true) (hck : key.check = true)
    (hB : tiling2MixedBoundsB sys E.base E.wideUnits.length = true)
    (hSem : tiling2SemClosedB sys E = true)
    (p : FixedRootStream.StreamPar)
    (hroot : tiling2ExportRootB p sys key.preprocessedCommit E = true)
    (balance : Bool) (Pf : Profile) (pre : Preset)
    (hprof : tiling2PinnedProfileB Pf pre = true)
    (hsysOk : KeyChecks.pinnedSysOk Pf pre sys balance true = true)
    (hgate : KeyChecks.pinnedGateOk Pf sys = true) :
    ∃ h : ShippedMixedStrictPinnedHop,
      h.outerProg = .fixedHop predKey (of_decide_eq_true hsz) ∧
      h.vkBytes = vkBytes ∧ h.key = key ∧ h.sys = sys ∧ h.T = tiling2ExportTrace sys E ∧
      h.LO.base = E.base ∧ h.Pf = Pf ∧ h.pre = pre ∧ h.balance = balance :=
  ⟨mixedPinnedHopOfChecks (.fixedHop predKey (of_decide_eq_true hsz)) prep
      (narrowFixedHop_matches_of_beq hmb) balance Pf pre
      (tiling2PinnedProfileB_spec hprof).1 (tiling2PinnedProfileB_spec hprof).2.1
      (tiling2PinnedProfileB_spec hprof).2.2.1 (tiling2PinnedProfileB_spec hprof).2.2.2
      vkBytes key sys (tiling2ExportTrace sys E)
      (tiling2LinkChecksOfRunClosed sys E (buildTiling2Mixed_replicate hE) hB hSem
        (tiling2ExportRootB_shape hroot))
      (buildTiling2Mixed_source hE) sel hfind (beq_iff_eq.mp hres) hret hdec hsys
      (tiling2KeyChecksPinned_of_run hdec hsys hw hck hroot hsysOk hgate),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Hop 4: the transparent terminal tiling2 hop -/

/-- **The transparent terminal tiling2 hop of the shipped ladder (hop 4) from a run**, at the
outer profile named `profile` (`"compact"` for the shipped compact proof). The hypotheses are
those of `tiling2PinnedHop_of_run` without the pinned key checks and the profile facts, and with
the hop-4 key system `key.toSystem`, the profile equations `hP`, `hpre`, and the pinned-key check
`hk` of the terminal verifier. -/
theorem tiling2TransparentHop_of_run (predKey : ByteArray)
    (hsz : decide (predKey.size < 2 ^ 64) = true)
    (prep : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey))
    (hmb : (prep.environment.source.program == Refine.Outer.NarrowFixedHop.program predKey &&
      prep.environment.source.tables == Refine.Outer.NarrowFixedHop.coreTables predKey) = true)
    (input : Tiling2Input) (E : Tiling2MixedExport)
    (hE : buildTiling2Mixed prep.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input = .ok E)
    (sel : Aiur.Modules.Selection (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep.environment.assembly.instances)
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel)
    (hres : (sel.resolved.name == _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) = true)
    (hret : tiling2RetainedOkB Refine.retainedNames E.base = true)
    (profile : String) (Pf : Profile) (pre : Preset)
    (hP : outerProfileStrict false profile = some Pf) (hpre : outerPreset profile = some pre)
    (vkBytes : ByteArray) (key : Key) (sys : System Goldilocks Digest)
    (hdec : decodeKey vkBytes = some key) (hsys : key.toSystem = some sys)
    (hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true)
    (hB : tiling2MixedBoundsB sys E.base E.wideUnits.length = true)
    (hSem : tiling2SemClosedB sys E = true)
    (p : FixedRootStream.StreamPar)
    (hroot : tiling2ExportRootB p sys key.preprocessedCommit E = true) :
    ∃ h : ShippedMixedStrictTransparentHop,
      h.outerProg = .fixedHop predKey (of_decide_eq_true hsz) ∧
      h.vkBytes = vkBytes ∧ h.key = key ∧ h.sys = sys ∧ h.T = tiling2ExportTrace sys E ∧
      h.LO.base = E.base ∧ h.Pf = Pf ∧ h.profile = profile :=
  ⟨mixedTransparentHopOfChecks (.fixedHop predKey (of_decide_eq_true hsz)) prep
      (narrowFixedHop_matches_of_beq hmb) profile Pf pre hP hpre vkBytes key sys
      (tiling2ExportTrace sys E)
      (tiling2LinkChecksOfRunClosed sys E (buildTiling2Mixed_replicate hE) hB hSem
        (tiling2ExportRootB_shape hroot))
      (buildTiling2Mixed_source hE) sel hfind (beq_iff_eq.mp hres) hret hdec hsys hk
      (tiling2ExportRootB_fixedTraceOk hroot) (tiling2ExportRootB_root hroot),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The shipped ladder -/

/-- **The shipped four-hop ladder, from the runs.** Hop 1 is the segmented `CompressWrap` hop of
lane `hop1seg` at the key `segOuterKeyOfCertOf` computes (its key bytes `encodeKey key1`); hop 2
is the pinned `FixedHop` hop of `encodeKey key1`, hop 3 the pinned `FixedHop` hop of hop 2's key
bytes `vk2`, hop 4 the transparent terminal `FixedHop` hop of hop 3's key bytes `vk3` at the outer
profile `profile4`. If every Boolean of the runs is `true`, there are hop packages with those keys,
systems, fixed traces, link bases and profiles for which:

1. the three-stage bound of `LadderSpecE2E` holds at the hops' own specifications, with the live
   outer-claim event (`LadderSpecLivePcdConclusion`);
2. every hop's key bytes are its specification's key at keyed BLAKE3 (`PinnedKeyIsModelKey`).

The one assumption that is not a check is `hInner`. -/
theorem shipped_ladder_4hop_of_runs
    -- hop 1: `Scripts/CheckHop1SegLink.lean` (lane `hop1seg`)
    {prep1 : Aiur.Modules.Prepared _root_.MultiStark.compressWrapProgram}
    {id1 : String → Except String Nat}
    {cert1 : CompiledCertOf prep1.environment.source _root_.MultiStark.compressWrapEntry id1}
    {ex1 : Aiur.Execution.Export Fp} {key1 : Key} {sys1 : System Goldilocks Digest}
    (hmb1 : (prep1.environment.source.program == MultiStarkSource.WideCW.program &&
      prep1.environment.source.tables == IxVM_A.coreTables) = true)
    (hb1 : buildExportedOf prep1.environment.source _root_.MultiStark.compressWrapEntry
      _root_.MultiStark.functionGroups = .ok ⟨id1, cert1⟩)
    (hex1 : prep1.environment.source.exportExecution [_root_.MultiStark.compressWrapEntry] =
      .ok ex1)
    (hret1 : retainedOkB retainedNamesRec cert1 = true)
    (hk1 : segOuterKeyOfCertOf OuterProfile.compact.fri cert1 ex1
      (callableIndexFast (certBytecodeOf cert1 ex1) _root_.MultiStark.compressWrapEntry) =
        .ok key1)
    (hsys1 : key1.toPinnedSystem = some sys1)
    (hlink1 : segOuterLinkChecksB OuterProfile.compact.fri (certBytecodeOf cert1 ex1)
      (callableIndexFast (certBytecodeOf cert1 ex1)) cert1.plan key1 = true)
    (hchk1 : rootChecksOfB cert1 [8, 8] (callableIndexFast (certBytecodeOf cert1 ex1))
      (callableIndexFast (certBytecodeOf cert1 ex1) _root_.MultiStark.compressWrapEntry) = true)
    (hkc1 : (segHopProfile key1 sys1).keyChecksPinnedImported .ultraZk (encodeKey key1)
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys1
        (outerTables OuterProfile.compact.fri (certBytecodeOf cert1 ex1))) false true = true)
    -- hop 2: `Scripts/CheckTiling2Links.lean`, predecessor key bytes `encodeKey key1`
    (hsz2 : decide ((encodeKey key1).size < 2 ^ 64) = true)
    (prep2 : Aiur.Modules.Prepared
      (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program (encodeKey key1)))
    (hmb2 : (prep2.environment.source.program ==
        Refine.Outer.NarrowFixedHop.program (encodeKey key1) &&
      prep2.environment.source.tables ==
        Refine.Outer.NarrowFixedHop.coreTables (encodeKey key1)) = true)
    (input2 : Tiling2Input) (E2 : Tiling2MixedExport)
    (hE2 : buildTiling2Mixed prep2.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input2 = .ok E2)
    (sel2 : Aiur.Modules.Selection
      (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program (encodeKey key1))
      prep2.environment.assembly.instances)
    (hfind2 : prep2.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel2)
    (hres2 : (sel2.resolved.name ==
      _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) = true)
    (hret2 : tiling2RetainedOkB Refine.retainedNames E2.base = true)
    (vk2 : ByteArray) (key2 : Key) (sys2 : System Goldilocks Digest)
    (hdec2 : decodeKey vk2 = some key2) (hsys2 : key2.toPinnedSystem = some sys2)
    (hw2 : key2.wireOk = true) (hck2 : key2.check = true)
    (hB2 : tiling2MixedBoundsB sys2 E2.base E2.wideUnits.length = true)
    (hSem2 : tiling2SemClosedB sys2 E2 = true)
    (p2 : FixedRootStream.StreamPar)
    (hroot2 : tiling2ExportRootB p2 sys2 key2.preprocessedCommit E2 = true)
    (balance2 : Bool) (Pf2 : Profile) (pre2 : Preset)
    (hprof2 : tiling2PinnedProfileB Pf2 pre2 = true)
    (hsysOk2 : KeyChecks.pinnedSysOk Pf2 pre2 sys2 balance2 true = true)
    (hgate2 : KeyChecks.pinnedGateOk Pf2 sys2 = true)
    -- hop 3: `Scripts/CheckTiling2Links.lean`, predecessor key bytes `vk2`
    (hsz3 : decide (vk2.size < 2 ^ 64) = true)
    (prep3 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk2))
    (hmb3 : (prep3.environment.source.program == Refine.Outer.NarrowFixedHop.program vk2 &&
      prep3.environment.source.tables == Refine.Outer.NarrowFixedHop.coreTables vk2) = true)
    (input3 : Tiling2Input) (E3 : Tiling2MixedExport)
    (hE3 : buildTiling2Mixed prep3.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input3 = .ok E3)
    (sel3 : Aiur.Modules.Selection (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk2)
      prep3.environment.assembly.instances)
    (hfind3 : prep3.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel3)
    (hres3 : (sel3.resolved.name ==
      _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) = true)
    (hret3 : tiling2RetainedOkB Refine.retainedNames E3.base = true)
    (vk3 : ByteArray) (key3 : Key) (sys3 : System Goldilocks Digest)
    (hdec3 : decodeKey vk3 = some key3) (hsys3 : key3.toPinnedSystem = some sys3)
    (hw3 : key3.wireOk = true) (hck3 : key3.check = true)
    (hB3 : tiling2MixedBoundsB sys3 E3.base E3.wideUnits.length = true)
    (hSem3 : tiling2SemClosedB sys3 E3 = true)
    (p3 : FixedRootStream.StreamPar)
    (hroot3 : tiling2ExportRootB p3 sys3 key3.preprocessedCommit E3 = true)
    (balance3 : Bool) (Pf3 : Profile) (pre3 : Preset)
    (hprof3 : tiling2PinnedProfileB Pf3 pre3 = true)
    (hsysOk3 : KeyChecks.pinnedSysOk Pf3 pre3 sys3 balance3 true = true)
    (hgate3 : KeyChecks.pinnedGateOk Pf3 sys3 = true)
    -- hop 4: `Scripts/CheckTiling2Links.lean`, predecessor key bytes `vk3`, terminal, transparent
    (hsz4 : decide (vk3.size < 2 ^ 64) = true)
    (prep4 : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk3))
    (hmb4 : (prep4.environment.source.program == Refine.Outer.NarrowFixedHop.program vk3 &&
      prep4.environment.source.tables == Refine.Outer.NarrowFixedHop.coreTables vk3) = true)
    (input4 : Tiling2Input) (E4 : Tiling2MixedExport)
    (hE4 : buildTiling2Mixed prep4.environment.source
      [_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry] input4 = .ok E4)
    (sel4 : Aiur.Modules.Selection (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program vk3)
      prep4.environment.assembly.instances)
    (hfind4 : prep4.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some sel4)
    (hres4 : (sel4.resolved.name ==
      _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) = true)
    (hret4 : tiling2RetainedOkB Refine.retainedNames E4.base = true)
    (profile4 : String) (Pf4 : Profile) (pre4 : Preset)
    (hP4 : outerProfileStrict false profile4 = some Pf4) (hpre4 : outerPreset profile4 = some pre4)
    (vk4 : ByteArray) (key4 : Key) (sys4 : System Goldilocks Digest)
    (hdec4 : decodeKey vk4 = some key4) (hsys4 : key4.toSystem = some sys4)
    (hk4 : outerTiling2KeyCheckPinnedVk false true profile4 vk4 = true)
    (hB4 : tiling2MixedBoundsB sys4 E4.base E4.wideUnits.length = true)
    (hSem4 : tiling2SemClosedB sys4 E4 = true)
    (p4 : FixedRootStream.StreamPar)
    (hroot4 : tiling2ExportRootB p4 sys4 key4.preprocessedCommit E4 = true)
    -- the inner recursion: the one assumption that is not a check
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    ∃ (h1 : ShippedSegPinnedHop) (h2 h3 : ShippedMixedStrictPinnedHop)
      (h4 : ShippedMixedStrictTransparentHop),
      (h1.vkBytes = encodeKey key1 ∧ h1.key = key1 ∧ h1.sys = sys1 ∧
        h1.idx = callableIndexFast (certBytecodeOf cert1 ex1) _root_.MultiStark.compressWrapEntry ∧
        h1.Pf = segHopProfile key1 sys1) ∧
      (h2.outerProg = .fixedHop (encodeKey key1) (of_decide_eq_true hsz2) ∧
        h2.vkBytes = vk2 ∧ h2.key = key2 ∧ h2.sys = sys2 ∧ h2.T = tiling2ExportTrace sys2 E2 ∧
        h2.LO.base = E2.base ∧ h2.Pf = Pf2) ∧
      (h3.outerProg = .fixedHop vk2 (of_decide_eq_true hsz3) ∧
        h3.vkBytes = vk3 ∧ h3.key = key3 ∧ h3.sys = sys3 ∧ h3.T = tiling2ExportTrace sys3 E3 ∧
        h3.LO.base = E3.base ∧ h3.Pf = Pf3) ∧
      (h4.outerProg = .fixedHop vk3 (of_decide_eq_true hsz4) ∧
        h4.vkBytes = vk4 ∧ h4.key = key4 ∧ h4.sys = sys4 ∧ h4.T = tiling2ExportTrace sys4 E4 ∧
        h4.LO.base = E4.base ∧ h4.Pf = Pf4 ∧ h4.profile = profile4) ∧
      LadderSpecLivePcdConclusion
        (firstLadder (m := 2) (.stated h1.toStated)
          (shippedTail h2 h3 (.mixedStrictTransparent h4)))
        (fun i => (firstLadder (m := 2) (.stated h1.toStated)
          (shippedTail h2 h3 (.mixedStrictTransparent h4)) i).spec)
        kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails
        ((i : Fin 3) → Tiling2RootSpec
          (shippedTail h2 h3 (.mixedStrictTransparent h4) i).toCompressWrapNarrowHop.base)
        (WideFirstLiveOuterClaimHolds (LadderHop.stated h1.toStated).vkBytes h1.toStated.idx
          (shippedTail h2 h3 (.mixedStrictTransparent h4)))
        (WideFirstLiveOuterClaimUnchained (LadderHop.stated h1.toStated).vkBytes
          (shippedTail h2 h3 (.mixedStrictTransparent h4))) ∧
      ∀ i : Fin 4, PinnedKeyIsModelKey
        (firstLadder (m := 2) (.stated h1.toStated)
          (shippedTail h2 h3 (.mixedStrictTransparent h4)) i) := by
  obtain ⟨h1, -, hidx1, hvk1, hkey1, hsys1', hPf1, -, -⟩ :=
    shippedSegPinnedHop_of_run hmb1 hb1 hex1 hret1 hk1 hsys1 hlink1 hchk1 hkc1
  obtain ⟨h2, hp2, hv2, hk2, hs2, hT2, hL2, hP2, -, -⟩ :=
    tiling2PinnedHop_of_run (encodeKey key1) hsz2 prep2 hmb2 input2 E2 hE2 sel2 hfind2 hres2
      hret2 vk2 key2 sys2 hdec2 hsys2 hw2 hck2 hB2 hSem2 p2 hroot2 balance2 Pf2 pre2 hprof2
      hsysOk2 hgate2
  obtain ⟨h3, hp3, hv3, hk3, hs3, hT3, hL3, hP3, -, -⟩ :=
    tiling2PinnedHop_of_run vk2 hsz3 prep3 hmb3 input3 E3 hE3 sel3 hfind3 hres3
      hret3 vk3 key3 sys3 hdec3 hsys3 hw3 hck3 hB3 hSem3 p3 hroot3 balance3 Pf3 pre3 hprof3
      hsysOk3 hgate3
  obtain ⟨h4, hp4, hv4, hk4', hs4, hT4, hL4, hP4', hpr4⟩ :=
    tiling2TransparentHop_of_run vk3 hsz4 prep4 hmb4 input4 E4 hE4 sel4 hfind4 hres4 hret4
      profile4 Pf4 pre4 hP4 hpre4 vk4 key4 sys4 hdec4 hsys4 hk4 hB4 hSem4 p4 hroot4
  refine ⟨h1, h2, h3, h4, ⟨hvk1, hkey1, hsys1', hidx1, hPf1⟩,
    ⟨hp2, hv2, hk2, hs2, hT2, hL2, hP2⟩, ⟨hp3, hv3, hk3, hs3, hT3, hL3, hP3⟩,
    ⟨hp4, hv4, hk4', hs4, hT4, hL4, hP4', hpr4⟩, ?_⟩
  exact shipped_mixed_4hop_spec_liveOuterClaim_and_keys (.stated h1.toStated) rfl
    ((pinnedKeyIsModelKey_stated_iff _).mpr h1.toStated_pinnedKey) h2 h3
    (.mixedStrictTransparent h4) hInner

/-! ## Axiom fences -/

/-- info: 'Refine.EndToEnd.ShippedLadderComposedE2E.tiling2PinnedHop_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2PinnedHop_of_run

/-- info: 'Refine.EndToEnd.ShippedLadderComposedE2E.tiling2TransparentHop_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tiling2TransparentHop_of_run

/-- info: 'Refine.EndToEnd.ShippedLadderComposedE2E.shipped_ladder_4hop_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_ladder_4hop_of_runs

end Refine.EndToEnd.ShippedLadderComposedE2E
