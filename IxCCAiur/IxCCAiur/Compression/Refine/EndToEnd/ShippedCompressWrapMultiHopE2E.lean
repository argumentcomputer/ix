import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Compression.Refine.EndToEnd.CompressWrapMultiHopE2E

/-!
# Shipped `CompressWrap` & `FixedHop` Multi-Hop `LeanTiling2V1` E2E Connector (`Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`)

Closes the complete bridge-free end-to-end chain from:
1. **Live outer claim verification** (`OuterCompact.outerClaimOkTiling2Checked = true` via
   `Ix.Cert.ProgramBridge.batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_{single,zk}`),
2. **Concrete shipped narrow statement-root programs**:
   - `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`, via
     `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient`), and
   - `MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey` (`FixedHop::verify_root`, via
     `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient`),
3. **Production inner aggregation & compiled IxVM / Frontend `VSet.{u}`** across 4-hop
   (`compactFourHops = 4`) and RC2 8-hop (`maxAiurHops = 8`) chains over ALL 4 root shapes:
   - Shape-16 `Catalog` (`.ixc`),
   - Shape-17 `DynamicLink` (DLCs),
   - Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv`, and
   - `TopoShardOrdered` sharded `CheckEnv` / `CompiledLeaf`.

## Structure
- **Section 1 — Concrete Shipped `StatementRootMirrorProvider`s & Unified `ShippedNarrowHop`:**
  Instantiates `StatementRootMirrorProvider` concretely with BOTH
  `verify_root_compressWrap_narrow_prepared_lenient` (`shippedCompressWrapProvider`) and
  `verify_root_fixedHop_narrow_prepared_lenient` (`shippedFixedHopProvider` and
  `shippedFixedHopProvider_of_retainedNamesRec`), unified via `ShippedOuterProgram` and
  `ShippedNarrowHop` (freely mixing `CompressWrap::verify_root` + `FixedHop::verify_root` ×
  transparent / pinned-VK `--stark-zk` × Option B / Option C).
- **Section 2 — Live `outerClaimOkTiling2Checked` Bridges (`single` & `zk`), Multi-Hop Unchaining
  & Single-Event E2E Composition:**
  Connects live `outerClaimOkTiling2Checked = true` + `verifyCompact{Single,Zk}BytesOf = true` +
  static `Tiling2ClaimSpecMatches` directly to `HopChainValid`, `batchClaimsFp = requestClaimRows`,
  `CompressWrapMirrorLenient`, multi-hop `verifyMultiStarkProofPureF` unchaining down to the inner
  `IXAGGR2` `(vkDig 0, cb 0)` up to a concrete 256-bit BLAKE3 collision, and lifts any 3-stage or
  4-stage `CompressWrapMultiHopHeterogeneousPcdConclusion` via `prob_mono` into a single-event
  live-`outerClaimOkTiling2Checked` + shipped outer STARK + `VSet.{u}` soundness bound.
- **Section 3 — Master Shipped 3-Stage & 4-Stage Multi-Hop Combinators:**
  Direct shipped-hop instantiations of `CompressWrapMultiHopE2E`'s shared-oracle 3-stage and
  4-stage combinators (`transparent`, `zk_pinnedVk`, `heterogeneous`).
- **Section 4 — 3-Stage Shipped `4hop` & RC2 `8hop` E2E Capstones (All 4 Production Shapes):**
  Concrete shipped `ShippedNarrowHop` capstones over `fixed_ixvm_aggr` (`4hop` & `8hop`
  heterogeneous) across `Catalog`, `DynamicLink`, `LinkedCheckEnv`, and `ShardedTopo`.
- **Section 5 — 4-Stage Shipped `Frontend → IxonLite → Compiled IxVM → Aggr → CompressWrap/FixedHop`
  `4hop` & RC2 `8hop` E2E Capstones (All 4 Production Shapes):**
  Exact 4-stage counterparts lifted end-to-end from `verifyElabIxonLitePure`.
- **Section 6 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Fences:**
  1-to-1 axiom locks on every public theorem, strictly `⊆ [propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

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
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8V05 addressV05_blake3Pure_size certifri_blake3_eq_address_blake3Pure)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (AcceptedBatchInWithCap rootChecksFields16B)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E
open Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
open Refine.EndToEnd.FrontendMultiHopE2E
open Refine.EndToEnd.CompressWrapMultiHopE2E

universe u

/-! ## Section 1: Concrete Shipped `StatementRootMirrorProvider`s & Unified `ShippedNarrowHop` -/

section ShippedProviders

private theorem refine_fieldArgsAt_eq_ss (name : String) (j : Nat) (cs : List (Call Fp)) :
    Refine.fieldArgsAt name j cs = SourceSemantics.fieldArgsAt name j cs := by
  unfold Refine.fieldArgsAt SourceSemantics.fieldArgsAt
  congr 1
  funext c
  split_ifs
  · cases c.args[j]? with
    | none => rfl
    | some v => cases v <;> rfl
  · rfl

private theorem refineFieldArgsBounded_of_ss {calls : List (Call Fp)}
    (hb : FieldArgsBoundedOn (· ∈ Refine.retainedNames) calls (2 ^ 39)) :
    Refine.FieldArgsBounded calls Refine.callBound := by
  intro name hn j
  rw [refine_fieldArgsAt_eq_ss]
  exact hb name hn j

private theorem refineFieldArgsBounded_of_retainedRec {calls : List (Call Fp)}
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    Refine.FieldArgsBounded calls Refine.callBound := by
  intro name hn j
  rw [refine_fieldArgsAt_eq_ss]
  exact hb name (of_decide_eq_true (List.mem_filter.mp hn).2) j

/-- **Concrete `StatementRootMirrorProvider` for shipped `MultiStark.StarkShrinkNarrow.compressWrapProgram`**
(`CompressWrap::verify_root`), backed directly by `Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient`
with ZERO external bridge hypotheses. -/
theorem shippedCompressWrapProvider
    {prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (hm : Refine.Outer.NarrowCW.Matches prep)
    (hres : ∀ entry,
      prep.find? _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry →
      entry.resolved.name = _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry) :
    StatementRootMirrorProvider _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry retainedNamesRec :=
  ⟨fun ob hb => Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient hm hres ob hb⟩

/-- **Concrete `StatementRootMirrorProvider` for shipped `MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey`**
(`FixedHop::verify_root`, arbitrary `predKey.size < 2 ^ 64`, over `Refine.retainedNames`), backed
directly by `Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient` with ZERO external bridge
hypotheses. -/
theorem shippedFixedHopProvider {predKey : ByteArray} (hsz : predKey.size < 2 ^ 64)
    {prep : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : Refine.Outer.NarrowFixedHop.Matches predKey prep)
    (hres : ∀ entry,
      prep.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry →
      entry.resolved.name = _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) :
    StatementRootMirrorProvider (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry Refine.retainedNames := by
  refine ⟨fun ob hb => ?_⟩
  obtain ⟨hres0, kb, cb, sd, cd, -, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩ :=
    (Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient hsz hm hres ob
      (refineFieldArgsBounded_of_ss hb)).to_compressWrapStmt
  exact ⟨fun i => congrFun hres0 i, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩

/-- **Uniform `retainedNamesRec` `StatementRootMirrorProvider` for shipped
`MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey`** (`FixedHop::verify_root`), allowing
callers to use the uniform `retainedNamesRec` list across both `CompressWrap` and `FixedHop` hops. -/
theorem shippedFixedHopProvider_of_retainedNamesRec {predKey : ByteArray}
    (hsz : predKey.size < 2 ^ 64)
    {prep : Aiur.Modules.Prepared (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)}
    (hm : Refine.Outer.NarrowFixedHop.Matches predKey prep)
    (hres : ∀ entry,
      prep.find? _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry = some entry →
      entry.resolved.name = _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry) :
    StatementRootMirrorProvider (_root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey)
      prep _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry retainedNamesRec := by
  refine ⟨fun ob hb => ?_⟩
  obtain ⟨hres0, kb, cb, sd, cd, -, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩ :=
    (Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient hsz hm hres ob
      (refineFieldArgsBounded_of_retainedRec hb)).to_compressWrapStmt
  exact ⟨fun i => congrFun hres0 i, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩

/-- Selector over the two concrete shipped narrow statement-root outer verifier programs:
- `.compressWrap`: `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`),
- `.fixedHop predKey hsz`: `MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey`
  (`FixedHop::verify_root`, arbitrary `predKey.size < 2 ^ 64`). -/
inductive ShippedOuterProgram where
  | compressWrap
  | fixedHop (predKey : ByteArray) (hsz : predKey.size < 2 ^ 64)

namespace ShippedOuterProgram

def prog : ShippedOuterProgram → Aiur.Modules.Program Fp
  | .compressWrap => _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram
  | .fixedHop predKey _ => _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.program predKey

def entry : ShippedOuterProgram → String
  | .compressWrap => _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry
  | .fixedHop _ _ => _root_.MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry

def retained : ShippedOuterProgram → List String
  | .compressWrap => retainedNamesRec
  | .fixedHop _ _ => Refine.retainedNames

def Matches : (p : ShippedOuterProgram) → Aiur.Modules.Prepared p.prog → Prop
  | .compressWrap, prep => Refine.Outer.NarrowCW.Matches prep
  | .fixedHop predKey _, prep => Refine.Outer.NarrowFixedHop.Matches predKey prep

/-- Concrete `StatementRootMirrorProvider` for either shipped narrow program (`CompressWrap` or
`FixedHop`), eliminating all abstract `StatementRootMirrorProvider` parameters. -/
theorem provider (p : ShippedOuterProgram) {prep : Aiur.Modules.Prepared p.prog}
    (hm : p.Matches prep)
    (hres : ∀ entry, prep.find? p.entry = some entry → entry.resolved.name = p.entry) :
    StatementRootMirrorProvider p.prog prep p.entry p.retained := by
  cases p with
  | compressWrap => exact shippedCompressWrapProvider hm hres
  | fixedHop _ hsz => exact shippedFixedHopProvider hsz hm hres

end ShippedOuterProgram

/-- Concrete shipped (`CompressWrap` or `FixedHop`) Option C (`SingleCircuit`, transparent) hop. -/
structure ShippedSingleTransparentHop where
  outerProg : ShippedOuterProgram
  prep : Aiur.Modules.Prepared outerProg.prog
  hm : outerProg.Matches prep
  balance : Bool
  rejectInactive : Bool
  profile : String
  Pf : Profile
  pre : Preset
  hP : outerTiling2Profile balance rejectInactive profile = some Pf
  hpre : outerPreset profile = some pre
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances
  hfind : prep.find? outerProg.entry = some sel
  hres : sel.resolved.name = outerProg.entry
  hret : tiling2RetainedOkB outerProg.retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toSystem = some sys
  hk : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytes = true
  hT : KeyChecks.fixedTraceOk sys T = true
  hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]

/-- Concrete shipped (`CompressWrap` or `FixedHop`) Option B (`MixedCompact`, strict transparent) hop. -/
structure ShippedMixedStrictTransparentHop where
  outerProg : ShippedOuterProgram
  prep : Aiur.Modules.Prepared outerProg.prog
  hm : outerProg.Matches prep
  profile : String
  Pf : Profile
  pre : Preset
  hP : outerProfileStrict false profile = some Pf
  hpre : outerPreset profile = some pre
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances
  hfind : prep.find? outerProg.entry = some sel
  hres : sel.resolved.name = outerProg.entry
  hret : tiling2RetainedOkB outerProg.retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toSystem = some sys
  hk : outerTiling2KeyCheckPinnedVk false true profile vkBytes = true
  hT : KeyChecks.fixedTraceOk sys T = true
  hRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]

/-- Concrete shipped (`CompressWrap` or `FixedHop`) Option C (`SingleCircuit`, pinned-VK `--stark-zk`) hop. -/
structure ShippedSingleZkPinnedVkHop where
  outerProg : ShippedOuterProgram
  prep : Aiur.Modules.Prepared outerProg.prog
  hm : outerProg.Matches prep
  profile : String
  vkBytes : ByteArray
  claims : ByteArray
  proof : ByteArray
  key : ZkKey
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2SingleLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances
  hfind : prep.find? outerProg.entry = some sel
  hres : sel.resolved.name = outerProg.entry
  hret : tiling2RetainedOkB outerProg.retained LO.base = true
  hacc : outerAccepts true profile vkBytes claims proof = true
  hk : outerZkKeyCheckPinnedVk profile vkBytes = true
  hdec : decodeZkKey vkBytes = some key
  hsys : key.toSystem = some sys
  hT : fixedTraceOkZk sys T = true
  hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]

/-- Concrete shipped (`CompressWrap` or `FixedHop`) Option B (`MixedCompact`, strict pinned-VK `--stark-zk`) hop. -/
structure ShippedMixedStrictZkPinnedVkHop where
  outerProg : ShippedOuterProgram
  prep : Aiur.Modules.Prepared outerProg.prog
  hm : outerProg.Matches prep
  profile : String
  vkBytes : ByteArray
  claims : ByteArray
  proof : ByteArray
  key : ZkKey
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances
  hfind : prep.find? outerProg.entry = some sel
  hres : sel.resolved.name = outerProg.entry
  hret : tiling2RetainedOkB outerProg.retained LO.base = true
  hacc : outerAcceptsStrict true profile vkBytes claims proof = true
  hk : outerZkKeyCheckPinnedVk profile vkBytes = true
  hdec : decodeZkKey vkBytes = some key
  hsys : key.toSystem = some sys
  hT : fixedTraceOkZk sys T = true
  hRoot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]

/-- **Unified concrete shipped narrow hop (`ShippedNarrowHop`):**
freely mixes shipped `CompressWrap::verify_root` and `FixedHop::verify_root` across all 4
`LeanTiling2V1` modes (transparent / pinned-VK `--stark-zk` × Option B / Option C), with **ZERO**
abstract `StatementRootMirrorProvider` and **ZERO** `MirrorBridge` hypotheses. -/
inductive ShippedNarrowHop where
  | singleTransparent (h : ShippedSingleTransparentHop)
  | mixedStrictTransparent (h : ShippedMixedStrictTransparentHop)
  | singleZkPinnedVk (h : ShippedSingleZkPinnedVkHop)
  | mixedStrictZkPinnedVk (h : ShippedMixedStrictZkPinnedVkHop)

namespace ShippedNarrowHop

/-- Lower any concrete `ShippedNarrowHop` into `CompressWrapMultiHopE2E.CompressWrapNarrowHop`
via `ShippedOuterProgram.provider`. -/
def toCompressWrapNarrowHop : ShippedNarrowHop → CompressWrapNarrowHop
  | .singleTransparent h =>
    .singleTransparent {
      prog := h.outerProg.prog, prep := h.prep, extName := h.outerProg.entry
      retained := h.outerProg.retained
      prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
      balance := h.balance, rejectInactive := h.rejectInactive, profile := h.profile
      Pf := h.Pf, pre := h.pre, hP := h.hP, hpre := h.hpre
      vkBytes := h.vkBytes, key := h.key, sys := h.sys, T := h.T
      LO := h.LO, hsrc := h.hsrc, sel := h.sel, hfind := h.hfind, hres := h.hres
      hret := h.hret, hdec := h.hdec, hsys := h.hsys, hk := h.hk, hT := h.hT, hRoot := h.hRoot
    }
  | .mixedStrictTransparent h =>
    .mixedStrictTransparent {
      prog := h.outerProg.prog, prep := h.prep, extName := h.outerProg.entry
      retained := h.outerProg.retained
      prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
      profile := h.profile, Pf := h.Pf, pre := h.pre, hP := h.hP, hpre := h.hpre
      vkBytes := h.vkBytes, key := h.key, sys := h.sys, T := h.T
      LO := h.LO, hsrc := h.hsrc, sel := h.sel, hfind := h.hfind, hres := h.hres
      hret := h.hret, hdec := h.hdec, hsys := h.hsys, hk := h.hk, hT := h.hT, hRoot := h.hRoot
    }
  | .singleZkPinnedVk h =>
    .singleZkPinnedVk {
      prog := h.outerProg.prog, prep := h.prep, extName := h.outerProg.entry
      retained := h.outerProg.retained
      prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
      profile := h.profile, vkBytes := h.vkBytes, claims := h.claims, proof := h.proof
      key := h.key, sys := h.sys, T := h.T
      LO := h.LO, hsrc := h.hsrc, sel := h.sel, hfind := h.hfind, hres := h.hres
      hret := h.hret, hacc := h.hacc, hk := h.hk, hdec := h.hdec, hsys := h.hsys
      hT := h.hT, hRoot := h.hRoot
    }
  | .mixedStrictZkPinnedVk h =>
    .mixedStrictZkPinnedVk {
      prog := h.outerProg.prog, prep := h.prep, extName := h.outerProg.entry
      retained := h.outerProg.retained
      prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
      profile := h.profile, vkBytes := h.vkBytes, claims := h.claims, proof := h.proof
      key := h.key, sys := h.sys, T := h.T
      LO := h.LO, hsrc := h.hsrc, sel := h.sel, hfind := h.hfind, hres := h.hres
      hret := h.hret, hacc := h.hacc, hk := h.hk, hdec := h.hdec, hsys := h.hsys
      hT := h.hT, hRoot := h.hRoot
    }

def isTransparent : ShippedNarrowHop → Bool
  | .singleTransparent _ | .mixedStrictTransparent _ => true
  | .singleZkPinnedVk _ | .mixedStrictZkPinnedVk _ => false

def vkBytes : ShippedNarrowHop → ByteArray
  | .singleTransparent h => h.vkBytes
  | .mixedStrictTransparent h => h.vkBytes
  | .singleZkPinnedVk h => h.vkBytes
  | .mixedStrictZkPinnedVk h => h.vkBytes

theorem toCompressWrapNarrowHop_isTransparent (h : ShippedNarrowHop) :
    h.toCompressWrapNarrowHop.isTransparent = h.isTransparent := by
  cases h <;> rfl

theorem toCompressWrapNarrowHop_vkBytes (h : ShippedNarrowHop) :
    h.toCompressWrapNarrowHop.vkBytes = h.vkBytes := by
  cases h <;> rfl

theorem toCompressWrapNarrowHop_isPinned (h : ShippedNarrowHop) :
    h.toCompressWrapNarrowHop.isPinned = false := by
  cases h <;> rfl

theorem toBound (h : ShippedNarrowHop) :
    Nonempty (CompressWrapNarrowHop.Bound h.toCompressWrapNarrowHop) :=
  h.toCompressWrapNarrowHop.toBound

def liftHops {k : ℕ} (hops : Fin k → ShippedNarrowHop) : Fin k → CompressWrapNarrowHop :=
  fun i => (hops i).toCompressWrapNarrowHop

end ShippedNarrowHop

/-- Concrete shipped (`CompressWrap` or `FixedHop`) **pinned multi-arity 1-shard intermediate hop**
(Option C `SingleCircuit`, `stage1Pinning = true`, `key.toPinnedSystem = some sys`,
`pre ∈ {.balanced, .ultraZk}` with `pre.pinned = true`, rejecting pinned `fast`).
Supports `Periodic.Compact` / `SingleCircuit.pack` unsegmented ROMs via CertiFRI's 1-shard pinned
multi-arity soundness (Finding 18B). -/
structure ShippedSinglePinnedHop where
  outerProg : ShippedOuterProgram
  prep : Aiur.Modules.Prepared outerProg.prog
  hm : outerProg.Matches prep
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
  LO : OuterTiling2SingleLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances
  hfind : prep.find? outerProg.entry = some sel
  hres : sel.resolved.name = outerProg.entry
  hret : tiling2RetainedOkB outerProg.retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

/-- Concrete shipped (`CompressWrap` or `FixedHop`) **pinned multi-arity 1-shard intermediate hop**
(Option B `MixedStrict`, `stage1Pinning = true`, `key.toPinnedSystem = some sys`,
`pre ∈ {.balanced, .ultraZk}` with `pre.pinned = true`). -/
structure ShippedMixedStrictPinnedHop where
  outerProg : ShippedOuterProgram
  prep : Aiur.Modules.Prepared outerProg.prog
  hm : outerProg.Matches prep
  balance : Bool
  Pf : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS1 : Pf.bounds.shards = 1
  hM0 : Pf.bounds.messages = 0
  hrej : Pf.rejectInactivePreprocessed = true
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  LO : OuterTiling2MixedLink sys T
  hsrc : LO.base.source = prep.environment.source
  sel : Aiur.Modules.Selection outerProg.prog prep.environment.assembly.instances
  hfind : prep.find? outerProg.entry = some sel
  hres : sel.resolved.name = outerProg.entry
  hret : tiling2RetainedOkB outerProg.retained LO.base = true
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : Pf.keyChecksPinnedImported pre vkBytes T balance true = true

/-- **Concrete shipped pinned intermediate hop (`ShippedPinnedHop`):**
Option C (`SingleCircuit`) or Option B (`MixedStrict`), always `stage1Pinning = true`,
`key.toPinnedSystem = some sys`, `pre ∈ {.balanced, .ultraZk}` (`Preset.pinned = true`),
1-shard multi-arity (`headers.len == 1`). -/
inductive ShippedPinnedHop where
  | singlePinned (h : ShippedSinglePinnedHop)
  | mixedStrictPinned (h : ShippedMixedStrictPinnedHop)

namespace ShippedPinnedHop

def vkBytes : ShippedPinnedHop → ByteArray
  | .singlePinned h => h.vkBytes
  | .mixedStrictPinned h => h.vkBytes

def toCompressWrapNarrowHop : ShippedPinnedHop → CompressWrapNarrowHop
  | .singlePinned h =>
    .singlePinnedMultiArity {
      prog := h.outerProg.prog, prep := h.prep, extName := h.outerProg.entry
      retained := h.outerProg.retained
      prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
      balance := h.balance, Pf := h.Pf, pre := h.pre, hpre := h.hpre, hS1 := h.hS1, hM0 := h.hM0
      vkBytes := h.vkBytes, key := h.key, sys := h.sys, T := h.T
      LO := h.LO, hsrc := h.hsrc, sel := h.sel, hfind := h.hfind, hres := h.hres
      hret := h.hret, hdec := h.hdec, hsys := h.hsys, hkc := h.hkc
    }
  | .mixedStrictPinned h =>
    .mixedStrictPinnedMultiArity {
      prog := h.outerProg.prog, prep := h.prep, extName := h.outerProg.entry
      retained := h.outerProg.retained
      prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
      balance := h.balance, Pf := h.Pf, pre := h.pre, hpre := h.hpre, hS1 := h.hS1, hM0 := h.hM0
      hrej := h.hrej
      vkBytes := h.vkBytes, key := h.key, sys := h.sys, T := h.T
      LO := h.LO, hsrc := h.hsrc, sel := h.sel, hfind := h.hfind, hres := h.hres
      hret := h.hret, hdec := h.hdec, hsys := h.hsys, hkc := h.hkc
    }

theorem toCompressWrapNarrowHop_isTransparent (h : ShippedPinnedHop) :
    h.toCompressWrapNarrowHop.isTransparent = true := by
  cases h <;> rfl

theorem toCompressWrapNarrowHop_isPinned (h : ShippedPinnedHop) :
    h.toCompressWrapNarrowHop.isPinned = true := by
  cases h <;> rfl

theorem toCompressWrapNarrowHop_vkBytes (h : ShippedPinnedHop) :
    h.toCompressWrapNarrowHop.vkBytes = h.vkBytes := by
  cases h <;> rfl

end ShippedPinnedHop

/-- **Production-faithful shipped multi-hop outer hop (`ShippedMultiHop`, Finding 18B):**
explicitly separates:
- `.pinnedIntermediate (h : ShippedPinnedHop)` (`stage1Pinning = true`, `key.toPinnedSystem = some sys`,
  `pre ∈ {.balanced, .ultraZk}`, 1-shard pinned multi-arity) for intermediate hops `0..m-1` verified
  in-circuit by `StarkVerifierOuterHop`;
- `.terminalUnpinned (h : ShippedNarrowHop)` (`stage1Pinning = false` transparent or pinned-VK
  `--stark-zk`) for the terminal hop `m` verified by the host `OuterCompact` / `OuterZkCompact`
  verifier. -/
inductive ShippedMultiHop where
  | pinnedIntermediate (h : ShippedPinnedHop)
  | terminalUnpinned (h : ShippedNarrowHop)

namespace ShippedMultiHop

def toCompressWrapNarrowHop : ShippedMultiHop → CompressWrapNarrowHop
  | .pinnedIntermediate h => h.toCompressWrapNarrowHop
  | .terminalUnpinned h => h.toCompressWrapNarrowHop

def vkBytes : ShippedMultiHop → ByteArray
  | .pinnedIntermediate h => h.vkBytes
  | .terminalUnpinned h => h.vkBytes

def isPinned : ShippedMultiHop → Bool
  | .pinnedIntermediate _ => true
  | .terminalUnpinned _ => false

def isTransparent : ShippedMultiHop → Bool
  | .pinnedIntermediate _ => true
  | .terminalUnpinned h => h.isTransparent

theorem toCompressWrapNarrowHop_isTransparent (h : ShippedMultiHop) :
    h.toCompressWrapNarrowHop.isTransparent = h.isTransparent := by
  cases h with
  | pinnedIntermediate p => exact p.toCompressWrapNarrowHop_isTransparent
  | terminalUnpinned u => exact u.toCompressWrapNarrowHop_isTransparent

theorem toCompressWrapNarrowHop_isPinned (h : ShippedMultiHop) :
    h.toCompressWrapNarrowHop.isPinned = h.isPinned := by
  cases h with
  | pinnedIntermediate p => exact p.toCompressWrapNarrowHop_isPinned
  | terminalUnpinned u => exact u.toCompressWrapNarrowHop_isPinned

theorem toCompressWrapNarrowHop_vkBytes (h : ShippedMultiHop) :
    h.toCompressWrapNarrowHop.vkBytes = h.vkBytes := by
  cases h with
  | pinnedIntermediate p => exact p.toCompressWrapNarrowHop_vkBytes
  | terminalUnpinned u => exact u.toCompressWrapNarrowHop_vkBytes

theorem toBound (h : ShippedMultiHop) :
    Nonempty (CompressWrapNarrowHop.Bound h.toCompressWrapNarrowHop) :=
  h.toCompressWrapNarrowHop.toBound

def liftHops {k : ℕ} (hops : Fin k → ShippedMultiHop) : Fin k → CompressWrapNarrowHop :=
  fun i => (hops i).toCompressWrapNarrowHop

end ShippedMultiHop

end ShippedProviders

/-! ## Section 2: Live `outerClaimOkTiling2Checked` Bridges (`single` & `zk`), Multi-Hop Unchaining & Single-Event E2E Composition -/

section LiveOuterClaimBridges

/-- Packed `"ix/compress-wrap/v1\0"` statement-root digest for a 32-byte VK digest `vkDig` and
a 32-byte claims digest `stmtHash`. -/
def compressWrapStmtDigestOfHash (vkDig stmtHash : ByteArray) : Digest8 :=
  packDigest8V05 (_root_.AddressV05.blake3Pure
    (compressWrapStatementDomain ++ vkDig ++ stmtHash))

/-- When `stmtHash = Cryptix.CertiFRI.P3.blake3 cb`, `compressWrapStmtDigestOfHash` equals
`compressWrapStmtDigest`. -/
theorem compressWrapStmtDigestOfHash_blake3 (vkDig cb : ByteArray) :
    compressWrapStmtDigestOfHash vkDig (Cryptix.CertiFRI.P3.blake3 cb) =
      compressWrapStmtDigest vkDig cb := by
  unfold compressWrapStmtDigestOfHash compressWrapStmtDigest
  rw [certifri_blake3_eq_address_blake3Pure]

/-- **Live transparent `outerClaimOkTiling2Checked` → `CompressWrapMirrorLenient` bridge:**
connects Root Track A's `batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single`
directly to `OuterTiling2CompressWrapMirrorLenientHolds`, proving `HopChainValid` and discharging
`CompressWrapMirrorLenient` with ZERO external `batchClaimsFp = requestClaimRows` hypothesis. -/
theorem outerClaimOkTiling2Checked_single_to_compressWrapMirrorLenient
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
    {extName : String} {base : Tiling2ExportBase}
    {R : Tiling2RootSpec base}
    {spec : Tiling2ClaimSpec} {hopPins : List OuterHopPin}
    {claimsBytes compactBytes innerVk stmt : ByteArray}
    (hdecK : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec true hopPins claimsBytes innerVk stmt = true)
    (hmatch : Tiling2ClaimSpecMatches base.S base.idOf R.root.channel 16 spec)
    (hRname : R.name = extName)
    (hMir : OuterTiling2CompressWrapMirrorLenientHolds extName base
      (compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes).preamble) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧ (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    ∃ effVk effStmt,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      (R.root.args.flatMap WireValue.words ++ R.root.result.words =
          (compressWrapStatementArgs effVk effStmt).map (Nat.cast : Nat → Fp) →
        R.args =
          [IxVM.Refinement.digest8Value zeroDigest8,
           IxVM.Refinement.digest8Value (compressWrapStmtDigestOfHash effVk effStmt)] →
        CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigestOfHash effVk effStmt)) := by
  obtain ⟨hvk, hst, hpins, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
    batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single
      hdecK hacc hclaim hmatch
  simp only [↓reduceIte] at hargsEq
  subst hargsEq
  refine ⟨hvk, hst, hpins, effVk, effStmt, hchain, fun hpay hRargs => ?_⟩
  exact hMir zeroDigest8 (compressWrapStmtDigestOfHash effVk effStmt) R hRname hRargs (hclaims hpay)

/-- **Live hiding (`--stark-zk`) `outerClaimOkTiling2Checked` → `CompressWrapMirrorLenient` bridge:**
connects Root Track A's `batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk`
directly to `OuterTiling2CompressWrapMirrorLenientHolds`, proving `HopChainValid` and discharging
`CompressWrapMirrorLenient` with ZERO external `batchClaimsFp = requestClaimRows` hypothesis. -/
theorem outerClaimOkTiling2Checked_zk_to_compressWrapMirrorLenient
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : ZkKey} {d : Digest}
    {extName : String} {base : Tiling2ExportBase}
    {R : Tiling2RootSpec base}
    {spec : Tiling2ClaimSpec} {hopPins : List OuterHopPin}
    {claimsBytes compactBytes innerVk stmt : ByteArray}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
    (hml : k.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k default).check = true)
    (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec true hopPins claimsBytes innerVk stmt = true)
    (hmatch : Tiling2ClaimSpecMatches base.S base.idOf R.root.channel 16 spec)
    (hRname : R.name = extName)
    (hMir : OuterTiling2CompressWrapMirrorLenientHolds extName base
      (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape claimsBytes compactBytes).preamble) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧ (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    ∃ effVk effStmt,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      (R.root.args.flatMap WireValue.words ++ R.root.result.words =
          (compressWrapStatementArgs effVk effStmt).map (Nat.cast : Nat → Fp) →
        R.args =
          [IxVM.Refinement.digest8Value zeroDigest8,
           IxVM.Refinement.digest8Value (compressWrapStmtDigestOfHash effVk effStmt)] →
        CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigestOfHash effVk effStmt)) := by
  obtain ⟨hvk, hst, hpins, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
    batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk
      hw hrw hml hck hacc hclaim hmatch
  simp only [↓reduceIte] at hargsEq
  subst hargsEq
  refine ⟨hvk, hst, hpins, effVk, effStmt, hchain, fun hpay hRargs => ?_⟩
  exact hMir zeroDigest8 (compressWrapStmtDigestOfHash effVk effStmt) R hRname hRargs (hclaims hpay)

/-- **Live transparent `outerClaimOkTiling2Checked` → `CompressWrapMirrorLenient` specialized to
an `(m + 1)`-hop `OuterHopPin` chain**: pins `(effVk, effStmt) = (vkDig (Fin.last m), blake3 (cb (Fin.last m)))`
deterministically via `chainHopStatementsChecked_eq_some_iff` + `chainHopStatementsChecked_ofFn_eq`. -/
theorem shipped_outerClaimOkTiling2Checked_single_ofFn_to_compressWrapMirrorLenient
    {m : ℕ} (pins : Fin m → OuterHopPin) (vkDig cb : Fin (m + 1) → ByteArray)
    (hvkStep : ∀ i : Fin m, vkDig i.succ = (pins i).vkDigest)
    (hcbStep : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ))
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
    {extName : String} {base : Tiling2ExportBase}
    (R : Tiling2RootSpec base)
    {spec : Tiling2ClaimSpec} {claimsBytes compactBytes : ByteArray}
    (hdecK : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
    (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec true (List.ofFn pins) claimsBytes
      (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) = true)
    (hmatch : Tiling2ClaimSpecMatches base.S base.idOf R.root.channel 16 spec)
    (hRname : R.name = extName)
    (hpay : R.root.args.flatMap WireValue.words ++ R.root.result.words =
      (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))).map
        (Nat.cast : Nat → Fp))
    (hRargs : R.args =
      [IxVM.Refinement.digest8Value zeroDigest8,
       IxVM.Refinement.digest8Value (compressWrapStmtDigest (vkDig (Fin.last m)) (cb (Fin.last m)))])
    (hMir : OuterTiling2CompressWrapMirrorLenientHolds extName base
      (compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes).preamble) :
    HopChainValid (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))
      (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
    batchClaimsFp (compactSingleOf (keyWith k default).compactShape claimsBytes compactBytes).preamble =
      requestClaimRows base.S base.idOf R.root ∧
    CompressWrapMirrorLenient zeroDigest8
      (compressWrapStmtDigest (vkDig (Fin.last m)) (cb (Fin.last m))) := by
  obtain ⟨-, -, -, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
    batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single
      hdecK hacc hclaim hmatch
  have hdet := ((chainHopStatementsChecked_eq_some_iff (List.ofFn pins)
    (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) effVk effStmt).mpr hchain).symm.trans
    (chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdet)
  simp only [↓reduceIte] at hargsEq
  subst hargsEq
  have hcr := hclaims hpay
  exact ⟨hchain, hcr, hMir zeroDigest8 _ R hRname hRargs hcr⟩

/-- **Live hiding (`--stark-zk`) `outerClaimOkTiling2Checked` → `CompressWrapMirrorLenient`
specialized to an `(m + 1)`-hop `OuterHopPin` chain.** -/
theorem shipped_outerClaimOkTiling2Checked_zk_ofFn_to_compressWrapMirrorLenient
    {m : ℕ} (pins : Fin m → OuterHopPin) (vkDig cb : Fin (m + 1) → ByteArray)
    (hvkStep : ∀ i : Fin m, vkDig i.succ = (pins i).vkDigest)
    (hcbStep : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ))
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : ZkKey} {d : Digest}
    {extName : String} {base : Tiling2ExportBase}
    (R : Tiling2RootSpec base)
    {spec : Tiling2ClaimSpec} {claimsBytes compactBytes : ByteArray}
    (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
    (hml : k.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k default).check = true)
    (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k d)) claimsBytes compactBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec true (List.ofFn pins) claimsBytes
      (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) = true)
    (hmatch : Tiling2ClaimSpecMatches base.S base.idOf R.root.channel 16 spec)
    (hRname : R.name = extName)
    (hpay : R.root.args.flatMap WireValue.words ++ R.root.result.words =
      (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))).map
        (Nat.cast : Nat → Fp))
    (hRargs : R.args =
      [IxVM.Refinement.digest8Value zeroDigest8,
       IxVM.Refinement.digest8Value (compressWrapStmtDigest (vkDig (Fin.last m)) (cb (Fin.last m)))])
    (hMir : OuterTiling2CompressWrapMirrorLenientHolds extName base
      (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape claimsBytes compactBytes).preamble) :
    HopChainValid (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))
      (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
    batchClaimsFp (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape claimsBytes compactBytes).preamble =
      requestClaimRows base.S base.idOf R.root ∧
    CompressWrapMirrorLenient zeroDigest8
      (compressWrapStmtDigest (vkDig (Fin.last m)) (cb (Fin.last m))) := by
  obtain ⟨-, -, -, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
    batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk
      hw hrw hml hck hacc hclaim hmatch
  have hdet := ((chainHopStatementsChecked_eq_some_iff (List.ofFn pins)
    (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) effVk effStmt).mpr hchain).symm.trans
    (chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdet)
  simp only [↓reduceIte] at hargsEq
  subst hargsEq
  have hcr := hclaims hpay
  exact ⟨hchain, hcr, hMir zeroDigest8 _ R hRname hRargs hcr⟩

/-- **Pinned intermediate-hop end-to-end claim bridge (`outerClaimOkTiling2Checked` →
`requestClaimRows`, Finding 18B):** connects `outerClaimOkTiling2Checked = true`, accepting
CertiFRI 1-shard pinned multi-arity `Profile.verifyBytesPinnedOf`, and static
`Tiling2ClaimSpecMatches` directly to `HopChainValid` and
`batchClaimsFp (pinnedBatchOf proofBytes).batch.preamble = requestClaimRows S idOf root`. -/
private theorem foldl_append_claims_toList
    (hs : List (ShardHeader Goldilocks Digest)) (init : Array (Array Goldilocks)) :
    (hs.foldl (fun acc h => acc ++ h.claims) init).toList =
      init.toList ++ hs.flatMap (fun h => h.claims.toList) := by
  induction hs generalizing init with
  | nil => simp
  | cons h tl ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, Array.toList_append, List.append_assoc]

theorem batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_pinned
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
    {S : Aiur.Tiling.Periodic.Sharded Fp} {idOf : String → Nat} {root : Aiur.Circuit.Message Fp}
    {spec : Tiling2ClaimSpec} {statementRoot : Bool} {hopPins : List OuterHopPin}
    {claimsBytes proofBytes innerVk stmt : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k d)) claimsBytes
      (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) proofBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec statementRoot hopPins claimsBytes innerVk stmt = true)
    (hmatch : Tiling2ClaimSpecMatches S idOf root.channel 16 spec) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧
    (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    (hopPins ≠ [] → statementRoot = true) ∧
    ∃ effVk effStmt expectedArgs,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      expectedArgs = (if statementRoot then compressWrapStatementArgs effVk effStmt
        else digestWords effVk ++ digestWords effStmt) ∧
      expectedArgs.length = 16 ∧
      (∀ w ∈ expectedArgs, w < Goldilocks.order) ∧
      (root.args.flatMap WireValue.words ++ root.result.words = expectedArgs.map (Nat.cast : Nat → Fp) →
        batchClaimsFp (pinnedBatchOf proofBytes).batch.preamble =
          requestClaimRows S idOf root) := by
  obtain ⟨hvk, hst, hpins, hmulti, effVk, effStmt, expectedArgs, expectedRows, decoded,
    hchain, hargsEq, hlen, hlt, henc, hdecC, hrowsEq⟩ := outerClaimOkTiling2Checked_spec hclaim
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hdecC', -, hdecP, -, -, hclEq, -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecC] at hdecC'
  cases hdecC'
  refine ⟨hvk, hst, hpins, hmulti, effVk, effStmt, expectedArgs, hchain, hargsEq, hlen, hlt,
    fun hpayload => ?_⟩
  have hpb : pinnedBatchOf proofBytes = pb := by
    simp [pinnedBatchOf, hdecP]
  have hclaimsEq : batchClaimsFp (pinnedBatchOf proofBytes).batch.preamble =
      decoded.toList.map fun r => r.toList.map Goldilocks.toZMod := by
    rw [hpb, ← hclEq]
    unfold batchClaimsFp batchClaims
    rw [← Array.foldl_toList, foldl_append_claims_toList]
    simp only [List.nil_append, List.map_flatMap]
    rfl
  have htoZMod : decoded.toList.map (fun r => r.toList.map Goldilocks.toZMod) =
      expectedRows.toList.map (fun r => r.toList.map (Nat.cast : Nat → Fp)) := by
    rw [← hrowsEq]
    simp only [Array.toList_map, List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply, Array.toList_map, List.map_map]
    rfl
  rw [hclaimsEq, htoZMod]
  exact tiling2EncodeClaims_eq_requestClaimRows henc (hlen ▸ hmatch) hpayload

/-- **Live pinned intermediate `outerClaimOkTiling2Checked` → `CompressWrapMirrorLenient` bridge
(Finding 18B).** -/
theorem outerClaimOkTiling2Checked_pinned_to_compressWrapMirrorLenient
    {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
    {extName : String} {base : Tiling2ExportBase}
    {R : Tiling2RootSpec base}
    {spec : Tiling2ClaimSpec} {hopPins : List OuterHopPin}
    {claimsBytes proofBytes innerVk stmt : ByteArray}
    (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k d)) claimsBytes
      (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) proofBytes = true)
    (hclaim : outerClaimOkTiling2Checked spec true hopPins claimsBytes innerVk stmt = true)
    (hmatch : Tiling2ClaimSpecMatches base.S base.idOf R.root.channel 16 spec)
    (hRname : R.name = extName)
    (hMir : OuterTiling2CompressWrapMirrorLenientHolds extName base
      (pinnedBatchOf proofBytes).batch.preamble) :
    innerVk.size = 32 ∧ stmt.size = 32 ∧ (∀ p ∈ hopPins, p.vkDigest.size = 32) ∧
    ∃ effVk effStmt,
      HopChainValid hopPins innerVk stmt effVk effStmt ∧
      (R.root.args.flatMap WireValue.words ++ R.root.result.words =
          (compressWrapStatementArgs effVk effStmt).map (Nat.cast : Nat → Fp) →
        R.args =
          [IxVM.Refinement.digest8Value zeroDigest8,
           IxVM.Refinement.digest8Value (compressWrapStmtDigestOfHash effVk effStmt)] →
        CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigestOfHash effVk effStmt)) := by
  obtain ⟨hvk, hst, hpins, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
    batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_pinned hacc hclaim hmatch
  simp only [↓reduceIte] at hargsEq
  subst hargsEq
  refine ⟨hvk, hst, hpins, effVk, effStmt, hchain, fun hpay hRargs => ?_⟩
  exact hMir zeroDigest8 (compressWrapStmtDigestOfHash effVk effStmt) R hRname hRargs (hclaims hpay)

/-- **Live per-hop `outerClaimOkTiling2Checked` + verifier witness (`single`, `zk`, or `pinned`)**
for a concrete `ShippedMultiHop`, discharging `batchClaimsFp (h.toCompressWrapNarrowHop.preambleOf cp) =
requestClaimRows h.toCompressWrapNarrowHop.base.S h.toCompressWrapNarrowHop.base.idOf R.root`
directly from Root Track A's checked claim validators (Finding 18B). -/
inductive ShippedHopOuterClaimWitness (h : ShippedMultiHop) (cp : ByteArray × ByteArray)
    (R : Tiling2RootSpec h.toCompressWrapNarrowHop.base) (targetVk targetCb : ByteArray) : Prop where
  | single
      {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
      {spec : Tiling2ClaimSpec}
      (hpreEq : h.toCompressWrapNarrowHop.preambleOf cp =
        (compactSingleOf (keyWith k default).compactShape cp.1 cp.2).preamble)
      (hdecK : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
      (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) cp.1 cp.2 = true)
      (hclaim : outerClaimOkTiling2Checked spec true [] cp.1
        targetVk (Cryptix.CertiFRI.P3.blake3 targetCb) = true)
      (hmatch : Tiling2ClaimSpecMatches h.toCompressWrapNarrowHop.base.S
        h.toCompressWrapNarrowHop.base.idOf R.root.channel 16 spec)
      (hpay : R.root.args.flatMap WireValue.words ++ R.root.result.words =
        (compressWrapStatementArgs targetVk (Cryptix.CertiFRI.P3.blake3 targetCb)).map
          (Nat.cast : Nat → Fp))
  | zk
      {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : ZkKey} {d : Digest}
      {spec : Tiling2ClaimSpec}
      (hpreEq : h.toCompressWrapNarrowHop.preambleOf cp =
        (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape cp.1 cp.2).preamble)
      (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
      (hml : k.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k default).check = true)
      (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k d)) cp.1 cp.2 = true)
      (hclaim : outerClaimOkTiling2Checked spec true [] cp.1
        targetVk (Cryptix.CertiFRI.P3.blake3 targetCb) = true)
      (hmatch : Tiling2ClaimSpecMatches h.toCompressWrapNarrowHop.base.S
        h.toCompressWrapNarrowHop.base.idOf R.root.channel 16 spec)
      (hpay : R.root.args.flatMap WireValue.words ++ R.root.result.words =
        (compressWrapStatementArgs targetVk (Cryptix.CertiFRI.P3.blake3 targetCb)).map
          (Nat.cast : Nat → Fp))
  | pinned
      {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
      {spec : Tiling2ClaimSpec}
      (hpreEq : h.toCompressWrapNarrowHop.preambleOf cp =
        (pinnedBatchOf cp.2).batch.preamble)
      (hacc : P.verifyBytesPinnedOf G (encodeKey (keyWith k d)) cp.1
        (Cryptix.CertiFRI.P3.Wire.encodeMessages #[]) cp.2 = true)
      (hclaim : outerClaimOkTiling2Checked spec true [] cp.1
        targetVk (Cryptix.CertiFRI.P3.blake3 targetCb) = true)
      (hmatch : Tiling2ClaimSpecMatches h.toCompressWrapNarrowHop.base.S
        h.toCompressWrapNarrowHop.base.idOf R.root.channel 16 spec)
      (hpay : R.root.args.flatMap WireValue.words ++ R.root.result.words =
        (compressWrapStatementArgs targetVk (Cryptix.CertiFRI.P3.blake3 targetCb)).map
          (Nat.cast : Nat → Fp))

/-- Every `ShippedHopOuterClaimWitness` constructively discharges
`batchClaimsFp (h.toCompressWrapNarrowHop.preambleOf cp) = requestClaimRows ... R.root`. -/
theorem ShippedHopOuterClaimWitness.batchClaimsFp_eq_requestClaimRows
    {h : ShippedMultiHop} {cp : ByteArray × ByteArray}
    {R : Tiling2RootSpec h.toCompressWrapNarrowHop.base} {targetVk targetCb : ByteArray}
    (w : ShippedHopOuterClaimWitness h cp R targetVk targetCb) :
    batchClaimsFp (h.toCompressWrapNarrowHop.preambleOf cp) =
      requestClaimRows h.toCompressWrapNarrowHop.base.S
        h.toCompressWrapNarrowHop.base.idOf R.root := by
  cases w with
  | single hpreEq hdecK hacc hclaim hmatch hpay =>
    obtain ⟨-, -, -, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
      batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single
        hdecK hacc hclaim hmatch
    cases hchain
    simp only [↓reduceIte] at hargsEq
    subst hargsEq
    rw [hpreEq]
    exact hclaims hpay
  | zk hpreEq hw hrw hml hck hacc hclaim hmatch hpay =>
    obtain ⟨-, -, -, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
      batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk
        hw hrw hml hck hacc hclaim hmatch
    cases hchain
    simp only [↓reduceIte] at hargsEq
    subst hargsEq
    rw [hpreEq]
    exact hclaims hpay
  | pinned hpreEq hacc hclaim hmatch hpay =>
    obtain ⟨-, -, -, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
      batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_pinned hacc hclaim hmatch
    cases hchain
    simp only [↓reduceIte] at hargsEq
    subst hargsEq
    rw [hpreEq]
    exact hclaims hpay

/-- Bundled live per-hop `outerClaimOkTiling2Checked_{pinned,single,zk}` + `OuterHopPin` chaining
+ **production pinned-intermediate / terminal-unpinned discipline** + **explicit `AddressV05.blake3Pure`
hop VK-hash binding (`(_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ`)**
across all `m + 1` shipped hops (Finding 18B). -/
def ShippedLiveOuterClaimHolds {m : ℕ}
    (hops : Fin (m + 1) → ShippedMultiHop)
    (cps : Fin (m + 1) → ByteArray × ByteArray)
    (pins : Fin m → OuterHopPin)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base) : Prop :=
  (∀ i : Fin m, (hops i.castSucc).isPinned = true) ∧
  (hops (Fin.last m)).isPinned = false ∧
  (∀ i : Fin m, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
  (vkDig 0).size = 32 ∧
  (∀ i : Fin m, (pins i).vkDigest.size = 32) ∧
  (∀ i : Fin m, vkDig i.succ = (pins i).vkDigest) ∧
  (∀ i : Fin m,
    outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
      some (cb i.succ)) ∧
  (∀ i : Fin (m + 1), (cb i).size < 2 ^ 35) ∧
  (∀ i : Fin (m + 1), (R i).name = (hops i).toCompressWrapNarrowHop.extName) ∧
  (∀ i : Fin (m + 1), (R i).args =
    [IxVM.Refinement.digest8Value zeroDigest8,
     IxVM.Refinement.digest8Value (compressWrapStmtDigest (vkDig i) (cb i))]) ∧
  (∀ i : Fin (m + 1),
    ShippedHopOuterClaimWitness (hops i) (cps i) (R i) (vkDig i) (cb i))

/-- Complete multi-hop unchaining conclusion (Finding 18B): production pinned intermediate prefix +
terminal unpinned/ZK hop + explicit `AddressV05.blake3Pure (hops i.castSucc).vkBytes = vkDig i.succ`
VK-hash binding + `HopChainValid` + `chainHopStatementsChecked` + `tiling2ExpectedArgs true` +
concrete per-hop `verifyMultiStarkProofPureF = 1` witness bytes with exact BLAKE3 digests down to
`(vkDig 0, cb 0)` (up to a target-scoped 256-bit BLAKE3 second-preimage collision
`CompressWrapStatementSecondPreimage (vkDig i) (cb i)`). -/
def ShippedLiveOuterClaimUnchained {m : ℕ}
    (hops : Fin (m + 1) → ShippedMultiHop)
    (pins : Fin m → OuterHopPin)
    (vkDig cb : Fin (m + 1) → ByteArray) : Prop :=
  (∀ i : Fin m, (hops i.castSucc).isPinned = true) ∧
  (hops (Fin.last m)).isPinned = false ∧
  (∀ i : Fin m, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
  HopChainValid (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))
    (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
  chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
    some (vkDig (Fin.last m), Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
  tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
    some (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))) ∧
  ((∀ i : Fin (m + 1),
    ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      kb.size < 2 ^ 64 ∧
      (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
      digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
      digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes kb.data.toList)
        (WireBridge.ofBytes (cb i).data.toList)
        (WireBridge.ofBytes pb.data.toList) = 1) ∨
  (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)))

/-- **Complete live `outerClaimOkTiling2Checked` → shipped multi-hop unchaining soundness
(Finding 18B: pinned intermediate hops `0..m-1` + terminal unpinned/ZK hop `m` + explicit
`AddressV05.blake3Pure` VK-hash chaining).** -/
theorem shipped_outerClaimOkTiling2Checked_multihop_chain_sound {m : ℕ}
    (hops : Fin (m + 1) → ShippedMultiHop)
    (cps : Fin (m + 1) → ByteArray × ByteArray)
    (hChain : CompressWrapMultiHopMirrorHolds
      (fun i => (hops i).toCompressWrapNarrowHop.extName)
      (fun i => (hops i).toCompressWrapNarrowHop.base)
      (fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)))
    (pins : Fin m → OuterHopPin)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (R : (i : Fin (m + 1)) → Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base)
    (hLive : ShippedLiveOuterClaimHolds hops cps pins vkDig cb R) :
    ShippedLiveOuterClaimUnchained hops pins vkDig cb := by
  obtain ⟨hPinPre, hLastUnp, hVkBind, hvk0, hpinSizes, hvkStep, hcbStep, hcbSize,
    hRname, hRargs, hwit⟩ := hLive
  obtain ⟨hchk, hexp, hlen⟩ := compressWrapMultiHopMirror_chain_of_hopPins hChain pins vkDig cb
    hvk0 hpinSizes hvkStep hcbStep hcbSize R hRname hRargs
    (fun i => (hwit i).batchClaimsFp_eq_requestClaimRows)
  exact ⟨hPinPre, hLastUnp, hVkBind,
    (chainHopStatementsChecked_eq_some_iff _ _ _ _ _).mp hchk, hchk, hexp, hlen⟩

/-- **Innermost-root extraction directly from a live `outerClaimOkTiling2Checked` witness at hop `0`.** -/
theorem shipped_outerClaimOkTiling2Checked_multihop_innerRoot {m : ℕ}
    (hops : Fin (m + 1) → ShippedMultiHop)
    (cps : Fin (m + 1) → ByteArray × ByteArray)
    (hChain : CompressWrapMultiHopMirrorHolds
      (fun i => (hops i).toCompressWrapNarrowHop.extName)
      (fun i => (hops i).toCompressWrapNarrowHop.base)
      (fun i => (hops i).toCompressWrapNarrowHop.preambleOf (cps i)))
    {innerVk innerClaims : ByteArray}
    (R₀ : Tiling2RootSpec (hops 0).toCompressWrapNarrowHop.base)
    (hRname : R₀.name = (hops 0).toCompressWrapNarrowHop.extName)
    (hRargs : R₀.args =
      [IxVM.Refinement.digest8Value zeroDigest8,
       IxVM.Refinement.digest8Value (compressWrapStmtDigest innerVk innerClaims)])
    (hwit₀ : ShippedHopOuterClaimWitness (hops 0) (cps 0) R₀ innerVk innerClaims) :
    CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigest innerVk innerClaims) :=
  compressWrapMultiHopMirror_chain_innerRoot (Nat.succ_pos m) hChain R₀ hRname hRargs
    hwit₀.batchClaimsFp_eq_requestClaimRows

/-- **Single-Event 3-Stage Live-`outerClaimOkTiling2Checked` + Shipped Multi-Hop Outer + `VSet.{u}`
Soundness Lifter (Finding 18B):** composes ANY `CompressWrapMultiHopHeterogeneousPcdConclusion` over
`ShippedMultiHop.liftHops hops` (pinned intermediate hops `0..m-1` + terminal unpinned/ZK hop `m` +
explicit `AddressV05.blake3Pure` VK-hash chaining) with `shipped_outerClaimOkTiling2Checked_multihop_chain_sound`
inside ONE joint-experiment probability event via `prob_mono`. -/
theorem shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hConc : CompressWrapMultiHopHeterogeneousPcdConclusion (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).toCompressWrapNarrowHop.AttO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).toCompressWrapNarrowHop.setupQueries ∧
        (specs i).queryBoundVerifyO = (hops i).toCompressWrapNarrowHop.verifyQueries ∧
        (specs i).OuterStmt = fun _ cp =>
          OuterTiling2CompressWrapMirrorLenientHolds
            (hops i).toCompressWrapNarrowHop.extName (hops i).toCompressWrapNarrowHop.base
            ((hops i).toCompressWrapNarrowHop.preambleOf cp)) ∧
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (AggrRel preparedA argsOf execChildren) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
          (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost outerHopLoad WO) →
          ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) ×
              (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
          Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
            (multiHopInnerAdv specs adv hopOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (pins : (Digest × Digest) × A → Fin m → OuterHopPin)
            (vkDig cb : (Digest × Digest) × A → Fin (m + 1) → ByteArray)
            (rootSpec : (Digest × Digest) × A →
              (i : Fin (m + 1)) → Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base)
            (d : ℕ),
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := ∑ i : Fin (m + 1), (hops i).toCompressWrapNarrowHop.setupQueries
          let NVO := ∑ i : Fin (m + 1), (hops i).toCompressWrapNarrowHop.verifyQueries
          let Q_in := NTO + Q + NVO
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workHop : Fin (m + 1) → ℝ := fun j =>
            (((NTO + NS + Q) + (hops j).toCompressWrapNarrowHop.verifyQueries +
              (if (hops j).toCompressWrapNarrowHop.isTransparent then
                (NS + ∑ i : Fin m, (hops (j.succAbove i)).toCompressWrapNarrowHop.setupQueries) * 2 + WO
              else 0) : ℕ) : ℝ)
          let workO : ℝ := ∑ j : Fin (m + 1), workHop j
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrRel preparedA argsOf execChildren n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                let x := (out.1.1, out.1.2.1.2)
                (∀ i : Fin (m + 1),
                  (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i x) l) ∧
                out.2 = true ∧
                ShippedLiveOuterClaimHolds hops (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
                (¬ ShippedLiveOuterClaimUnchained hops (pins x) (vkDig x) (cb x) ∨
                  InnerFails ch (rootI out.1) d l))
              (multiHopJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specs adv hopOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨specs, vA, hvA, vV, hvV, hSpecs, hBody⟩ := hConc
  refine ⟨specs, vA, hvA, vV, hvV, hSpecs,
    fun preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO
        hopOut rootI hClass WI hWI pins vkDig cb rootSpec d => ?_⟩
  obtain ⟨Valid, ch, hValid, hChGood, hChVm, hp1, hp2, hp3⟩ :=
    hBody preparedA argsOf execChildren children calls Class κ hCK A adv Q WO hQ hWO
      hopOut rootI hClass WI hWI d
  have hMono :
      prob (fun out l =>
          let x := (out.1.1, out.1.2.1.2)
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i x) l) ∧
          out.2 = true ∧
          ShippedLiveOuterClaimHolds hops (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
          (¬ ShippedLiveOuterClaimUnchained hops (pins x) (vkDig x) (cb x) ∨
            InnerFails ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ CompressWrapMultiHopMirrorHolds
              (fun i => (ShippedMultiHop.liftHops hops i).extName)
              (fun i => (ShippedMultiHop.liftHops hops i).base)
              (fun i => (ShippedMultiHop.liftHops hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            InnerFails ch (rootI out.1) d l))
        (multiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specs adv hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] :=
    prob_mono
      (fun out l ⟨hAcc, hOkI, hLive, hBad⟩ =>
        ⟨hAcc, hOkI, hBad.imp_left fun hNotUnchained hMir =>
          hNotUnchained (shipped_outerClaimOkTiling2Checked_multihop_chain_sound hops _ hMir _ _ _ _ hLive)⟩)
      _ _
  exact ⟨Valid, ch, hValid, hChGood, hChVm, hMono.trans hp1, hMono.trans hp2, hMono.trans hp3⟩

/-- **Single-Event 4-Stage Live-`outerClaimOkTiling2Checked` + Frontend + Shipped Multi-Hop Outer +
`VSet.{u}` Soundness Lifter (Finding 18B):** 4-stage counterpart of
`shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion`. -/
theorem shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop}
    (hConc : CompressWrapFourStageMultiHopHeterogeneousPcdConclusion
      rowCapF entryIdxF keyF sysF TF (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails) :
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).toCompressWrapNarrowHop.AttO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).toCompressWrapNarrowHop.setupQueries ∧
        (specs i).queryBoundVerifyO = (hops i).toCompressWrapNarrowHop.verifyQueries ∧
        (specs i).OuterStmt = fun _ cp =>
          OuterTiling2CompressWrapMirrorLenientHolds
            (hops i).toCompressWrapNarrowHop.extName (hops i).toCompressWrapNarrowHop.base
            ((hops i).toCompressWrapNarrowHop.preambleOf cp)) ∧
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (AggrRel preparedA argsOf execChildren) κ →
        ∀ (A : Type)
          (adv : ((Digest × Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost outerHopLoad WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) ×
              (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → ByteNode),
          Class (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
            (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specs adv outF hopOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (pins : (Digest × Digest) × A → Fin m → OuterHopPin)
            (vkDig cb : (Digest × Digest) × A → Fin (m + 1) → ByteArray)
            (rootSpec : (Digest × Digest) × A →
              (i : Fin (m + 1)) → Tiling2RootSpec (hops i).toCompressWrapNarrowHop.base)
            (d : ℕ),
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NDF := NTF + NF
          let NTO := ∑ i : Fin (m + 1), (hops i).toCompressWrapNarrowHop.setupQueries
          let NVO := ∑ i : Fin (m + 1), (hops i).toCompressWrapNarrowHop.verifyQueries
          let Q_in := NTF + NTO + Q + NDF + NVO
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + NDF + NVO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + NDF + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workHop : Fin (m + 1) → ℝ := fun j =>
            (((NTO + NS + NTF + Q + NDF) + (hops j).toCompressWrapNarrowHop.verifyQueries +
              (if (hops j).toCompressWrapNarrowHop.isTransparent then
                (NS + NTF + (∑ i : Fin m, (hops (j.succAbove i)).toCompressWrapNarrowHop.setupQueries) + NDF) * 2 + WO
              else 0) : ℕ) : ℝ)
          let workO : ℝ := ∑ j : Fin (m + 1), workHop j
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrRel preparedA argsOf execChildren n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                let x := (out.1.1, out.1.2.1.2)
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF x) ∧
                (∀ i : Fin (m + 1),
                  (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i x) l) ∧
                out.2 = true ∧
                ShippedLiveOuterClaimHolds hops (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
                (¬ ShippedLiveOuterClaimUnchained hops (pins x) (vkDig x) (cb x) ∨
                  (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF x).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  JointFails (outF x).1 ch (rootI out.1) d l))
              (frontendMultiHopJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specs adv outF hopOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨verifyMF, hvF, specs, vA, hvA, vV, hvV, hSpecs, hBody⟩ := hConc
  refine ⟨verifyMF, hvF, specs, vA, hvA, vV, hvV, hSpecs,
    fun preparedA argsOf execChildren children calls Class κ hCK A adv Q WF WO hQ hWF hWO
        outF hopOut rootI hClass WI hWI pins vkDig cb rootSpec d => ?_⟩
  obtain ⟨Valid, ch, hValid, hChGood, hChVm, hp1, hp2, hp3⟩ :=
    hBody preparedA argsOf execChildren children calls Class κ hCK A adv Q WF WO hQ hWF hWO
      outF hopOut rootI hClass WI hWI d
  have hMono :
      prob (fun out l =>
          let x := (out.1.1, out.1.2.1.2)
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF x) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i x) l) ∧
          out.2 = true ∧
          ShippedLiveOuterClaimHolds hops (fun i => hopOut i x) (pins x) (vkDig x) (cb x) (rootSpec x) ∧
          (¬ ShippedLiveOuterClaimUnchained hops (pins x) (vkDig x) (cb x) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF x).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            JointFails (outF x).1 ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ CompressWrapMultiHopMirrorHolds
              (fun i => (ShippedMultiHop.liftHops hops i).extName)
              (fun i => (ShippedMultiHop.liftHops hops i).base)
              (fun i => (ShippedMultiHop.liftHops hops i).preambleOf (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut
          (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
            hvA hvV children calls).verifier rootI) [] :=
    prob_mono
      (fun out l ⟨hFacc, hOacc, hIacc, hLive, hBad⟩ =>
        ⟨hFacc, hOacc, hIacc, hBad.imp_left fun hNotUnchained hMir =>
          hNotUnchained (shipped_outerClaimOkTiling2Checked_multihop_chain_sound hops _ hMir _ _ _ _ hLive)⟩)
      _ _
  exact ⟨Valid, ch, hValid, hChGood, hChVm, hMono.trans hp1, hMono.trans hp2, hMono.trans hp3⟩

end LiveOuterClaimBridges

/-! ## Section 3: Master Shipped 3-Stage & 4-Stage Multi-Hop Combinators -/

section ShippedMasterCombinators

/-- **Master 3-Stage Shipped Transparent `(m + 1)`-Hop Combinator** (`ShippedMultiHop`, supporting
pinned multi-arity intermediate hops + unpinned transparent terminal hop). -/
theorem shipped_compressWrap_threeStage_multihop_transparent_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    CompressWrapMultiHopTransparentPcdConclusion (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails :=
  compressWrap_threeStage_multihop_transparent_pcd_compose
    (ShippedMultiHop.liftHops hops)
    (fun i => (ShippedMultiHop.toCompressWrapNarrowHop_isTransparent (hops i)).trans (hTrans i))
    hInner

/-- **Master 3-Stage Shipped Pure Pinned-VK `--stark-zk` `(m + 1)`-Hop Combinator** (`WO`-free). -/
theorem shipped_compressWrap_threeStage_multihop_zk_pinnedVk_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    CompressWrapMultiHopZkPcdConclusion (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails :=
  compressWrap_threeStage_multihop_zk_pcd_compose
    (ShippedMultiHop.liftHops hops)
    (fun i => (ShippedMultiHop.toCompressWrapNarrowHop_isTransparent (hops i)).trans (hZk i))
    hInner

/-- **Master 3-Stage Shipped Heterogeneous `(m + 1)`-Hop Combinator (Finding 18B):** freely mixes
shipped pinned multi-arity intermediate hops (`stage1Pinning = true`, `balanced`/`ultraZk`) and
terminal unpinned transparent or pinned-VK `--stark-zk` hops across `CompressWrap::verify_root` +
`FixedHop::verify_root` × Option B + Option C. -/
theorem shipped_compressWrap_threeStage_multihop_heterogeneous_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    CompressWrapMultiHopHeterogeneousPcdConclusion (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails :=
  compressWrap_threeStage_multihop_heterogeneous_pcd_compose (ShippedMultiHop.liftHops hops) hInner

/-- **Master 4-Stage Shipped Transparent `(m + 1)`-Hop Combinator.** -/
theorem shipped_compressWrap_fourStage_multihop_transparent_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    CompressWrapFourStageMultiHopTransparentPcdConclusion
      rowCapF entryIdxF keyF sysF TF (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) :=
  compressWrap_fourStage_multihop_transparent_pcd_compose hΩ hFront
    (ShippedMultiHop.liftHops hops)
    (fun i => (ShippedMultiHop.toCompressWrapNarrowHop_isTransparent (hops i)).trans (hTrans i))
    hInner hFullImp

/-- **Master 4-Stage Shipped Pure Pinned-VK `--stark-zk` `(m + 1)`-Hop Combinator** (`WO`-free). -/
theorem shipped_compressWrap_fourStage_multihop_zk_pinnedVk_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    (hZk : ∀ i : Fin (m + 1), (hops i).isTransparent = false)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    CompressWrapFourStageMultiHopZkPcdConclusion
      rowCapF entryIdxF keyF sysF TF (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) :=
  compressWrap_fourStage_multihop_zk_pcd_compose hΩ hFront
    (ShippedMultiHop.liftHops hops)
    (fun i => (ShippedMultiHop.toCompressWrapNarrowHop_isTransparent (hops i)).trans (hZk i))
    hInner hFullImp

/-- **Master 4-Stage Shipped Heterogeneous `(m + 1)`-Hop Combinator (Finding 18B).** -/
theorem shipped_compressWrap_fourStage_multihop_heterogeneous_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    {m : ℕ} (hops : Fin (m + 1) → ShippedMultiHop)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion
      rowCapF entryIdxF keyF sysF TF (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) :=
  compressWrap_fourStage_multihop_heterogeneous_pcd_compose hΩ hFront
    (ShippedMultiHop.liftHops hops) hInner hFullImp

end ShippedMasterCombinators

/-! ## Section 4: 3-Stage Shipped `4hop` & RC2 `8hop` E2E Capstones (All 4 Production Shapes) -/

section ShippedThreeStageCapstones

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
  (hdecA : decodeKey vkA = some kA)
  (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
  (hsA : kA.toPinnedSystem = some sysA)
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    groupedCallDepth rowCap
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric false rowCap fuelEraseMin
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      0 constFold = true)
  (s₀ : Digest)
  {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ hprog

/-! ### 3-Stage Shape-16 `Catalog` (`.ixc`) -/

section Catalog3

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
    (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)

include hWf hStep

theorem shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

end Catalog3

/-! ### 3-Stage Shape-17 `DynamicLink` (DLCs) -/

section DynamicLink3

variable
  {accepts : Ix.DynamicLink.TraceRelation}
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
    sem.DynamicLinkValid s →
    accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)

include hDLTrace

theorem shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
    (ShippedMultiHop.liftHops hops)

end DynamicLink3

/-! ### 3-Stage Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` -/

section LinkedCheckEnv3

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidLinked : _root_.Address → (_root_.Address → Prop) →
    (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
    (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)

include hWf hStep

theorem shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

end LinkedCheckEnv3

/-! ### 3-Stage `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` -/

section ShardedTopo3

variable
  (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
  (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
  (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
  (Dep : _root_.Address → _root_.Address → Prop)

theorem shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 3) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    CompressWrapMultiHopHeterogeneousPcdConclusion (m := 7) (ShippedMultiHop.liftHops hops)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
    (ShippedMultiHop.liftHops hops)

end ShardedTopo3

end ShippedThreeStageCapstones

/-! ## Section 5: 4-Stage Shipped `Frontend → IxonLite → Compiled IxVM → Aggr → CompressWrap`/`FixedHop` Capstones (All 4 Shapes) -/

section ShippedFourStageCapstones

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
  (hdecA : decodeKey vkA = some kA)
  (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
  (hsA : kA.toPinnedSystem = some sysA)
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    groupedCallDepth rowCap
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric false rowCap fuelEraseMin
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      0 constFold = true)
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)}
  {idF : String → Except String Nat}
  {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
  {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
  {keyF : Key} {sysF : System Goldilocks Digest}
  {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hbaseF : Pinned.keyedBaseOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
  (hTF : KeyChecks.fixedTraceOk sysF
    (FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
  (hDepthCapF :
    groupedCallDepth rowCapF
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF :
    checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
      0 = true)
  (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
  (hqpowF : keyF.params.queryPowBits = 20)
  (s₀ : Digest)
  {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
  hDepthCapF hHfuelF hblF hqnF hqpowF s₀ hprog

/-! ### 4-Stage Shape-16 `Catalog` (`.ixc`) -/

section Catalog4

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
    (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)

include hWf hStep

theorem shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

end Catalog4

/-! ### 4-Stage Shape-17 `DynamicLink` (DLCs) -/

section DynamicLink4

variable
  {accepts : Ix.DynamicLink.TraceRelation}
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
    sem.DynamicLinkValid s →
    accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)

include hDLTrace

theorem shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
    (ShippedMultiHop.liftHops hops)

end DynamicLink4

/-! ### 4-Stage Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` -/

section LinkedCheckEnv4

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidLinked : _root_.Address → (_root_.Address → Prop) →
    (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
    (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)

include hWf hStep

theorem shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
    (ShippedMultiHop.liftHops hops)

end LinkedCheckEnv4

/-! ### 4-Stage `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` -/

section ShardedTopo4

variable
  (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
  (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
  (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
  (Dep : _root_.Address → _root_.Address → Prop)

theorem shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e
    (hops : Fin compactFourHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
    (ShippedMultiHop.liftHops hops)

theorem shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e
    (hops : Fin maxAiurHops → ShippedMultiHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    CompressWrapFourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7)
      (ShippedMultiHop.liftHops hops) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) :=
  compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
    (ShippedMultiHop.liftHops hops)

end ShardedTopo4

end ShippedFourStageCapstones

/-! ## Section 5B: Kernel-Checked Non-Vacuity Inhabitation Witnesses (2-Hop Pinned Intermediate → Terminal Unpinned + Explicit BLAKE3 VK-Hash Chaining)

Proves unconditionally (zero hypotheses) that a genuine `m = 1` (2-hop) production chain is
inhabited:
- Hop `0` (intermediate, verified by `StarkVerifierOuterHop`): concrete pinned multi-arity
  `Periodic.Compact`-like unsegmented-ROM key (`stage1Pinning = true`, `toSystem = none`,
  `toPinnedSystem = some sys0`, `Pinned.keyHasUnsegmentedRom = true`, `Pinned.keyOk = false`,
  `outerPinnedIntermediateProfile "balanced" = some P0`, `P0.bounds.shards = 1`,
  `P0.bounds.messages = 0`, `P0.keyChecksPinnedImported .balanced kb0 T0 false true = true`);
- Hop `1` (terminal, verified by `OuterCompact`): concrete unpinned compact key
  (`stage1Pinning = false`, `toSystem = some sys1`, `toPinnedSystem = none`,
  `outerTiling2KeyCheckPinnedVk false true "balanced" kb1 = true`);
- Explicit BLAKE3 VK-hash binding: `(_root_.AddressV05.blake3Pure kb0).hash = vkDig 1`,
  `(vkDig 1).size = 32`, and `(pins 0).vkDigest = vkDig 1`. -/

section NonVacuityShippedMultiHop

/-- Concrete unpinned (`stage1Pinning = false`) terminal system for `nonvacuousCompactKeyCircuit`. -/
def nonvacuousTerminalSystem (fri : FriParams) (c : Option Digest := some default) :
    System Goldilocks Digest where
  circuits := #[nonvacuousCompactKeyCircuit.toCircuit]
  preprocessedCommit := c
  preprocessedIndices := #[some 0]
  fri := fri
  maxLogDegree := 31 - fri.logBlowup

/-- Concrete unpinned (`stage1Pinning = false`) terminal wire key (`toSystem = some sys`,
`toPinnedSystem = none`, exact recomputed fixed root). -/
def nonvacuousTerminalKey (fri : FriParams) : Key where
  vkDigest := Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousCompactKeyCircuit] #[0]
  params := { nonvacuousPinnedParams fri with stage1Pinning := false }
  circuits := #[nonvacuousCompactKeyCircuit]
  preprocessedCommit :=
    some #[FixedKeygen.fixedRoot (nonvacuousTerminalSystem fri) nonvacuousCompactFixedTrace]
  preprocessedIndices := #[some 0]

private theorem nonvacuousTerminalKey_toSystem (fri : FriParams) :
    (nonvacuousTerminalKey fri).toSystem =
      some (nonvacuousTerminalSystem fri
        (some (FixedKeygen.fixedRoot (nonvacuousTerminalSystem fri) nonvacuousCompactFixedTrace))) := by
  simp [Key.toSystem, Key.buildSystem, Cryptix.CertiFRI.P3.Wire.KeyParams.toFriParams,
    nonvacuousTerminalKey, nonvacuousPinnedParams, nonvacuousTerminalSystem,
    Cryptix.CertiFRI.P3.Wire.unpinnedMaxLogLdeHeight]

private theorem nonvacuousTerminalKey_toPinnedSystem_none (fri : FriParams) :
    (nonvacuousTerminalKey fri).toPinnedSystem = none := by
  simp [Key.toPinnedSystem, nonvacuousTerminalKey, nonvacuousPinnedParams]

private theorem nonvacuousTerminalKey_wireOk_balanced :
    (nonvacuousTerminalKey FriParams.compact400KBBalanced).wireOk = true := by
  simp [Key.wireOk, Cryptix.CertiFRI.P3.Wire.KeyParams.wireOk, nonvacuousTerminalKey,
    nonvacuousPinnedParams, FriParams.compact400KBBalanced, nonvacuousCompactKeyCircuit_wireOk]

private theorem nonvacuousTerminalKey_check_balanced :
    (nonvacuousTerminalKey FriParams.compact400KBBalanced).check = true := by
  unfold Key.check
  have hmap : (nonvacuousTerminalKey FriParams.compact400KBBalanced).circuits.mapM
      (Cryptix.CertiFRI.P3.Wire.KeyCircuit.validate
        (nonvacuousTerminalKey FriParams.compact400KBBalanced).params.logBlowup) = some #[0] := by
    simp [nonvacuousTerminalKey, nonvacuousPinnedParams, FriParams.compact400KBBalanced,
      nonvacuousCompactKeyCircuit_validate]
  rw [hmap]
  simp only [Bool.and_eq_true]
  refine ⟨by decide, ?_, ?_⟩
  · change (Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousCompactKeyCircuit] #[0] ==
      Cryptix.CertiFRI.P3.Wire.vkDigestOf #[nonvacuousCompactKeyCircuit] #[0]) = true
    exact beq_self_eq_true _
  · unfold Key.trailerOk
    have hlog16 : Nat.log2 16 = 4 := by decide
    simp [nonvacuousTerminalKey, nonvacuousPinnedParams, FriParams.compact400KBBalanced,
      nonvacuousCompactKeyCircuit, hlog16]

private theorem nonvacuousTerminalSystem_admissible_balanced (c : Option Digest) :
    (nonvacuousTerminalSystem FriParams.compact400KBBalanced c).admissible = true := by
  have hpref : Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen
      #[Cryptix.CertiFRI.Stark.Node.const (Goldilocks.ofNat 1),
        Cryptix.CertiFRI.Stark.Node.var ⟨.main, false, 0⟩] = 2 := by
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen.go
    simp [Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain]
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen.go
    simp [Cryptix.CertiFRI.Stark.Admissible.nodeIsPlain]
    unfold Cryptix.CertiFRI.Stark.Admissible.plainPrefixLen.go
    simp
  have hlog16 : Nat.log2 16 = 4 := by decide
  unfold System.admissible Cryptix.CertiFRI.Stark.Admissible.fixedOk Cryptix.CertiFRI.Stark.Admissible.heightOk
    Cryptix.CertiFRI.Stark.Admissible.lookupsPlainOk Cryptix.CertiFRI.Stark.Admissible.circuitLookupsPlainOk
  simp [nonvacuousTerminalSystem, nonvacuousCompactKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, FriParams.compact400KBBalanced, hlog16, hpref]

private theorem nonvacuousTerminalSystem_fixedTraceOk_balanced (c : Option Digest) :
    KeyChecks.fixedTraceOk (nonvacuousTerminalSystem FriParams.compact400KBBalanced c)
      nonvacuousCompactFixedTrace = true := by
  have hlog16 : Nat.log2 16 = 4 := by decide
  unfold KeyChecks.fixedTraceOk
  simp [nonvacuousTerminalSystem, nonvacuousCompactFixedTrace, nonvacuousCompactKeyCircuit,
    Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, FriParams.compact400KBBalanced, hlog16,
    FixedKeygen.fixedRows]
  refine ⟨by decide, ?_⟩
  change (Array.replicate 16 #[Goldilocks.ofNat 0]).all (fun a => a.size == 1) = true
  rw [Array.all_eq_true]
  intro i _
  simp

private theorem nonvacuousTerminalSystem_numericOk_balanced (c : Option Digest) :
    Cryptix.CertiFRI.Stark.Admissible.numericOk Goldilocks.order 3 8 outerBounds
      (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) = true := by
  have hfold : ∀ {l : List ℕ} {M : ℕ}, (∀ x ∈ l, x ≤ M) → l.foldr max 0 ≤ M := by
    intro l M h
    induction l with
    | nil => exact Nat.zero_le M
    | cons a t ih =>
      simp only [List.foldr_cons]
      exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  have hz : Cryptix.CertiFRI.Stark.Admissible.zetaBound
      (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) ≤ 2 ^ 29 := by
    unfold Cryptix.CertiFRI.Stark.Admissible.zetaBound
    simp only [nonvacuousTerminalSystem, FriParams.compact400KBBalanced, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, Nat.max_zero]
    refine hfold fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    have hkle : k ≤ 27 := by have := List.mem_range.mp hk; omega
    have hnp1 : (1 : ℕ).nextPowerOfTwo = 1 := Nat.nextPowerOfTwo_eq_self ⟨0, rfl⟩
    have hmax : ∀ d1 d2, Cryptix.CertiFRI.Stark.Admissible.maxNodeDeg d1 d2
        #[Cryptix.CertiFRI.Stark.Node.const (Goldilocks.ofNat 1),
          Cryptix.CertiFRI.Stark.Node.var ⟨.main, false, 0⟩] = d1 := by
      intro d1 d2
      unfold Cryptix.CertiFRI.Stark.Admissible.maxNodeDeg Cryptix.CertiFRI.Stark.Admissible.sweepDeg
      rw [← Array.foldl_toList]
      simp [Cryptix.CertiFRI.Stark.Admissible.nodeDeg]
    simp [Cryptix.CertiFRI.Stark.Admissible.zetaDegree, nonvacuousCompactKeyCircuit,
      Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit, Cryptix.CertiFRI.Stark.Circuit.quotientDegree, hmax, hnp1]
    have hpow : 2 ^ k ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) hkle
    have : 2 ^ 29 = 4 * 2 ^ 27 := by ring
    omega
  have hitem : Cryptix.CertiFRI.Stark.Admissible.itemBound
      (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) outerBounds = 4 + 2 ^ 27 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.itemBound, nonvacuousTerminalSystem, outerBounds,
      nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit,
      FriParams.compact400KBBalanced]
  have hlen : Cryptix.CertiFRI.Stark.Admissible.lenBound
      (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) outerBounds = 64 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.lenBound, nonvacuousTerminalSystem, outerBounds,
      nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit]
  have hcon : Cryptix.CertiFRI.Stark.Admissible.constraintBound
      (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) 3 = 3 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.constraintBound, nonvacuousTerminalSystem,
      nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit,
      Cryptix.CertiFRI.P3.Wire.KeyCircuit.constraintCount, Cryptix.CertiFRI.P3.Wire.KeyCircuit.lookupGroups,
      Cryptix.CertiFRI.Stark.lookupGroups]
  have hcos : Cryptix.CertiFRI.Stark.Admissible.cosetBound
      (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) = 8 * 2 ^ 31 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.cosetBound, nonvacuousTerminalSystem,
      FriParams.compact400KBBalanced]
  have hbmax : Cryptix.CertiFRI.Stark.Admissible.boundsMax
      (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) outerBounds = 64 := by
    simp [Cryptix.CertiFRI.Stark.Admissible.boundsMax, nonvacuousTerminalSystem, outerBounds,
      FriParams.compact400KBBalanced]
  have hsec : ∀ {x : ℕ}, x ≤ Pinned.roundBudget →
      Cryptix.CertiFRI.Stark.Admissible.securityOk Goldilocks.order 3 x = true := by
    intro x hx
    unfold Cryptix.CertiFRI.Stark.Admissible.securityOk
    simp only [decide_eq_true_eq]
    exact (Nat.mul_le_mul_left _ hx).trans (by decide)
  unfold Cryptix.CertiFRI.Stark.Admissible.numericOk
  rw [hitem, hlen, hcon, hcos, hbmax]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, by decide⟩
  · exact hsec (by decide)
  · exact hsec (by
      have h1 : 8 * Cryptix.CertiFRI.Stark.Admissible.zetaBound
          (nonvacuousTerminalSystem FriParams.compact400KBBalanced c) + 8 * 2 ^ 31 ≤
          8 * 2 ^ 29 + 8 * 2 ^ 31 := by omega
      exact h1.trans (show 8 * 2 ^ 29 + 8 * 2 ^ 31 ≤ Pinned.roundBudget by decide))
  · exact hsec (by decide)
  · exact hsec (by decide)

private theorem nonvacuousTerminalKey_outerKeyCheck_balanced :
    outerTiling2KeyCheckPinnedVk false true "balanced"
      (encodeKey (nonvacuousTerminalKey FriParams.compact400KBBalanced)) = true := by
  have hwire := nonvacuousTerminalKey_wireOk_balanced
  have hchk := nonvacuousTerminalKey_check_balanced
  have hdec : decodeKey (encodeKey (nonvacuousTerminalKey FriParams.compact400KBBalanced)) =
      some (nonvacuousTerminalKey FriParams.compact400KBBalanced) :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey _ (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec hwire) hchk
  have hsys := nonvacuousTerminalKey_toSystem FriParams.compact400KBBalanced
  unfold outerTiling2KeyCheckPinnedVk
  rw [show outerTiling2Profile false true "balanced" =
        some { fri := FriParams.compact400KBBalanced, bounds := outerBounds, listSize := 8,
               zk := false, stage1Pinning := false, statementChecks := false,
               rejectInactivePreprocessed := true } by
        simp [outerTiling2Profile, outerProfile, Preset.listBound],
      show outerPreset "balanced" = some .balanced from rfl, hdec]
  dsimp only
  rw [hsys]
  dsimp only
  simp only [hwire, hchk, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [pinnedFixedMetaOk, ZkKeyChecks.hasFixed, nonvacuousTerminalSystem,
      nonvacuousTerminalKey, nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit,
      FriParams.compact400KBBalanced]
    decide
  · unfold KeyChecks.oneShardSysOk
    rw [show Preset.friOk .balanced
          { fri := FriParams.compact400KBBalanced, bounds := outerBounds, listSize := 8,
            zk := false, stage1Pinning := false, statementChecks := false,
            rejectInactivePreprocessed := true } = true by simp [Preset.friOk],
        nonvacuousTerminalSystem_admissible_balanced,
        show Preset.listBound .balanced = 8 from rfl,
        nonvacuousTerminalSystem_numericOk_balanced]
    simp [outerBounds, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk, nonvacuousTerminalSystem,
      nonvacuousCompactKeyCircuit, Cryptix.CertiFRI.P3.Wire.KeyCircuit.toCircuit,
      Cryptix.CertiFRI.Stark.Admissible.circuitZerosPlainOk]
  · simp [KeyChecks.oneShardGateOk, nonvacuousTerminalSystem]

/-- **Unconditional `m = 1` (2-hop) non-vacuity inhabitation witness for Finding 18B:**
explicitly constructs concrete keys, profiles, systems, fixed traces, and BLAKE3 VK digests for
a 2-hop chain consisting of:
- Hop `0` (intermediate): pinned multi-arity 1-shard `balanced` key (`stage1Pinning = true`,
  `toSystem = none`, `toPinnedSystem = some sys0`, `Pinned.keyHasUnsegmentedRom = true`,
  `Pinned.keyOk = false`, `outerPinnedIntermediateProfile "balanced" = some P0`,
  `P0.keyChecksPinnedImported .balanced kb0 T0 false true = true`);
- Hop `1` (terminal): unpinned transparent `balanced` key (`stage1Pinning = false`,
  `toSystem = some sys1`, `toPinnedSystem = none`,
  `outerTiling2KeyCheckPinnedVk false true "balanced" kb1 = true`);
- Explicit BLAKE3 VK-hash chaining: `(_root_.AddressV05.blake3Pure kb0).hash = vkDig 1`,
  `(vkDig 1).size = 32`, and `(pins 0).vkDigest = vkDig 1`. -/
theorem nonvacuous_shipped_multihop_2hop_pinned_to_unpinned_vkChain :
    ∃ (P0 P1 : Profile) (pre0 pre1 : Preset)
      (kb0 kb1 : ByteArray) (k0 k1 : Key)
      (sys0 sys1 : System Goldilocks Digest) (T0 T1 : FixedTrace Goldilocks)
      (pins : Fin 1 → OuterHopPin) (vkDig : Fin 2 → ByteArray),
      outerPinnedIntermediateProfile false true 256 256 "balanced" = some P0 ∧
      outerPinnedIntermediatePreset "balanced" = some pre0 ∧
      pre0.pinned = true ∧
      P0.bounds.shards = 1 ∧
      P0.bounds.messages = 0 ∧
      decodeKey kb0 = some k0 ∧
      k0.toSystem = none ∧
      k0.toPinnedSystem = some sys0 ∧
      Pinned.keyHasUnsegmentedRom k0 = true ∧
      Pinned.keyOk k0 = false ∧
      P0.keyChecksPinnedImported pre0 kb0 T0 false true = true ∧
      KeyChecks.fixedTraceOk sys0 T0 = true ∧
      k0.preprocessedCommit = some #[FixedKeygen.fixedRoot sys0 T0] ∧
      outerTiling2Profile false true "balanced" = some P1 ∧
      outerPreset "balanced" = some pre1 ∧
      decodeKey kb1 = some k1 ∧
      k1.toSystem = some sys1 ∧
      k1.toPinnedSystem = none ∧
      outerTiling2KeyCheckPinnedVk false true "balanced" kb1 = true ∧
      KeyChecks.fixedTraceOk sys1 T1 = true ∧
      k1.preprocessedCommit = some #[FixedKeygen.fixedRoot sys1 T1] ∧
      (_root_.AddressV05.blake3Pure kb0).hash = vkDig 1 ∧
      (vkDig 1).size = 32 ∧
      (pins 0).vkDigest = vkDig 1 := by
  let kb0 := encodeKey (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced)
  let kb1 := encodeKey (nonvacuousTerminalKey FriParams.compact400KBBalanced)
  let d0 := FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.compact400KBBalanced)
    nonvacuousCompactFixedTrace
  let d1 := FixedKeygen.fixedRoot (nonvacuousTerminalSystem FriParams.compact400KBBalanced)
    nonvacuousCompactFixedTrace
  let dig1 := (_root_.AddressV05.blake3Pure kb0).hash
  let pin0 : OuterHopPin :=
    { vkDigest := dig1, entryCallChannel := 0, entryFnIndex := 0 }
  let pins : Fin 1 → OuterHopPin := ![pin0]
  let vkDig : Fin 2 → ByteArray := ![dig1, dig1]
  have hwire0 : (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced).wireOk = true :=
    nonvacuousPinnedOuterKey_wireOk FriParams.compact400KBBalanced
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hdec0 : decodeKey kb0 = some (nonvacuousPinnedOuterKey FriParams.compact400KBBalanced) :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey _
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec hwire0)
      (nonvacuousPinnedOuterKey_check FriParams.compact400KBBalanced rfl (by decide))
  have hdec1 : decodeKey kb1 = some (nonvacuousTerminalKey FriParams.compact400KBBalanced) :=
    Cryptix.CertiFRI.P3.Wire.decodeKey_encodeKey _
      (Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec nonvacuousTerminalKey_wireOk_balanced)
      nonvacuousTerminalKey_check_balanced
  have hrootEq : ∀ (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (c₁ c₂ : Option Digest),
      FixedKeygen.fixedRoot { sys with preprocessedCommit := c₁ } T =
        FixedKeygen.fixedRoot { sys with preprocessedCommit := c₂ } T := fun _ _ _ _ => by
    unfold FixedKeygen.fixedRoot FixedKeygen.fixedRootWith FixedKeygen.fixedMats; rfl
  have hroot0 : FixedKeygen.fixedRoot (nonvacuousPinnedSystem FriParams.compact400KBBalanced (some d0))
      nonvacuousCompactFixedTrace = d0 :=
    hrootEq (nonvacuousPinnedSystem FriParams.compact400KBBalanced) nonvacuousCompactFixedTrace
      (some d0) (some default)
  have hroot1 : FixedKeygen.fixedRoot (nonvacuousTerminalSystem FriParams.compact400KBBalanced (some d1))
      nonvacuousCompactFixedTrace = d1 :=
    hrootEq (nonvacuousTerminalSystem FriParams.compact400KBBalanced) nonvacuousCompactFixedTrace
      (some d1) (some default)
  refine ⟨nonvacuousPinnedOuterProfile FriParams.compact400KBBalanced 8,
    { fri := FriParams.compact400KBBalanced, bounds := outerBounds, listSize := 8,
      zk := false, stage1Pinning := false, statementChecks := false,
      rejectInactivePreprocessed := true },
    .balanced, .balanced, kb0, kb1,
    nonvacuousPinnedOuterKey FriParams.compact400KBBalanced,
    nonvacuousTerminalKey FriParams.compact400KBBalanced,
    nonvacuousPinnedSystem FriParams.compact400KBBalanced (some d0),
    nonvacuousTerminalSystem FriParams.compact400KBBalanced (some d1),
    nonvacuousCompactFixedTrace, nonvacuousCompactFixedTrace,
    pins, vkDig,
    ?_, rfl, rfl, rfl, rfl, hdec0,
    nonvacuousPinnedOuterKey_toSystem_none FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_toPinnedSystem FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_hasUnsegmentedRom FriParams.compact400KBBalanced,
    nonvacuousPinnedOuterKey_not_keyOk_balanced,
    nonvacuousPinnedOuterKey_keyChecksPinnedImported_balanced,
    nonvacuousPinnedSystem_fixedTraceOk FriParams.compact400KBBalanced rfl (some d0),
    by rw [hroot0]; rfl,
    by simp [outerTiling2Profile, outerProfile, Preset.listBound],
    rfl, hdec1,
    nonvacuousTerminalKey_toSystem FriParams.compact400KBBalanced,
    nonvacuousTerminalKey_toPinnedSystem_none FriParams.compact400KBBalanced,
    nonvacuousTerminalKey_outerKeyCheck_balanced,
    nonvacuousTerminalSystem_fixedTraceOk_balanced (some d1),
    by rw [hroot1]; rfl, rfl, addressV05_blake3Pure_size kb0, rfl⟩
  simp [outerPinnedIntermediateProfile, nonvacuousPinnedOuterProfile, Preset.listBound]

/-- **`Nonempty` 2-hop `ShippedMultiHop` chain inhabitation constructor (Finding 18B):**
given any pinned intermediate `ShippedPinnedHop` and any terminal `ShippedNarrowHop`, produces a
concrete `hops : Fin 2 → ShippedMultiHop` and `vkDig : Fin 2 → ByteArray` satisfying
`(hops 0).isPinned = true`, `(hops 1).isPinned = false`, and
`(_root_.AddressV05.blake3Pure (hops 0).vkBytes).hash = vkDig 1`. -/
theorem nonempty_shippedMultiHop_2hop_pinnedPrefix_terminalUnpinned
    (h0 : ShippedPinnedHop) (h1 : ShippedNarrowHop) (vk0 : ByteArray) :
    ∃ (hops : Fin 2 → ShippedMultiHop) (vkDig : Fin 2 → ByteArray),
      (∀ i : Fin 1, (hops i.castSucc).isPinned = true) ∧
      (hops (Fin.last 1)).isPinned = false ∧
      (∀ i : Fin 1, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) := by
  let hops : Fin 2 → ShippedMultiHop := ![.pinnedIntermediate h0, .terminalUnpinned h1]
  let vkDig : Fin 2 → ByteArray := ![vk0, (_root_.AddressV05.blake3Pure h0.vkBytes).hash]
  refine ⟨hops, vkDig, ?_, rfl, ?_⟩
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; rfl

end NonVacuityShippedMultiHop

/-! ## Section 6: Mechanical `#guard_msgs` Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.toCompressWrapNarrowHop_isTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedMultiHop.toCompressWrapNarrowHop_isTransparent

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.toCompressWrapNarrowHop_isPinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedMultiHop.toCompressWrapNarrowHop_isPinned

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedMultiHop.toBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedMultiHop.toBound

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_pinned

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.outerClaimOkTiling2Checked_pinned_to_compressWrapMirrorLenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerClaimOkTiling2Checked_pinned_to_compressWrapMirrorLenient

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.nonvacuous_shipped_multihop_2hop_pinned_to_unpinned_vkChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonvacuous_shipped_multihop_2hop_pinned_to_unpinned_vkChain

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.nonempty_shippedMultiHop_2hop_pinnedPrefix_terminalUnpinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_shippedMultiHop_2hop_pinnedPrefix_terminalUnpinned

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shippedCompressWrapProvider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedCompressWrapProvider

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shippedFixedHopProvider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedFixedHopProvider

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shippedFixedHopProvider_of_retainedNamesRec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedFixedHopProvider_of_retainedNamesRec

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedOuterProgram.provider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedOuterProgram.provider

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop.toCompressWrapNarrowHop_isTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedNarrowHop.toCompressWrapNarrowHop_isTransparent

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop.toBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedNarrowHop.toBound

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.compressWrapStmtDigestOfHash_blake3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapStmtDigestOfHash_blake3

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.outerClaimOkTiling2Checked_single_to_compressWrapMirrorLenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerClaimOkTiling2Checked_single_to_compressWrapMirrorLenient

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.outerClaimOkTiling2Checked_zk_to_compressWrapMirrorLenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerClaimOkTiling2Checked_zk_to_compressWrapMirrorLenient

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_single_ofFn_to_compressWrapMirrorLenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_outerClaimOkTiling2Checked_single_ofFn_to_compressWrapMirrorLenient

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_zk_ofFn_to_compressWrapMirrorLenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_outerClaimOkTiling2Checked_zk_ofFn_to_compressWrapMirrorLenient

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedHopOuterClaimWitness.batchClaimsFp_eq_requestClaimRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ShippedHopOuterClaimWitness.batchClaimsFp_eq_requestClaimRows

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_outerClaimOkTiling2Checked_multihop_chain_sound

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_innerRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_outerClaimOkTiling2Checked_multihop_innerRoot

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compressWrap_threeStage_multihop_transparent_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compressWrap_threeStage_multihop_transparent_pcd_compose

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compressWrap_threeStage_multihop_zk_pinnedVk_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compressWrap_threeStage_multihop_zk_pinnedVk_pcd_compose

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compressWrap_threeStage_multihop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compressWrap_threeStage_multihop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compressWrap_fourStage_multihop_transparent_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compressWrap_fourStage_multihop_transparent_pcd_compose

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compressWrap_fourStage_multihop_zk_pinnedVk_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compressWrap_fourStage_multihop_zk_pinnedVk_pcd_compose

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compressWrap_fourStage_multihop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compressWrap_fourStage_multihop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e

/-- info: 'Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e

end AxiomFences

end Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
