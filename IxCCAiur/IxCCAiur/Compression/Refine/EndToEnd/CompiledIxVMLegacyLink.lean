import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcWitness
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrChecks
import Batteries.Tactic.OpenPrivate

/-!
# Historical aggregate-to-VM consumer links

The fixed 19-shape decoder accepts a 10-field VM message and exposes a
32-byte digest. The v7 compiled VM certifies an 18-field message and a
64-byte digest. These links need a matching wire implementation before
the leaf conclusions can be applied to the historical traversal. The
v6 tree extraction lives in `CompiledIxVMAggrExtract`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrE2E

open Cryptix.CertiFRI.P3.Wire (Key)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionDeployed
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor ClaimsFor8)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.IxVM.Wire (Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)

universe u

/-- Leaf-level compiled-IxVM soundness summary across every kind-0 child witness in `leafScope`.
Discharged directly from `¬ CompiledIxVMVSetFullConsumerFails` + `PcdAggrTreeLeavesInPcd`
(`treeLeafConclusionsHold_of_not_fullFails`) and used to guard the semantic discharge hooks in
`PcdAggrNonLeafCtx` so that no unguarded `ixvmLeaf_sound` or `dynLink_valid` turns a failure
event into `∨ False`. -/
def TreeLeafConclusionsHold (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (allowedDig : StarkWire.Digest32Words)
    (leafScope : AggregatePure.ChildProofWitness → Prop) : Prop :=
  ∀ {ap : AggregatePure.AllowedParams} {w : AggregatePure.ChildProofWitness}
      {dig : StarkWire.Digest32Words},
    leafScope w →
    AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig →
    ∃ dd : Digest16, digest32OfDigest8 dd = dig ∧ IxVMVSetFullLeafConclusion hΩ dd

/-- Discharges `TreeLeafConclusionsHold` across all kind-0 leaves of `tW` directly from
`¬ CompiledIxVMVSetFullConsumerFails` + `PcdAggrTreeLeavesInPcd`. -/
theorem treeLeafConclusionsHold_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {allowedDig : StarkWire.Digest32Words} {tW : AggregatePure.AggrTreeWitness}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    (hLeaves : PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW) :
    TreeLeafConclusionsHold hΩ allowedDig (AggregateSpec.TreeUsesChild tW) := by
  intro ap w dig hUse hChild
  obtain ⟨p, n, dd, hp, hn, hVm, hcl, hDig⟩ := hLeaves hUse hChild
  exact ⟨dd, hDig, Classical.byContradiction fun hNot =>
    hNotFails (Or.inl ⟨p, n, dd, hp, hn, hVm, hcl, hNot⟩)⟩

/-- **Root- & Leaf-Linked Non-Leaf Aggregation Context (`PcdAggrNonLeafCtx`):**
carries the decoder/commitment/wire-statement bridge `(dec, com, stmts)` and shape-level semantic
hooks WITHOUT assuming an unconstrained `ixvmLeaf_sound` upfront:
- Base-leaf soundness (`ixvmLeaf_sound`) is derived ONLY from `IxVMVSetFullLeafConclusion hΩ dd`
  via `leafConclusion_to_ixvmLeafFact` once `TreeLeafConclusionsHold` is discharged from
  `¬ CompiledIxVMVSetFullConsumerFails` + `PcdAggrTreeLeavesInPcd`.
- Guarding the shape-specific semantic discharge hooks by `TreeLeafConclusionsHold` ensures that:
  1. NO predicate can collapse to `∨ False` via an unconstrained `AggrTreeBuildCtx`;
  2. Weakening the existential witness inside `Pcd*RootFails` makes `¬ Pcd*VSetFails` strictly
     STRONGER as a cryptographic soundness guarantee; and
  3. Any forged root breaking `TreeLeafConclusionsHold` constructively inhabits
     `PcdAggrNonLeafCtx` over `canonicalAggrDecodersOn tbl` (`ofCanonicalForged`). -/
structure PcdAggrNonLeafCtx (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (allowedDigest : StarkWire.Digest32Words) (tbl : List ByteArray)
    (leafScope : AggregatePure.ChildProofWitness → Prop) : Type where
  dec : AggregateSpec.AggrTreeDecoders
  com : AggregateSpec.AggrTreeCommitments tbl dec
  stmts : AggregateSpec.AggrTreeWireStmts tbl dec
  residualMonoid_eq : sem.residualMonoid = Ix.Cert.Aggr.kResidualMonoid
  leafConclusion_to_ixvmLeafFact :
    TreeLeafConclusionsHold hΩ allowedDigest leafScope →
    ∀ {ap : AggregatePure.AllowedParams} {w : AggregatePure.ChildProofWitness}
      {dig : StarkWire.Digest32Words} {dd : Digest16},
      leafScope w →
      AggregateSpec.ChildDigestAccepted 0 ap allowedDigest w dig →
      digest32OfDigest8 dd = dig →
      IxVMVSetFullLeafConclusion hΩ dd →
      AggregateSpec.IxvmLeafFact sem (dec.stmtOfDigest dig)
  eqCheck_to_evalValid :
    TreeLeafConclusionsHold hΩ allowedDigest leafScope →
    ∀ {binding constAddr remLeaf : StarkWire.DigestBytes} {Ax : _root_.Address → Prop}
      {leafBytes bindBytes recBytes : StarkWire.ByteList},
      let pLeaf := AggregatePure.aggrParseEvalAssumption leafBytes
      CompressWrapSpec.byteListToByteArray leafBytes ∈ tbl →
      StarkWire.packDigest (StarkWire.blake3HashBytes leafBytes) =
        AggregatePure.packAddress remLeaf →
      pLeaf.ok = 1 →
      AggregatePure.aggrVerifyEqCheckRecord constAddr binding pLeaf.lhs pLeaf.rhs pLeaf.typ
        bindBytes recBytes = 1 →
      sem.Checked (AggregateSpec.digestBytesToAddress binding) Ax (fun _ => False) (fun _ => False)
        (AggregateSpec.digestBytesToAddress constAddr) →
      sem.EvalValid (AggregateSpec.digestBytesToAddress binding) Ax (dec.evalLeafOf remLeaf)
  rangeLeaf_residual :
    TreeLeafConclusionsHold hΩ allowedDigest leafScope →
    ∀ {ap outDig w},
      AggregatePure.verifyShapeRangeLeaf 1 ap outDig w = 1 →
      let pRng := AggregatePure.aggrParseRange w.outputBytes
      let lo := StarkWire.glValBytes pRng.lo
      let hi := StarkWire.glValBytes pRng.hi
      let rPrfs := StarkWire.readShardProofVecN
        (StarkWire.readCount w.rangeShardProofsBytes).rest (hi - lo)
      ∀ s, lo ≤ s → s < hi →
        sem.shardResidual (dec.batchIdOf pRng.batchDigest) s =
          AggregateSpec.shardProofResidualAt rPrfs.val lo s
  rangeRoot_batch :
    TreeLeafConclusionsHold hΩ allowedDigest leafScope →
    ∀ {ap outDig w},
      AggregatePure.verifyShapeRangeRoot 1 ap allowedDigest outDig w = 1 →
      let bid := dec.batchIdOf (AggregatePure.aggrParseRange w.child0Preimage).batchDigest
      sem.shardCount bid = AggregateSpec.rangeRootShardCount w ∧
      sem.messagesAcc bid = AggregateSpec.rangeRootMessagesAcc w ∧
      ∃ mode S A Ax EvalA,
        mode.isLinked = false ∧
        dec.stmtOfDigest outDig = .checkEnv mode S A Ax EvalA (fun _ => False) ∧
        batchClaim bid mode S A Ax EvalA
  bindingClass_sound :
    TreeLeafConclusionsHold hΩ allowedDigest leafScope →
    ∀ {binding bindingBytes},
      (AggregatePure.aggrBindingClass binding bindingBytes).ok = 1 →
      sem.LiteralClassOf (AggregateSpec.digestBytesToAddress binding)
        (AggregateSpec.digestBytesToAddress (AggregatePure.aggrBindingClass binding bindingBytes).cls)
  dynLink_bridge_isSome : ∀ {pDL},
    (dec.dynLinkOf pDL).bridge?.isSome →
    ∃ bSpec bBind tgtConst codec certConst,
      pDL.bridge = .someBridge bSpec bBind tgtConst codec certConst
  dynLink_vkDigest : ∀ {pDL},
    (dec.dynLinkOf pDL).circuit.vkDigest = AggregateSpec.digestBytesToAddress pDL.vkDigest
  dynLink_valid :
    TreeLeafConclusionsHold hΩ allowedDigest leafScope →
    ∀ {ap outDig w},
      AggregatePure.verifyShapeDynamicLink 1 ap allowedDigest outDig w = 1 →
      sem.DynamicLinkValid (dec.dynLinkOf (AggregatePure.aggrParseDynamicLink w.outputBytes))
  linkedRecords_sound :
    TreeLeafConclusionsHold hΩ allowedDigest leafScope →
    ∀ {p0 : AggregatePure.ParseEvalAssumedOut} {pDL : AggregatePure.ParseDynamicLinkOut}
      {pLeaf : AggregatePure.ParseEvalAssumptionOut}
      {remLeaf dlSpec dlBind tgtConst certConst leafVk : StarkWire.DigestBytes}
      {codec leafEntry : StarkWire.U64Bytes} {leafBytes : StarkWire.ByteList},
      CompressWrapSpec.byteListToByteArray leafBytes ∈ tbl →
      AggregateSpec.aggrLinkedEntryPreimage pDL.vkDigest pDL.entryIdx codec tgtConst certConst
        pLeaf.typ dlSpec dlBind ∈ tbl →
      StarkWire.packDigest (StarkWire.blake3HashBytes leafBytes) =
        AggregatePure.packAddress remLeaf →
      AggregatePure.aggrParseEvalAssumption leafBytes = pLeaf →
      pLeaf.ok = 1 →
      pLeaf.circuit = .someCircuitRef leafVk leafEntry →
      pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst →
      pDL.vkDigest = leafVk →
      pDL.entryIdx = leafEntry →
      dlSpec = p0.ctx.spec →
      dlBind = p0.ctx.binding →
      codec = StarkWire.u64BytesOfU32 1 →
      AggregatePure.aggrAssertPackedAddrU64s pDL.pubInputs pLeaf.lhs = 1 →
      AggregatePure.aggrAssertPackedAddrU64s pDL.pubOutputs pLeaf.rhs = 1 →
      sem.LinkedRecords (dec.dynLinkOf pDL) (AggregateSpec.digestBytesToAddress p0.ctx.binding)
        (dec.evalLeafOf remLeaf)
        (dec.linkedEntryOf (AggregatePure.aggrLinkedEntryAddr pDL.vkDigest pDL.entryIdx codec
          tgtConst certConst pLeaf.typ dlSpec dlBind))

/-- Constructive canonical `PcdAggrNonLeafCtx` builder for ANY forged tree breaking
`TreeLeafConclusionsHold` over a finite witness table satisfying `Blake3BindingOn tbl`
(used to prove forged-root refutability with ZERO opaque `ctxNL` assumption). -/
def PcdAggrNonLeafCtx.ofCanonicalForged
    {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest : StarkWire.Digest32Words} {tbl : List ByteArray}
    {leafScope : AggregatePure.ChildProofWitness → Prop}
    (hB : AggregateSpec.Blake3BindingOn tbl)
    (hMon : sem.residualMonoid = Ix.Cert.Aggr.kResidualMonoid)
    (hForged : ¬ TreeLeafConclusionsHold hΩ allowedDigest leafScope) :
    PcdAggrNonLeafCtx hΩ sem batchClaim allowedDigest tbl leafScope where
  dec := AggregateSpec.canonicalAggrDecodersOn tbl
  com := AggregateSpec.canonicalAggrDecodersOn_commitments hB
  stmts := AggregateSpec.canonicalAggrDecodersOn_wireStmts hB
  residualMonoid_eq := hMon
  leafConclusion_to_ixvmLeafFact := fun h => False.elim (hForged h)
  eqCheck_to_evalValid := fun h => False.elim (hForged h)
  rangeLeaf_residual := fun h => False.elim (hForged h)
  rangeRoot_batch := fun h => False.elim (hForged h)
  bindingClass_sound := fun h => False.elim (hForged h)
  dynLink_bridge_isSome := fun {pDL} h => by
    cases hbr : pDL.bridge with
    | noBridge =>
      simp [AggregateSpec.canonicalAggrDecodersOn, AggregateSpec.canonicalDynLinkOf, hbr] at h
    | someBridge bSpec bBind tgtConst codec certConst =>
      exact ⟨bSpec, bBind, tgtConst, codec, certConst, rfl⟩
  dynLink_vkDigest := rfl
  dynLink_valid := fun h => False.elim (hForged h)
  linkedRecords_sound := fun h => False.elim (hForged h)

/-- Promotes a `PcdAggrNonLeafCtx` into a leaf-scoped `AggrTreeBuildCtx` once
`TreeLeafConclusionsHold` has been discharged from `¬ CompiledIxVMVSetFullConsumerFails` +
`PcdAggrTreeLeavesInPcd` (Interface I3 bridge to Lane 3B's `leafScope`). -/
def PcdAggrNonLeafCtx.toBuildCtx
    {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest : StarkWire.Digest32Words} {tbl : List ByteArray}
    {leafScope : AggregatePure.ChildProofWitness → Prop}
    (ctxNL : PcdAggrNonLeafCtx hΩ sem batchClaim allowedDigest tbl leafScope)
    (hHold : TreeLeafConclusionsHold hΩ allowedDigest leafScope) :
    AggregateSpec.AggrTreeBuildCtx sem batchClaim allowedDigest tbl leafScope where
  dec := ctxNL.dec
  com := ctxNL.com
  stmts := ctxNL.stmts
  props :=
    { residualMonoid_eq := ctxNL.residualMonoid_eq
      ixvmLeaf_sound := fun hScope hChild =>
        let ⟨_, hDig, hConc⟩ := hHold hScope hChild
        ctxNL.leafConclusion_to_ixvmLeafFact hHold hScope hChild hDig hConc
      eqCheck_to_evalValid := ctxNL.eqCheck_to_evalValid hHold
      rangeLeaf_residual := ctxNL.rangeLeaf_residual hHold
      rangeRoot_batch := ctxNL.rangeRoot_batch hHold
      bindingClass_sound := ctxNL.bindingClass_sound hHold
      dynLink_bridge_isSome := ctxNL.dynLink_bridge_isSome
      dynLink_vkDigest := ctxNL.dynLink_vkDigest
      dynLink_valid := ctxNL.dynLink_valid hHold
      linkedRecords_sound := ctxNL.linkedRecords_sound hHold }

/-- **Root- & Leaf-Linked `PinnedAcceptedAggrTree` Extraction (`extractPinnedAggrTree_of_not_fullFails`):**
discharges `TreeLeafConclusionsHold` from `¬ CompiledIxVMVSetFullConsumerFails` +
`PcdAggrTreeLeavesInPcd`, builds the leaf-scoped `AggrTreeBuildCtx`, and extracts the concrete
`PinnedAcceptedAggrTree` at `ctxNL.dec.stmtOfDigest outDig` via
`AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree_on`! -/
theorem extractPinnedAggrTree_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {allowedDig outDig : StarkWire.Digest32Words} {tbl : List ByteArray}
    {tW : AggregatePure.AggrTreeWitness}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem batchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW))
    (hok : AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1)
    (hcov : AggregateSpec.AggrTreeCovered tbl tW)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible tW)
    (hLeaves : PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW) :
    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (ctxNL.dec.stmtOfDigest outDig)) := by
  have hHold : TreeLeafConclusionsHold hΩ allowedDig (AggregateSpec.TreeUsesChild tW) :=
    treeLeafConclusionsHold_of_not_fullFails hΩ hNotFails hLeaves
  exact (AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree_on hok (ctxNL.toBuildCtx hHold)
    hcov hadm (fun _ h => h)).2.1

/-- **Root- & Leaf-Linked `CompiledLeaf` + `PartitionOrderedCoherent` Sharded Failure Disjunct
(`PcdCompiledLeafShardedCoherentRootFails`):**
eliminates the unlinked universal `t : PinnedAcceptedAggrTree` quantifier across all four
`compiled_ixvm_driver_aggr_compiledLeaf_sharded_*` theorems by binding `tW` directly to `n₀.2.1`
(`PcdRootAggrClaims`) and to the adversary's depth-`≤ d` kind-0 leaves (`PcdAggrTreeLeavesInPcd`). -/
def PcdCompiledLeafShardedCoherentRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
  let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
    (fun _ _ => False) view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
  ∃ (assumed : Bool) (S : _root_.Address → Prop)
    (mode : _root_.Aggr.ValidatorMode _root_.Address)
    (allowedDig outDig : StarkWire.Digest32Words)
    (tbl : List ByteArray) (tW : AggregatePure.AggrTreeWitness)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem batchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW)),
    mode.isBindingDischarged = true ∧
    PcdTreeClosedPartition kA kV idxV ch n₀ d l b₀ assumed view entries ∧
    (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
    (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      _root_.Address.blake3Pure tblBytes = b₀ →
      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
      ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
        (p : IxCCAiur.IxVM.VerifyParams) (seeds : List Addr64),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 64 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress s ∈ seeds) ∧
    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
        (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
        (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
        (ms : Array Ixon.MutConst),
      e ∈ entries → ParamsByteListOk p →
      (let dS := IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p dS.lo.w0 dS.lo.w1 dS.lo.w2 dS.lo.w3 dS.lo.w4 dS.lo.w5 dS.lo.w6 dS.lo.w7
         dS.hi.w0 dS.hi.w1 dS.hi.w2 dS.hi.w3 dS.hi.w4 dS.hi.w5 dS.hi.w6 dS.hi.w7 = 1) →
      p.index.readConst (IxCCAiur.IxVM.WireLift.addr64OfAddress s) = some raw →
      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
    (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pB b₀ shards) ∧
    PcdRootAggrClaims n₀ allowedDig outDig ∧
    AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1 ∧
    AggregateSpec.AggrTreeCovered tbl tW ∧
    AggregateSpec.AllTreeChildrenPinnedAdmissible tW ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW ∧
    ctxNL.dec.stmtOfDigest outDig =
      .checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) ∧
    ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
       (∀ x y, S x → sem.Dep x y → S y) ∧
       _root_.Aggr.AggrDerivation19 sem batchClaim
         (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
       _root_.Aggr.AggrNodeHolds sem
         (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
       (∃ t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
         (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)),
         t.dynamicLinkDischarges = 0) ∧
       (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
           (entryBlobs : List (List ByteArray)),
         (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
         PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
         List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
         (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
             (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
           ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
             tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
             _root_.Address.blake3Pure tblBytes = b₀ ∧
             Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
             tRole.check = .ok () ∧
             IxVM.Consistency.AllBound tRole ∧
             (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
               (bindBlobs ++ entryBlobs.flatten) env s) ∧
             Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
             @Ix.Kernel.Consistent .anon env)))

/-- Deterministic soundness for `PcdCompiledLeafShardedCoherentRootFails`: extracts the concrete
`PinnedAcceptedAggrTree` from the adversary's root `n₀` and leaves, then discharges the full
`CompiledLeaf` + `PartitionGlue` kernel model conclusion. -/
theorem not_pcdCompiledLeafShardedCoherentRootFails_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdCompiledLeafShardedCoherentRootFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch n₀ d l := by
  rintro ⟨assumed, S, mode, allowedDig, outDig, tbl, tW, ctxNL, hDis, hPart, hS,
    hRoleSpecBind, hSeedsAlign, hCidx, hCoh, _, hok, hcov, hadm, hLeaves, hStmt, hNotMod⟩
  obtain ⟨t⟩ := hStmt ▸ extractPinnedAggrTree_of_not_fullFails hΩ hNotFails ctxNL hok hcov hadm hLeaves
  obtain ⟨_, _, _, _, _, hBindDe, _⟩ := hPart.binding_exists
  have hbSize := claimDe_binding_b_size hBindDe
  have hCohCompiled := pcdCompiledPartitionCoherence hΩ hbSize (assumed := assumed)
    hRoleSpecBind hSeedsAlign hCidx hCoh
  obtain ⟨hChk, hDep, hDeriv, hHolds, hZero, hMod⟩ :=
    pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model hΩ hDis hNotFails hPart hCohCompiled hS t
  exact hNotMod ⟨hChk, hDep, hDeriv, hHolds, ⟨t, hZero⟩, hMod⟩

/-- **Root- & Leaf-Linked `CompiledLeaf` + `TopoShardOrdered` Sharded Failure Disjunct
(`PcdCompiledLeafShardedTopoRootFails`):**
replaces the unlinked universal `t : PinnedAcceptedAggrTree` quantifier in
`PcdCompiledLeafShardedTopoFails` with concrete root (`PcdRootAggrClaims n₀`) and leaf
(`PcdAggrTreeLeavesInPcd`) linkage extracting `t` from the adversary's verified PCD tree. -/
def PcdCompiledLeafShardedTopoRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
  let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
    (fun _ _ => False) view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
  ∃ (assumed : Bool) (S : _root_.Address → Prop)
    (mode : _root_.Aggr.ValidatorMode _root_.Address)
    (allowedDig outDig : StarkWire.Digest32Words)
    (tbl : List ByteArray) (tW : AggregatePure.AggrTreeWitness)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem batchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW)),
    mode.isBindingDischarged = true ∧
    PcdTreeClosedPartition kA kV idxV ch n₀ d l b₀ assumed view entries ∧
    (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
    (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      _root_.Address.blake3Pure tblBytes = b₀ →
      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
      ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
        (p : IxCCAiur.IxVM.VerifyParams) (seeds : List Addr64),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 64 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress s ∈ seeds) ∧
    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
        (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
        (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
        (ms : Array Ixon.MutConst),
      e ∈ entries → ParamsByteListOk p →
      (let dS := IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p dS.lo.w0 dS.lo.w1 dS.lo.w2 dS.lo.w3 dS.lo.w4 dS.lo.w5 dS.lo.w6 dS.lo.w7
         dS.hi.w0 dS.hi.w1 dS.hi.w2 dS.hi.w3 dS.hi.w4 dS.hi.w5 dS.hi.w6 dS.hi.w7 = 1) →
      p.index.readConst (IxCCAiur.IxVM.WireLift.addr64OfAddress s) = some raw →
      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
    (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
      IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pB b₀ shards) ∧
    PcdRootAggrClaims n₀ allowedDig outDig ∧
    AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1 ∧
    AggregateSpec.AggrTreeCovered tbl tW ∧
    AggregateSpec.AllTreeChildrenPinnedAdmissible tW ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW ∧
    ctxNL.dec.stmtOfDigest outDig =
      .checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False) ∧
    ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
       (∀ x y, S x → sem.Dep x y → S y) ∧
       _root_.Aggr.AggrDerivation19 sem batchClaim
         (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
       _root_.Aggr.AggrNodeHolds sem
         (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
       (∃ t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
         (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)),
         t.dynamicLinkDischarges = 0) ∧
       (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
           (entryBlobs : List (List ByteArray)),
         (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
         PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
         List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
         (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
             (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
           ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
             tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
             _root_.Address.blake3Pure tblBytes = b₀ ∧
             Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
             tRole.check = .ok () ∧
             IxVM.Consistency.AllBound tRole ∧
             (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
               (bindBlobs ++ entryBlobs.flatten) env s) ∧
             Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
             @Ix.Kernel.Consistent .anon env)))

/-- **Root- & Leaf-Linked Shape-16 `Catalog` (`.ixc`) Failure Disjunct (`PcdCatalogRootFails`):**
replaces the unlinked universal `t : PinnedAcceptedAggrTree` quantifier in `PcdCatalogVSetFails`
with concrete root (`PcdRootAggrClaims n₀`) and leaf (`PcdAggrTreeLeavesInPcd`) linkage extracting
`t` from the adversary's verified PCD tree. -/
def PcdCatalogRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  ∃ (members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop)
    (allowedDig outDig : StarkWire.Digest32Words)
    (tbl : List ByteArray) (tW : AggregatePure.AggrTreeWitness)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem batchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW)),
    PcdRootAggrClaims n₀ allowedDig outDig ∧
    AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1 ∧
    AggregateSpec.AggrTreeCovered tbl tW ∧
    AggregateSpec.AllTreeChildrenPinnedAdmissible tW ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW ∧
    ctxNL.dec.stmtOfDigest outDig = .catalogStmt members ∧
    ¬ (_root_.Aggr.AggrDerivation19 sem batchClaim (.catalogStmt members) ∧
       _root_.Aggr.AggrNodeHolds sem (.catalogStmt members) ∧
       (∃ t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.catalogStmt members),
         t.dynamicLinkDischarges = 0) ∧
       (∀ b S Ax, members (b, S, Ax) → ∀ x, S x → ValidElem b Ax x) ∧
       (∀ (b : _root_.Address) (S : _root_.Address → Prop)
          (assumed : Bool) (view : IxVM.Refinement.View)
          (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry),
         members (b, S, fun _ => False) →
         PcdTreeClosedPartition kA kV idxV ch n₀ d l b assumed view entries →
         (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) →
         (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
           _root_.Address.blake3Pure tblBytes = b →
           IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
           IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
           IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
           ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) →
         (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
             (p : IxCCAiur.IxVM.VerifyParams) (seeds : List Addr64),
           e ∈ entries →
           Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
           IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
           ∀ s ∈ e.seeds, s.hash.size = 64 ∧ IxCCAiur.IxVM.WireLift.addr64OfAddress s ∈ seeds) →
         (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
             (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
             (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
             (ms : Array Ixon.MutConst),
           e ∈ entries → ParamsByteListOk p →
           (let dS := IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure e.claimBytes)
            IxCCAiur.IxVM.verify p dS.lo.w0 dS.lo.w1 dS.lo.w2 dS.lo.w3 dS.lo.w4 dS.lo.w5 dS.lo.w6 dS.lo.w7
              dS.hi.w0 dS.hi.w1 dS.hi.w2 dS.hi.w3 dS.hi.w4 dS.hi.w5 dS.hi.w6 dS.hi.w7 = 1) →
           p.index.readConst (IxCCAiur.IxVM.WireLift.addr64OfAddress s) = some raw →
           Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
           c.info = .muts ms →
           ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
           ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) →
         (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
             (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
           shards.map (fun s => (s.claimBytes, s.claim)) =
             entries.map (fun e => (e.claimBytes, e.claim)) →
           IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
           IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pB b shards) →
         ∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
           (entryBlobs : List (List ByteArray)),
           (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
           PcdLeafRunOk hΩ b (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
           List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs ∧
           (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
               (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
             ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
               tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
               _root_.Address.blake3Pure tblBytes = b ∧
               Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
               tRole.check = .ok () ∧
               IxVM.Consistency.AllBound tRole ∧
               (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
                 (bindBlobs ++ entryBlobs.flatten) env s) ∧
               Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
               @Ix.Kernel.Consistent .anon env)))

/-- **Root- & Leaf-Linked Bridged Shape-17 `DynamicLink` Failure Disjunct (`PcdDynamicLinkRootFails`):**
eliminates the disconnected `∨ False` disjunct in `PcdDynamicLinkVSetFails` by binding the
adversary's verified aggregation tree `tW` directly to `n₀.2.1` (`PcdRootAggrClaims`) and to
depth-`≤ d` kind-0 compiled-IxVM leaves (`PcdAggrTreeLeavesInPcd`), requiring at least one
kind-0 bridge/leaf child (`∃ w ap dig, TreeUsesChild tW w ∧ ChildDigestAccepted 0 ap allowedDig w dig`,
matching `fibDlcBridgedStmt`) so that `¬ CompiledIxVMVSetFullConsumerFails` is genuinely exercised
when extracting `t : PinnedAcceptedAggrTree`. -/
def PcdDynamicLinkRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (accepts : Ix.DynamicLink.TraceRelation)
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  ∃ (s : Ix.DynamicLink.DynamicLinkStatement)
    (allowedDig outDig : StarkWire.Digest32Words)
    (tbl : List ByteArray) (tW : AggregatePure.AggrTreeWitness)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem batchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW)),
    PcdRootAggrClaims n₀ allowedDig outDig ∧
    AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1 ∧
    AggregateSpec.AggrTreeCovered tbl tW ∧
    AggregateSpec.AllTreeChildrenPinnedAdmissible tW ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW ∧
    (∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
       (dig : StarkWire.Digest32Words),
       AggregateSpec.TreeUsesChild tW w ∧
       AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig) ∧
    ctxNL.dec.stmtOfDigest outDig = .dynamicLinkStmt s ∧
    ¬ (Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.dynamicLinkStmt s)) ∧
       _root_.Aggr.AggrDerivation19 sem batchClaim (.dynamicLinkStmt s) ∧
       _root_.Aggr.AggrNodeHolds sem (.dynamicLinkStmt s) ∧
       sem.DynamicLinkValid s ∧
       (∀ (α β : Type) (encode : α → β → Array UInt64) (R : α → β → Prop) (x : α) (y : β),
         encode x y = s.expectedMultiStarkClaim →
         Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R →
         R x y) ∧
       (∀ (α : Type) (encode : α → Array UInt64) (P : α → Prop) (x : α),
         encode x = s.expectedMultiStarkClaim →
         Ix.DynamicLink.PropSound accepts s.circuit.vkDigest s.circuit.entryIdx encode P →
         P x))

/-- **Root- & Leaf-Linked Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` Failure Disjunct
(`PcdLinkedCheckEnvRootFails`):**
eliminates the disconnected `∨ False` disjunct in `PcdLinkedCheckEnvVSetFails` by binding the
adversary's verified aggregation tree `tW` directly to `n₀.2.1` (`PcdRootAggrClaims`) and to
depth-`≤ d` kind-0 compiled-IxVM leaves (`PcdAggrTreeLeavesInPcd`). -/
def PcdLinkedCheckEnvRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  ∃ (b : _root_.Address) (S Ax : _root_.Address → Prop)
    (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (allowedDig outDig : StarkWire.Digest32Words)
    (tbl : List ByteArray) (tW : AggregatePure.AggrTreeWitness)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem batchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW)),
    PcdRootAggrClaims n₀ allowedDig outDig ∧
    AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1 ∧
    AggregateSpec.AggrTreeCovered tbl tW ∧
    AggregateSpec.AllTreeChildrenPinnedAdmissible tW ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW ∧
    ctxNL.dec.stmtOfDigest outDig =
      .checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked ∧
    ¬ (Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
         (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) ∧
       _root_.Aggr.AggrDerivation19 sem batchClaim
         (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked) ∧
       _root_.Aggr.AggrNodeHolds sem
         (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked) ∧
       (∀ x, S x → ValidLinked b Ax Linked x))

/-- Empty root claims unconditionally rule out `PcdCompiledLeafShardedCoherentRootFails`. -/
theorem not_pcdCompiledLeafShardedCoherentRootFails_empty_claims
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hEmpty : n₀.2.1 = ByteArray.empty) :
    ¬ PcdCompiledLeafShardedCoherentRootFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch n₀ d l := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRoot, _, _, _, _, _, _⟩
  exact not_pcdRootAggrClaims_empty hEmpty hRoot

/-- Empty root claims unconditionally rule out `PcdCompiledLeafShardedTopoRootFails`. -/
theorem not_pcdCompiledLeafShardedTopoRootFails_empty_claims
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hEmpty : n₀.2.1 = ByteArray.empty) :
    ¬ PcdCompiledLeafShardedTopoRootFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch n₀ d l := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRoot, _, _, _, _, _, _⟩
  exact not_pcdRootAggrClaims_empty hEmpty hRoot

/-- Empty root claims unconditionally rule out `PcdCatalogRootFails`. -/
theorem not_pcdCatalogRootFails_empty_claims
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hEmpty : n₀.2.1 = ByteArray.empty) :
    ¬ PcdCatalogRootFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l := by
  rintro ⟨_, _, _, _, _, _, hRoot, _, _, _, _, _, _⟩
  exact not_pcdRootAggrClaims_empty hEmpty hRoot

/-- Empty root claims unconditionally rule out `PcdDynamicLinkRootFails`. -/
theorem not_pcdDynamicLinkRootFails_empty_claims
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hEmpty : n₀.2.1 = ByteArray.empty) :
    ¬ PcdDynamicLinkRootFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l := by
  rintro ⟨_, _, _, _, _, _, hRoot, _, _, _, _, _, _, _⟩
  exact not_pcdRootAggrClaims_empty hEmpty hRoot

/-- Empty root claims unconditionally rule out `PcdLinkedCheckEnvRootFails`. -/
theorem not_pcdLinkedCheckEnvRootFails_empty_claims
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hEmpty : n₀.2.1 = ByteArray.empty) :
    ¬ PcdLinkedCheckEnvRootFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l := by
  rintro ⟨_, _, _, _, _, _, _, _, _, hRoot, _, _, _, _, _, _⟩
  exact not_pcdRootAggrClaims_empty hEmpty hRoot

/-- **Constructive Forged-Root Refutability Control (Shape 17 `DynamicLink`, ZERO `ctxNL` Hypothesis):**
even when `hDLTrace` holds, ANY forged bridged Shape-17 root whose witness table satisfies
`Blake3BindingOn tbl`, whose kind-0 leaf is forged, and whose decoded statement fails
`sem.DynamicLinkValid s` genuinely triggers `PcdDynamicLinkRootFails` (via
`PcdAggrNonLeafCtx.ofCanonicalForged`)! -/
theorem pcdDynamicLinkRootFails_of_forged_root
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {s : Ix.DynamicLink.DynamicLinkStatement}
    {allowedDig outDig : StarkWire.Digest32Words}
    {tbl : List ByteArray} {tW : AggregatePure.AggrTreeWitness}
    (hB : AggregateSpec.Blake3BindingOn tbl)
    (hMon : sem.residualMonoid = Ix.Cert.Aggr.kResidualMonoid)
    (hRoot : PcdRootAggrClaims n₀ allowedDig outDig)
    (hok : AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1)
    (hcov : AggregateSpec.AggrTreeCovered tbl tW)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible tW)
    (hLeaves : PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW)
    (hForgedLeaf : ∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
        (dig : StarkWire.Digest32Words),
        AggregateSpec.TreeUsesChild tW w ∧
        AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig ∧
        ∀ dd : Digest16, digest32OfDigest8 dd = dig → ¬ IxVMVSetFullLeafConclusion hΩ dd)
    (hStmt : (AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outDig = .dynamicLinkStmt s)
    (hBad : ¬ sem.DynamicLinkValid s) :
    PcdDynamicLinkRootFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l := by
  obtain ⟨w, ap, dig, hUse, hChild, hNoConc⟩ := hForgedLeaf
  have hNotHold : ¬ TreeLeafConclusionsHold hΩ allowedDig (AggregateSpec.TreeUsesChild tW) := by
    intro hHold
    obtain ⟨dd, hDig, hConc⟩ := hHold hUse hChild
    exact hNoConc dd hDig hConc
  exact ⟨s, allowedDig, outDig, tbl, tW,
    PcdAggrNonLeafCtx.ofCanonicalForged hB hMon hNotHold,
    hRoot, hok, hcov, hadm, hLeaves, ⟨w, ap, dig, hUse, hChild⟩, hStmt,
    fun hGood => hBad hGood.2.2.2.1⟩

/-- **Constructive Forged-Root Refutability Control (Shape 16 `Catalog`, ZERO `ctxNL` Hypothesis):**
ANY forged Shape-16 catalog root with `Blake3BindingOn tbl`, a forged kind-0 leaf in `tW`, and an
unsound member element genuinely triggers `PcdCatalogRootFails`! -/
theorem pcdCatalogRootFails_of_forged_root
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop}
    {b₀ x₀ : _root_.Address} {S₀ Ax₀ : _root_.Address → Prop}
    {allowedDig outDig : StarkWire.Digest32Words}
    {tbl : List ByteArray} {tW : AggregatePure.AggrTreeWitness}
    (hB : AggregateSpec.Blake3BindingOn tbl)
    (hMon : sem.residualMonoid = Ix.Cert.Aggr.kResidualMonoid)
    (hRoot : PcdRootAggrClaims n₀ allowedDig outDig)
    (hok : AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1)
    (hcov : AggregateSpec.AggrTreeCovered tbl tW)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible tW)
    (hLeaves : PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW)
    (hForgedLeaf : ∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
        (dig : StarkWire.Digest32Words),
        AggregateSpec.TreeUsesChild tW w ∧
        AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig ∧
        ∀ dd : Digest16, digest32OfDigest8 dd = dig → ¬ IxVMVSetFullLeafConclusion hΩ dd)
    (hStmt : (AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outDig = .catalogStmt members)
    (hMem : members (b₀, S₀, Ax₀)) (hSx : S₀ x₀) (hBad : ¬ ValidElem b₀ Ax₀ x₀) :
    PcdCatalogRootFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l := by
  obtain ⟨w, ap, dig, hUse, hChild, hNoConc⟩ := hForgedLeaf
  have hNotHold : ¬ TreeLeafConclusionsHold hΩ allowedDig (AggregateSpec.TreeUsesChild tW) := by
    intro hHold
    obtain ⟨dd, hDig, hConc⟩ := hHold hUse hChild
    exact hNoConc dd hDig hConc
  exact ⟨members, allowedDig, outDig, tbl, tW,
    PcdAggrNonLeafCtx.ofCanonicalForged hB hMon hNotHold,
    hRoot, hok, hcov, hadm, hLeaves, hStmt,
    fun hGood => hBad (hGood.2.2.2.1 b₀ S₀ Ax₀ hMem x₀ hSx)⟩

/-- **Constructive Forged-Root Refutability Control (Shape 18 Linked `CheckEnv`, ZERO `ctxNL` Hypothesis):**
ANY forged Shape-18 linked `CheckEnv` root with `Blake3BindingOn tbl`, a forged kind-0 leaf in `tW`,
and an unsound subject element genuinely triggers `PcdLinkedCheckEnvRootFails`! -/
theorem pcdLinkedCheckEnvRootFails_of_forged_root
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {b₀ x₀ : _root_.Address} {S₀ Ax₀ : _root_.Address → Prop}
    {Linked₀ : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {allowedDig outDig : StarkWire.Digest32Words}
    {tbl : List ByteArray} {tW : AggregatePure.AggrTreeWitness}
    (hB : AggregateSpec.Blake3BindingOn tbl)
    (hMon : sem.residualMonoid = Ix.Cert.Aggr.kResidualMonoid)
    (hRoot : PcdRootAggrClaims n₀ allowedDig outDig)
    (hok : AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1)
    (hcov : AggregateSpec.AggrTreeCovered tbl tW)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible tW)
    (hLeaves : PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW)
    (hForgedLeaf : ∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
        (dig : StarkWire.Digest32Words),
        AggregateSpec.TreeUsesChild tW w ∧
        AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig ∧
        ∀ dd : Digest16, digest32OfDigest8 dd = dig → ¬ IxVMVSetFullLeafConclusion hΩ dd)
    (hStmt : (AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outDig =
      .checkEnv (.linked b₀) S₀ (fun _ => False) Ax₀ (fun _ => False) Linked₀)
    (hSx : S₀ x₀) (hBad : ¬ ValidLinked b₀ Ax₀ Linked₀ x₀) :
    PcdLinkedCheckEnvRootFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l := by
  obtain ⟨w, ap, dig, hUse, hChild, hNoConc⟩ := hForgedLeaf
  have hNotHold : ¬ TreeLeafConclusionsHold hΩ allowedDig (AggregateSpec.TreeUsesChild tW) := by
    intro hHold
    obtain ⟨dd, hDig, hConc⟩ := hHold hUse hChild
    exact hNoConc dd hDig hConc
  exact ⟨b₀, S₀, Ax₀, Linked₀, allowedDig, outDig, tbl, tW,
    PcdAggrNonLeafCtx.ofCanonicalForged hB hMon hNotHold,
    hRoot, hok, hcov, hadm, hLeaves, hStmt,
    fun hGood => hBad (hGood.2.2.2 x₀ hSx)⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.treeLeafConclusionsHold_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms treeLeafConclusionsHold_of_not_fullFails

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.extractPinnedAggrTree_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extractPinnedAggrTree_of_not_fullFails

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.not_pcdCompiledLeafShardedCoherentRootFails_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdCompiledLeafShardedCoherentRootFails_of_not_fullFails

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.pcdDynamicLinkRootFails_of_forged_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdDynamicLinkRootFails_of_forged_root

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.pcdCatalogRootFails_of_forged_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdCatalogRootFails_of_forged_root

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.pcdLinkedCheckEnvRootFails_of_forged_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdLinkedCheckEnvRootFails_of_forged_root

end Refine.EndToEnd.CompiledIxVMAggrE2E

namespace Refine.EndToEnd.CompiledIxVMAggrExtract

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor)
open Ix.Cert.ProgramBridge
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.Wire (Key)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Refine.EndToEnd.CompiledPcd Refine.EndToEnd.CompiledIxVMAggrE2E

universe u

open private aggr_not_vm from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExtract

variable {kA : Key} {idxA : ℕ} {source : Generic.Source Fp} {entry : String}

/-- Positive result of extraction. The witness, its branch structure and all
leaf conclusions occur in the result, never as premises of a failure event. -/
def Extracted (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (kA kV : Key) (idxA idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode) (d : ℕ) : Prop :=
  ∃ ad od t, BoundClaim idxA n₀ ad od ∧ verifyAggregateRoot ad od t = 1 ∧
    SubtreesAccepted ad t ∧ PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l ad t ∧
    TreeLeafConclusionsHold hΩ ad (TreeUsesChild t)

open Ix.Cert.Aggr.RecursionPinnedTight
open Cryptix.CertiFRI Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.IxVMBridge (callableIndexFast)
open IxCCAiur.IxVM.CompiledChain (VerifiedIxVMProgramFields16BoundedWithCap rootChecksFields16B)

/-- Load-bounded extraction for a compiled aggregator above a per-chip IxVM.
The child knowledge hypothesis concerns *local* executions and the wire layout
at each inner node. The probability bound charges the root once and each
level once. The event is confined to completed trees within the depth budget.
It does not assert semantic soundness of non-leaf shapes. -/
theorem extract_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    {K ι : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {R : RecSystem ByteAns ByteNode} {wt : ι → DomainSep.KeyedInput → ℕ}
    {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℕ → ℝ}
    (h₀ : RootKnowledgeAfterLoad setup R wt κ₀)
    (hK : ChildKnowledgeAfter setup R Class (IsVmNode kA kV)
      (VmChildStatementWithCap rowCap kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
        idxV)
      (Witnessed source entry kA kV idxA idxV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    {W : ι → ℕ} (root : K × A → ByteNode) (hcl : Class A adv root)
    (hW : LoadBounded wt W A adv root) (depth : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → IsAggrNode kA kV n →
        Witnessed source entry kA kV idxA idxV n (children l n)) ∧
      (∀ l n, Accepts R.verifier l n → R.Good l n → Valid l n ∧ children l n = R.children l n) ∧
      prob (fun r l => r.2 = true ∧ IsAggrNode kA kV (root r.1) ∧
        Complete kA kV children l (root r.1) depth ∧
        ¬ Extracted hΩ kA kV idxA idxV children l (root r.1) depth)
        (experiment R.verifier (afterSetup setup adv) root) [] ≤
        κ₀ Q W + ∑ k : Fin depth, κ k Q := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, hsound⟩ := compiled_ixvm_leaf_sound_withCap_fromExport_perChip
    Ix.Kernel.VSet.{u} hProg hbV hkV hsV hdecV hfixedV hrootV hpinV
  obtain ⟨Valid, children, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, children, fun l n hv ha => hwit l n hv (aggr_not_vm ha), hgood, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin depth, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt children l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt children l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hA, hd, hbad⟩ => ?_).trans
    (add_le_add (h₀ A adv Q W hQ root hW) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    have hv := (hgood l _ hAcc hG).1
    by_contra hno
    have hall := valid_of_levels (children := children) (Valid := Valid) hv
      (d := depth) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    obtain ⟨a, b, _, he, _⟩ := hwit l _ hv (aggr_not_vm hA)
    obtain ⟨t, ht, hpaths⟩ := extract hA he.step.1
      (fun p m hp hm ha => hwit l m (hall p hp.le m hm) (aggr_not_vm ha)) hd
    refine hbad ⟨a, b, t, he.step.1, ht, subtrees_of_verify ht, hpaths, ?_⟩
    intro ap w dig hu hw
    obtain ⟨p, m, dd, hp, hm, hvm, hc, hdig⟩ := hpaths hu hw
    exact ⟨dd, hdig, ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
      (hsound (hleaf l m (hall p hp m hm) hvm hvm dd hc))⟩
  · exact Or.inl ⟨hacc, hG⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_perChip

end Refine.EndToEnd.CompiledIxVMAggrExtract

namespace Refine.EndToEnd.CompiledIxVMOuterAggrExtract

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey compactSingleOf)
open Ix.Cert.MultiStark Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8V05)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B VerifiedIxVMProgramFields16BoundedWithCap)
open Refine.Outer (OuterMirrorLenientHolds outerVerify_source_sound_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompiledIxVMOuterExtract Refine.EndToEnd.CompiledIxVMAggrExtract
open private Refine.EndToEnd.CompiledIxVMOuterExtract.keyWith_check_of_root
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract

universe u

open Ix.Cert.IxVMBridge (Digest8)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink CheckedBatch unit_call)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound)

open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec
open private lift_path witnessed_of_step from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract

/-- The actual extracted node, with a full recursive tree whenever the depth
bound covers it. The inner claim is decoded from this same node. -/
def Result (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (kA kV : Key) (idxA idxV : Nat) (Valid : Log ByteAns → OuterExtractNode → Prop)
    (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode)
    (ko : Digest) (cp : ByteArray × ByteArray) (d : ℕ) (l : Log ByteAns) : Prop :=
  ∃ m, ch l (.outer ko cp) = [.inner m] ∧ Valid l (.inner m) ∧
    OuterCompactStepWitnessed pre cp m ∧
    (IsAggrNode kA kV m →
      (∃ ad od, BoundClaim idxA m ad od) ∧
      (Complete kA kV (projectInnerCh ch) l m d →
        Extracted hΩ kA kV idxA idxV (projectInnerCh ch) l m d))

theorem result_of_levels (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {source : Generic.Source Fp} {entry : String} {kA kV : Key} {idxA idxV : Nat}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray} {d : Nat} {l : Log ByteAns}
    (hall : ∀ p n, p.length ≤ 1 + d → nodeAt ch l (.outer ko cp) p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → OuterExtractLeaf kA kV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n)
    (hwit : ∀ l' n, Valid l' n → ¬ OuterExtractLeaf kA kV n →
      LocalStep pre source entry kA kV idxA idxV n (ch l' n)) :
    Result hΩ pre kA kV idxA idxV Valid ch ko cp d l := by
  obtain ⟨m, hm, hstep⟩ := hwit l (.outer ko cp) (hall [] _ (by simp) rfl) (by simp [OuterExtractLeaf])
  have hv : ∀ p n, p.length ≤ d → nodeAt (projectInnerCh ch) l m p = some n →
      Valid l (.inner n) := by
    intro p n hp hn
    obtain ⟨q, hq, hnode⟩ := lift_path hn
    refine hall (0 :: q) _ (by simp; omega) ?_
    simp only [nodeAt, hm, List.getElem?_cons_zero]
    exact hnode
  have ha : ∀ p n, p.length ≤ d → nodeAt (projectInnerCh ch) l m p = some n →
      IsAggrNode kA kV n → Witnessed source entry kA kV idxA idxV n (projectInnerCh ch l n) := by
    intro p n hp hn hag
    have hnl : ¬ IsVmNode kA kV n := fun h => by cases hag.symm.trans h
    obtain ⟨ns, hns, hw⟩ := hwit l (.inner n) (hv p n hp hn) hnl hag
    unfold projectInnerCh
    rw [hns]
    simpa using witnessed_of_step hw
  refine ⟨m, hm, hv [] m (by simp) rfl, hstep, fun hag => ?_⟩
  obtain ⟨ad, od, _, he, _⟩ := ha [] m (by simp) rfl hag
  refine ⟨⟨ad, od, he.step.1⟩, fun hd => ?_⟩
  obtain ⟨t, ht, hpaths⟩ := CompiledIxVMAggrExtract.extract hag he.step.1
    (fun p n hp => ha p n hp.le) hd
  refine ⟨ad, od, t, he.step.1, ht, subtrees_of_verify ht, hpaths, ?_⟩
  intro ap w dig hu hw
  obtain ⟨p, n, dd, hp, hn, hvm, hc, hdig⟩ := hpaths hu hw
  have hvalid : CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n :=
    hleaf l (.inner n) (hv p n hp hn) hvm
  exact ⟨dd, hdig, hvalid hvm dd hc⟩

/-- Recover the exact inner VK and claim, or exhibit a second preimage against
one of those two particular strings. The statement for the actual extracted
tree in `Result` does not depend on excluding this second preimage. -/
theorem Result.known_target {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {kA kV : Key} {idxA idxV : Nat} {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray} {d : Nat} {l : Log ByteAns}
    (h : Result hΩ pre kA kV idxA idxV Valid ch ko cp d l)
    {rA : Digest} (hkey : kA.preprocessedCommit = some #[rA])
    {cb : ByteArray} (hlen : cb.size < 2 ^ 35)
    (hcl : batchClaimsFp (pre cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
         List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure cb)))]) :
    (∃ m, ch l (.outer ko cp) = [.inner m] ∧ m.1 = encodeKey kA ∧ m.2.1 = cb ∧
      IsAggrNode kA kV m ∧ (∃ ad od, BoundClaim idxA m ad od) ∧
      (Complete kA kV (projectInnerCh ch) l m d →
        Extracted hΩ kA kV idxA idxV (projectInnerCh ch) l m d)) ∨
    (∃ x, x ≠ encodeKey kA ∧
      _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) ∨
    (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb) := by
  obtain ⟨m, hm, _, hstep, htree⟩ := h
  rcases outerCompactStepWitnessed_knownTarget hstep hlen hcl with ⟨hk, hc, _⟩ | hcol
  · have ha := (isAggrNode_of_eq_encodeKey (kV := kV) (n := m) hkey hk).1
    exact Or.inl ⟨m, hm, hk, hc, ha, htree ha⟩
  · exact Or.inr hcol

open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.Wire (ZkKey encodeZkKey)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Refine.Outer (outerVerify_zk_source_sound_bits_123_7_closed)
open private Refine.EndToEnd.CompiledIxVMOuterExtract.zkKeyWith_check_of_root
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract

/-- Single transparent proof, with the per-chip leaf bridge and one knowledge charge for each level. -/
theorem transparent_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {source : Generic.Source Fp} {entry : String} {kA : Key} {idxA : Nat}
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true) :
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
    fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
  ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
        OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
    let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
    ∀ (children : Log ByteAns → OuterExtractNode → List OuterExtractNode)
      (calls : Log ByteAns → OuterExtractNode → OuterExtractNode → Log ByteAns),
      let R := outerExtractRecSystem specO hvO children calls
      ∀ (Class : AdversaryClass ByteAns Digest OuterExtractNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specO.setupO R Class
        (OuterExtractLeaf kA kV)
        (OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV)
        (LocalStep preambleOf source entry kA kV idxA idxV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (output : A → ByteArray × ByteArray),
        Class A (fun ko => adv (specO.vkBytesO ko)) (fun p => .outer p.1 (output p.2)) →
        ∀ d : ℕ,
        let workO : ℝ := (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → OuterExtractNode → Prop)
          (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode),
          (∀ l n, Valid l n → ¬ OuterExtractLeaf kA kV n →
            LocalStep preambleOf source entry kA kV idxA idxV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ OuterExtractLeaf kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ Result hΩ preambleOf kA kV idxA idxV Valid ch out.1.1 (output out.1.2) d l)
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) []
          p ≤ workO / 2 ^ 124 + ∑ k : Fin (1 + d), κ k Q := by
  intro TV NTO NO preambleOf
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, hsound⟩ := compiled_ixvm_leaf_sound_withCap_fromExport_perChip
    Ix.Kernel.VSet.{u} hProg hbV hkV hsV hdecV hfixedV hrootV hpinV
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  refine ⟨vO, hvO, ?_⟩
  intro specO children calls R Class κ hCK A adv Q WO hQ hWO output hCl d workO
  have hdecO : ∀ e, decodeKey (encodeKey (keyWith keyO e)) = some (keyWith keyO e) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwO)
      (Refine.EndToEnd.CompiledIxVMOuterExtract.keyWith_check_of_root hrootO hckO default)
  have hsysO' : ∀ e, (keyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesUnpinnedBase.toSystem_keyWith hsysO hrootO
  have hOuter124 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.outer out.1.1 (output out.1.2)))
        (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
          (fun p => .outer p.1 (output p.2))) [] ≤ workO / 2 ^ 124 := by
    have hraw := hSound A adv Q WO hQ hWO output
    have hcap : prob (fun out l =>
        specO.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specO.OuterStmt out.1.1 (output out.1.2))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => specO.attemptO p.1 (output p.2))) [] ≤
      min 1 (tightBound 1 NTO NO
        (Pf.bounds.shards * shardQueriesPrunedSponge sysO Pf.bounds.toBounds 32) Q WO) :=
      le_min (prob_le_one _ _ _) hraw
    exact hcap.trans (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q WO)
  have hLeafValid : ∀ n, OuterExtractLeaf kA kV n →
      OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn =>
      exact fun hvm dd hc => ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (hsound (hH hvm dd hc))
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
        (fun p => .outer p.1 (output p.2))) [] r l →
      specO.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => outerTransparent_outcome_accepts_implies_true hdecO hsysO' hvO adv output hout hAcc
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun valid children' n _ l => match n with
        | .outer ko cp => ¬ Result hΩ preambleOf kA kV idxA idxV valid children' ko cp d l
        | .inner _ => False)
      (1 + d)
      (fun _ _ _ n hall hleaf hwit _ => by
        cases n with
        | outer ko cp => exact fun h => h (result_of_levels hΩ hall hleaf hwit)
        | inner _ => exact id)
      (fun ko => adv (specO.vkBytesO ko)) (fun ko => hQ (specO.vkBytesO ko))
      (fun p => .outer p.1 (output p.2)) hCl
      (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
      hOuter124 hAccTrue
  exact ⟨Valid, ch, hW, hG, hL, hProb⟩

/-- Single zk proof, with the per-chip leaf bridge and one knowledge charge for each level. -/
theorem zk_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {source : Generic.Source Fp} {entry : String} {kA : Key} {idxA : Nat}
    {rowCap : Nat} {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV pcV.cert)
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip sourceV entryV groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true) :
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
  let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
    fun cp => (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble
  ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NTO + NO) vO),
    let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
    ∀ (children : Log ByteAns → OuterExtractNode → List OuterExtractNode)
      (calls : Log ByteAns → OuterExtractNode → OuterExtractNode → Log ByteAns),
      let R := outerExtractRecSystem specO hvO children calls
      ∀ (Class : AdversaryClass ByteAns Digest OuterExtractNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter specO.setupO R Class
        (OuterExtractLeaf kA kV)
        (OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV)
        (LocalStep preambleOf source entry kA kV idxA idxV) κ →
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ (output : A → ByteArray × ByteArray),
        Class A (fun ko => adv (specO.vkBytesO ko)) (fun p => .outer p.1 (output p.2)) →
        ∀ d : ℕ,
        let workO : ℝ := (((NTO + Q) + (NTO + NO) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → OuterExtractNode → Prop)
          (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode),
          (∀ l n, Valid l n → ¬ OuterExtractLeaf kA kV n →
            LocalStep preambleOf source entry kA kV idxA idxV n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ OuterExtractLeaf kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ Result hΩ preambleOf kA kV idxA idxV Valid ch out.1.1 (output out.1.2) d l)
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
              (fun p => specO.attemptO p.1 (output p.2))) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin (1 + d), κ k Q := by
  intro TV NTO NO preambleOf
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, hsound⟩ := compiled_ixvm_leaf_sound_withCap_fromExport_perChip
    Ix.Kernel.VSet.{u} hProg hbV hkV hsV hdecV hfixedV hrootV hpinV
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  refine ⟨vO, hvO, ?_⟩
  intro specO children calls R Class κ hCK A adv Q hQ output hCl d workO
  have hckDef : (KeygenZk.zkKeyWith keyO default).check = true :=
    Refine.EndToEnd.CompiledIxVMOuterExtract.zkKeyWith_check_of_root hrootO hckO default
  have hsysO' : ∀ e, (KeygenZk.zkKeyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesZkSingleImported.toSystem_zkKeyWith hsysO hrootO
  have hOuter1237 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.outer out.1.1 (output out.1.2)))
        (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
          (fun p => .outer p.1 (output p.2))) [] ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hSound A adv Q hQ output
  have hLeafValid : ∀ n, OuterExtractLeaf kA kV n →
      OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn =>
      exact fun hvm dd hc => ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
        (hsound (hH hvm dd hc))
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
        (fun p => .outer p.1 (output p.2))) [] r l →
      specO.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => outerZk_outcome_accepts_implies_true hwO hrwO hmlO hckDef hsysO' hvO adv output hout hAcc
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun valid children' n _ l => match n with
        | .outer ko cp => ¬ Result hΩ preambleOf kA kV idxA idxV valid children' ko cp d l
        | .inner _ => False)
      (1 + d)
      (fun _ _ _ n hall hleaf hwit _ => by
        cases n with
        | outer ko cp => exact fun h => h (result_of_levels hΩ hall hleaf hwit)
        | inner _ => exact id)
      (fun ko => adv (specO.vkBytesO ko)) (fun ko => hQ (specO.vkBytesO ko))
      (fun p => .outer p.1 (output p.2)) hCl
      (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
      hOuter1237 hAccTrue
  exact ⟨Valid, ch, hW, hG, hL, hProb⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Result.known_target

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transparent_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zk_perChip

end Refine.EndToEnd.CompiledIxVMOuterAggrExtract

namespace Refine.EndToEnd.CompiledIxVMAggrChecks

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Refine.EndToEnd.CompiledIxVMOuterExtract Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec

variable {kA kV : Key} {idxA idxV : Nat} {n : ByteNode}
  {l : Log ByteAns} {d : Nat}

open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark

universe u

/-- Apply the finite frontier check to the actual child list in the
single-outer-proof result. This consumes the completion implication and
returns a checked tree with all of its IxVM leaf conclusions. -/
theorem outer_of_frontier {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {ko : Digest} {cp : ByteArray × ByteArray}
    (result : CompiledIxVMOuterAggrExtract.Result hΩ pre kA kV idxA idxV Valid ch ko cp d l)
    (pins : checkKeys kA kV = true)
    (observed : ch l (.outer ko cp) = [.inner n]) (root : n.1 = encodeKey kA)
    (h : checkFrontier (encodeKey kV) (projectInnerCh ch l) d n = true) :
    OuterCompactStepWitnessed pre cp n ∧
      Extracted hΩ kA kV idxA idxV (projectInnerCh ch) l n d := by
  obtain ⟨m, hm, _, hw, he⟩ := result
  cases hm.symm.trans observed
  exact ⟨hw, (he (aggr_of_key pins root)).2 (complete_of_frontier pins h)⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_of_frontier

end Refine.EndToEnd.CompiledIxVMAggrChecks

namespace Refine.EndToEnd.CompiledIxVMDlcWitness

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open IxCCAiur.Frontend.CompiledEndToEnd (FrontendIxVMComposedConclusion)
open Refine.EndToEnd.CompiledIxVMAggrE2E Refine.EndToEnd.CompiledIxVMDlcOuterE2E

universe u

/-- **Root- & Leaf-Linked Concrete `FibCert` (`K1.fib`) Shape-17 Failure Disjunct
(`PcdFibDlcRootFails`):**
binds an adversary-supplied bridged/leaf-bearing Shape-17 aggregation tree `tW` directly to `n₀.2.1`
(`PcdRootAggrClaims`) and depth-`≤ d` kind-0 compiled-IxVM leaves (`PcdAggrTreeLeavesInPcd`), and
folds the concrete `FibCert` specialization (`s.circuit.vkDigest = vkDigest`,
`s.circuit.entryIdx = fibDlcEntryIdx`, exact `fibDlcEncodeEval x y` decoding, and
`y.val = K1.fib x.val`) directly inside the root-linked predicate — eliminating BOTH disconnected
`∨ False` disjuncts! -/
def PcdFibDlcRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  let sem := fibDlcAggrSemantics vkDigest
  ∃ (s : Ix.DynamicLink.DynamicLinkStatement)
    (allowedDig outDig : StarkWire.Digest32Words)
    (tbl : List ByteArray) (tW : AggregatePure.AggrTreeWitness)
    (ctxNL : PcdAggrNonLeafCtx hΩ sem fibDlcBatchClaim allowedDig tbl (AggregateSpec.TreeUsesChild tW)),
    PcdRootAggrClaims n₀ allowedDig outDig ∧
    AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1 ∧
    AggregateSpec.AggrTreeCovered tbl tW ∧
    AggregateSpec.AllTreeChildrenPinnedAdmissible tW ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW ∧
    (∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
       (dig : StarkWire.Digest32Words),
       AggregateSpec.TreeUsesChild tW w ∧
       AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig) ∧
    ctxNL.dec.stmtOfDigest outDig = .dynamicLinkStmt s ∧
    ¬ (Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem fibDlcBatchClaim (.dynamicLinkStmt s)) ∧
       _root_.Aggr.AggrDerivation19 sem fibDlcBatchClaim (.dynamicLinkStmt s) ∧
       _root_.Aggr.AggrNodeHolds sem (.dynamicLinkStmt s) ∧
       sem.DynamicLinkValid s ∧
       s.circuit.vkDigest = vkDigest ∧
       s.circuit.entryIdx = fibDlcEntryIdx ∧
       (∃ x y : FibG,
         s.expectedMultiStarkClaim = fibDlcEncodeEval x y ∧
         y.val = K1.fib x.val) ∧
       (∀ x y : FibG,
         s.expectedMultiStarkClaim = fibDlcEncodeEval x y →
         y.val = K1.fib x.val) ∧
       (∀ (α β : Type) (encode : α → β → Array UInt64) (R : α → β → Prop) (x : α) (y : β),
         encode x y = s.expectedMultiStarkClaim →
         Ix.DynamicLink.EvalSound (fibDlcTraceRelation vkDigest) s.circuit.vkDigest
           s.circuit.entryIdx encode R →
         R x y) ∧
       (∀ (α : Type) (encode : α → Array UInt64) (P : α → Prop) (x : α),
         encode x = s.expectedMultiStarkClaim →
         Ix.DynamicLink.PropSound (fibDlcTraceRelation vkDigest) s.circuit.vkDigest
           s.circuit.entryIdx encode P →
         P x))

/-- Pointwise equivalence between folded `PcdFibDlcRootFails` and `PcdDynamicLinkRootFails`
instantiated at `(fibDlcTraceRelation vkDigest, fibDlcAggrSemantics vkDigest, fibDlcBatchClaim)`. -/
theorem pcdFibDlcRootFails_iff_dynamicLinkRootFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) :
    PcdFibDlcRootFails hΩ vkDigest kA kV idxV ch n₀ d l ↔
    PcdDynamicLinkRootFails hΩ
      (fibDlcTraceRelation vkDigest) (fibDlcAggrSemantics vkDigest) fibDlcBatchClaim
      kA kV idxV ch n₀ d l := by
  constructor
  · rintro ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, hNotFib⟩
    refine ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, fun ⟨⟨t⟩, hDeriv, hHolds, hValid, hEval, hProp⟩ => ?_⟩
    obtain ⟨hVk, hIdx, x₀, y₀, hEnc₀, hFib₀⟩ := fibDlc_pinnedTree_extract_stmt vkDigest t
    refine hNotFib ⟨⟨t⟩, hDeriv, hHolds, hValid, hVk, hIdx, ⟨x₀, y₀, hEnc₀, hFib₀⟩, ?_, hEval, hProp⟩
    intro x y hEnc
    obtain ⟨rfl, rfl⟩ := fibDlcEncodeEval_inj (hEnc₀.symm.trans hEnc)
    exact hFib₀
  · rintro ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, hNotDL⟩
    exact ⟨s, allowedDig, outDig, tbl, tW, ctxNL, hRoot, hok, hcov, hadm, hLeaves, hBridged,
      hStmt, fun ⟨ht, hDeriv, hHolds, hValid, _, _, _, _, hEval, hProp⟩ =>
        hNotDL ⟨ht, hDeriv, hHolds, hValid, hEval, hProp⟩⟩

/-- **Root-Linkage Control (`not_pcdFibDlcRootFails_empty_claims`):**
a PCD root with empty claims bytes (`n₀.2.1 = ByteArray.empty`) CANNOT satisfy
`PcdFibDlcRootFails`. -/
theorem not_pcdFibDlcRootFails_empty_claims (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hEmpty : n₀.2.1 = ByteArray.empty) :
    ¬ PcdFibDlcRootFails hΩ vkDigest kA kV idxV ch n₀ d l := by
  rintro ⟨_, _, _, _, _, _, hRoot, _, _, _, _, _, _, _⟩
  exact not_pcdRootAggrClaims_empty hEmpty hRoot

/-- **Constructive Forged-Root Refutability Control (`pcdFibDlcRootFails_of_forged_fib_5_6`,
ZERO `ctxNL` Hypothesis):**
on concrete `FibCert` (`fibDlcAggrSemantics vkDigest`), ANY forged bridged Shape-17 root
claiming false `fib 5 = 6` (`fibDlcBridgedStmt vkDigest 5 6 bridge`) over a finite witness table
satisfying `Blake3BindingOn tbl` with a forged kind-0 leaf in `tW` constructively triggers
`PcdFibDlcRootFails` (refuting `∨ False` directly on `fib 5 = 6`)! -/
theorem pcdFibDlcRootFails_of_forged_fib_5_6 (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (vkDigest : _root_.Address) (bridge : Ix.DynamicLink.BridgeBinding)
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {allowedDig outDig : StarkWire.Digest32Words}
    {tbl : List ByteArray} {tW : AggregatePure.AggrTreeWitness}
    (hB : AggregateSpec.Blake3BindingOn tbl)
    (hRoot : PcdRootAggrClaims n₀ allowedDig outDig)
    (hok : AggregatePure.verifyAggregateRoot allowedDig outDig tW = 1)
    (hcov : AggregateSpec.AggrTreeCovered tbl tW)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible tW)
    (hLeaves : PcdAggrTreeLeavesInPcd kA kV idxV ch n₀ d l allowedDig tW)
    (hForgedLeaf : ∃ (w : AggregatePure.ChildProofWitness) (ap : AggregatePure.AllowedParams)
        (dig : StarkWire.Digest32Words),
        AggregateSpec.TreeUsesChild tW w ∧
        AggregateSpec.ChildDigestAccepted 0 ap allowedDig w dig ∧
        ∀ dd : Digest16, IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 dd = dig →
          ¬ IxVMVSetFullLeafConclusion hΩ dd)
    (hStmt : (AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outDig =
      .dynamicLinkStmt (fibDlcBridgedStmt vkDigest 5 6 bridge)) :
    PcdFibDlcRootFails hΩ vkDigest kA kV idxV ch n₀ d l := by
  obtain ⟨w, ap, dig, hUse, hChild, hNoConc⟩ := hForgedLeaf
  have hNotHold : ¬ TreeLeafConclusionsHold hΩ allowedDig (AggregateSpec.TreeUsesChild tW) := by
    intro hHold
    obtain ⟨dd, hDig, hConc⟩ := hHold hUse hChild
    exact hNoConc dd hDig hConc
  exact
    ⟨fibDlcBridgedStmt vkDigest 5 6 bridge, allowedDig, outDig, tbl, tW,
      PcdAggrNonLeafCtx.ofCanonicalForged hB rfl hNotHold,
      hRoot, hok, hcov, hadm, hLeaves, ⟨w, ap, dig, hUse, hChild⟩, hStmt,
      fun hGood =>
        (by decide : (6 : FibG).val ≠ K1.fib (5 : FibG).val)
          (hGood.2.2.2.2.2.2.2.1 (5 : FibG) (6 : FibG)
            (fibDlcBridgedStmt_expectedMultiStarkClaim vkDigest 5 6 bridge))⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.pcdFibDlcRootFails_iff_dynamicLinkRootFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdFibDlcRootFails_iff_dynamicLinkRootFails

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.not_pcdFibDlcRootFails_empty_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdFibDlcRootFails_empty_claims

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcWitness.pcdFibDlcRootFails_of_forged_fib_5_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdFibDlcRootFails_of_forged_fib_5_6

end Refine.EndToEnd.CompiledIxVMDlcWitness
