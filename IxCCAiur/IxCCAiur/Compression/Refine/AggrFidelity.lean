import IxCCAiur.Compression.AggrFidelityCore
import IxCCAiur.Compression.Refine.Aggr.FixedTraversalRel
import IxCCAiur.Compression.Refine.AggrTreePinned

/-! # Bound `FixedTraversalRel` & `verifyAggregateRoot` Aggregation Content-Fidelity Capstones (`IxCCAiur.Compression.Refine.AggrFidelity`)

Thin `IxCCAiurRefine` wrapper over `IxCCAiur.Compression.AggrFidelityCore`, connecting the
TCB-disjoint tree-order fold core (`aggregate_fidelity_of_inorder_stored`, `_stored_VSet`,
`aggregate_fidelity_verifyAggregateRoot_pure`) to:
1. **`FixedTraversalRel` (`FixedLeafEntryBound`, `aggregate_fidelity`, `aggregate_fidelity_VSet`):**
   couples `FixedTraversalRel.TreeSummaryValidRel`, `TreeRel`, `IsCheckEnvJoinTree`, and
   `fixedTraversal_checkEnv_inorder_discharged` with explicit cryptographic & seed binding
   (`FixedLeafEntryBound`) tying every `entryOf lf` to `lf.1` (claim digest), `lf.2` (`ByteNode`
   verifying key `kb` and serialized Multi-STARK claims stream), `sum.preimages` (proving exact
   unique claim-preimage identity under `Blake3BindingOn`), and `e.r.seeds` (concluding concrete
   `X.find?`-backed `AddrStoredInEnv` with zero arbitrary `InEnv` escape hatch).
2. **`AggregatePure.verifyAggregateRoot` (`aggregate_fidelity_verifyAggregateRoot`):**
   extracts `leaves := aggrTreeCheckEnvLeaves outClaimDigest t` directly from `t` and
   `outClaimDigest`, derives `_root_.Aggr.InorderDischarged` directly from
   `verifyAggregateRoot allowedDigest outClaimDigest t = 1` + `AggrTreeCovered tbl t` +
   `IsCheckEnvAggrTree t` (zero caller-supplied `hOrd` / `leaves` / `subj` / `asm` / `rootS` /
   `rootA` / `InEnv`), binds every leaf entry via `AggrTreeLeafEntryBound`, and yields either a
   concrete `Blake3CollisionWitness tbl` or BOTH full 19-shape `PinnedAcceptedAggrTree`
   acceptance AND full owned-only advice-free content fidelity on `aggrEnv` with concrete
   `AddrStoredInEnv` root subject storage. -/

set_option autoImplicit false

namespace IxCCAiur.Compression.Refine.AggrFidelity

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.VerifySemantics IxCCAiur.IxVM.ConditionalSound IxCCAiur.IxVM.PartitionGlue
open IxCCAiur.IxVM.Fidelity
open IxCCAiur.Compression.AggrFidelityCore
open Refine.Aggr.FixedTraversalRel
open Refine.Aggr (keyDigest)
open Refine.Aggr.FixedAllowed (params)
open Refine.Aggr.FixedPairRel (NoZeroMerkleOn)
open Refine.Range (Collision)
open Ix.Cert.Aggr.Recursion (ByteNode)
open MultiStark.FixedIxvmKey (FlatIxvmTables)

export IxCCAiur.Compression.AggrFidelityCore (
  aggrEnv aggrEnv_nil aggrEnv_singleton aggrEnv_append aggrEnv_snoc
  kernelLeaves VerifiedLeafEntry
  digestWordsOfDigest32Words digest32WordsOfDigestWords
  digestWordsOfDigest32Words_ofDigestWords digest32WordsOfDigestWords_ofDigest32Words
  digestWordsOfDigest32Words_inj digestWordsOfDigest32Words_packDigest_blake3HashBytes
  blake3PureWords_eq_digestWordsOfAddress_blake3Pure claimBytes_unique_in_table
  AddrStoredInEnv not_addrStoredInEnv_empty addrStoredInEnv_exists_find
  addrStoredInEnv_mono addrStoredInEnv_of_leafSeed
  AggrOwnedFidelity aggrOwnedFidelity_empty aggrOwnedFidelity_mono_leaves
  AggrStateValid aggrStateValid_empty
  primEnableValidND_of_binding_entry aggr_step_fidelity
  aggregate_fidelity_of_inorder aggregate_fidelity_of_inorder_via_treeOrder
  aggregate_fidelity_of_inorder_VSet
  aggregate_fidelity_of_inorder_stored aggregate_fidelity_of_inorder_stored_VSet
  extractLeafChildDigest extractLeafChildDigest_of_accepted
  aggrStmtSubjects aggrStmtAssumptions IsCheckEnvAggrTree aggrTreeCheckEnvLeaves
  aggrTreeCheckEnvLeaves_child_uses aggrTreeWitness_toJoinTree aggrTreeWitness_inorderDischarged
  AggrTreeLeafEntryBound aggregate_fidelity_verifyAggregateRoot_pure)

universe w u v z

/-- Extract the left-to-right `CheckEnv`-joinable leaf sequence of a `FixedTraversalRel.TreeRel`. -/
def treeLeavesOf {od : StarkWire.Digest32Words} (t : TreeRel od) :
    List (StarkWire.Digest32Words × ByteNode) :=
  t.checkEnvLeaves

/-! ## Section 1: Bound `FixedTraversalRel` Tree-Order Capstones (`aggregate_fidelity`, `_VSet`) -/

/-- **Concrete cryptographic, `ByteNode`, and seed binding for `FixedTraversalRel` leaves:**
ties a `VerifiedLeafEntry` `e` directly to `lf = (lf.1, lf.2) : Digest32Words × ByteNode`, the
pinned IxVM leaf verifying key `kb`, entry index `idxV`, and aggregation preimage table `preimages`:
1. `e.d = digestWordsOfDigest32Words lf.1` (together with `e.claim_hash_eq`, forces
   `blake3PureWords e.p.claim = digestWordsOfDigest32Words lf.1`),
2. `byteArrayOfByteList e.p.claim ∈ preimages` (under `Blake3BindingOn preimages`, uniquely
   identifies `e.p.claim` with the claim preimage decoded by `canonicalAggrDecodersOn preimages`),
3. `lf.2.1 = kb` and `∃ d : Digest8, ClaimsFor idxV d lf.2.2.1 ∧ digestWordsOfDigest32Words (digest32OfDigest8 d) = e.d`
   (ties `e.d` directly to the leaf `ByteNode` `lf.2`'s pinned verifying key and serialized claims stream),
4. every subject address decoded by `canonicalAggrDecodersOn preimages` for `lf.1` is one of
   `e.r.seeds` (discharging concrete `X.find?`-backed `AddrStoredInEnv` automatically). -/
structure FixedLeafEntryBound (kb : ByteArray) (idxV : Nat) (preimages : List ByteArray)
    (lf : StarkWire.Digest32Words × ByteNode) (e : VerifiedLeafEntry) : Prop where
  digest_eq : e.d = digestWordsOfDigest32Words lf.1
  claim_in_preimages : byteArrayOfByteList e.p.claim ∈ preimages
  node_vk_eq : lf.2.1 = kb
  node_claims_eq : ∃ d : Ix.Cert.IxVMBridge.Digest8,
    Ix.Cert.IxVMBridge.ClaimsFor idxV d lf.2.2.1 ∧
    digestWordsOfDigest32Words (IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 d) = e.d
  subj_in_seeds : ∀ subjAddr,
    stmtSubjects (AggregateSpec.canonicalAggrDecodersOn preimages) lf.1 subjAddr →
    WireLift.digestWordsOfAddress subjAddr ∈ e.r.seeds

/-- **Main Bound Tree-Order Aggregation Fidelity Capstone (`aggregate_fidelity`):**
over ANY valid `FixedTraversalRel.TreeSummaryValidRel` and `CheckEnv`-joinable `TreeRel od`
with closed root assumptions and leaf entries bound via `FixedLeafEntryBound`, EITHER the tree's
run-hashed byte table exhibits a concrete BLAKE3 collision or zero-Merkle preimage, OR the exact
computable `aggrEnv` over `t.checkEnvLeaves` satisfies full model soundness,
`no_constant_of_False` / `no_constant_of_Empty`, strict owned-only advice-free fidelity across all
leaves (including unique preimage identity `ba = byteArrayOfByteList (entryOf lf).p.claim`), and
concrete `X.find?`-backed root subject storage `AddrStoredInEnv` — with **ZERO `WellFounded Dep`**,
**ZERO `TopoShardOrdered`**, **ZERO `PartitionChannelConsistent`**, and **ZERO arbitrary `InEnv`**. -/
theorem aggregate_fidelity (V : Type w) [SetTheory V]
    {s : Aiur.Generic.Source MultiStark.F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables}
    {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : StarkWire.Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : AggregateSpec.PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (entryOf : (StarkWire.Digest32Words × ByteNode) → VerifiedLeafEntry)
    (hBound : ¬ Collision sum.hashed →
      NoZeroMerkleOn sum.preimages →
      ∀ lf ∈ t.checkEnvLeaves, FixedLeafEntryBound kb idxV sum.preimages lf (entryOf lf))
    (hRootEmpty : ¬ Collision sum.hashed →
      NoZeroMerkleOn sum.preimages →
      ∀ x, ¬ stmtAssumptions (AggregateSpec.canonicalAggrDecodersOn sum.preimages) od x)
    (hBaseStep : ¬ Collision sum.hashed →
      NoZeroMerkleOn sum.preimages →
      ∀ lf ∈ t.checkEnvLeaves, ∀ X₀,
        AggrStateValid V (t.checkEnvLeaves.map (fun l => (entryOf l).r)) X₀ →
        (∀ a, stmtAssumptions (AggregateSpec.canonicalAggrDecodersOn sum.preimages) lf.1 a →
          AddrStoredInEnv (t.checkEnvLeaves.map (fun l => (entryOf l).r)) X₀ a) →
        LeafBase V (entryOf lf).r X₀) :
    Collision sum.hashed ∨
    ¬ NoZeroMerkleOn sum.preimages ∨
    (let rs := t.checkEnvLeaves.map (fun lf => (entryOf lf).r)
     let X := aggrEnv rs
     EnvModelTU V .verified X ∧
     EnvModelT V .verified X ∧
     Nonempty (Ix.Kernel.Model V X) ∧
     ((∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
      (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False)) ∧
     AggrOwnedFidelity rs X ∧
     (∀ lf ∈ t.checkEnvLeaves,
       EnvExtCoherent (entryOf lf).r.env X ∧
       PublicFidelityFull (entryOf lf).r ∧
       blake3PureWords (entryOf lf).p.claim = digestWordsOfDigest32Words lf.1 ∧
       byteArrayOfByteList (entryOf lf).p.claim ∈ sum.preimages ∧
       (∀ ba ∈ sum.preimages,
         StarkWire.packDigest (StarkWire.blake3HashBytes (AggregateSpec.byteArrayToByteList ba)) = lf.1 →
         ba = byteArrayOfByteList (entryOf lf).p.claim) ∧
       ((entryOf lf).r.kind = .eval → LeafEvalMeaning V (entryOf lf).r) ∧
       ((entryOf lf).r.kind = .binding → LeafBindingMeaning V (entryOf lf).r)) ∧
     (∀ subjAddr, stmtSubjects (AggregateSpec.canonicalAggrDecodersOn sum.preimages) od subjAddr →
       AddrStoredInEnv rs X subjAddr)) := by
  by_cases hcol : Collision sum.hashed
  · exact Or.inl hcol
  · by_cases hnz : NoZeroMerkleOn sum.preimages
    · right; right
      have hB := hvSum.blake3BindingOn hcol hnz
      obtain ⟨_, hOrd⟩ :=
        fixedTraversal_checkEnv_inorder_discharged hvSum t hvt hpre hce hcol hnz
      obtain ⟨hMU, hMT, hM, hCons, _, _, _, hFid, hLvs, hRoot⟩ :=
        aggregate_fidelity_of_inorder_stored V entryOf hOrd
          (hRootEmpty hcol hnz)
          (fun lf hlf => (hBound hcol hnz lf hlf).subj_in_seeds)
          (hBaseStep hcol hnz)
      refine ⟨hMU, hMT, hM, hCons, hFid, ?_, hRoot⟩
      intro lf hlf
      obtain ⟨hx, hpub, heval, hbind⟩ := hLvs lf hlf
      have hb := hBound hcol hnz lf hlf
      refine ⟨hx, hpub, (entryOf lf).claim_hash_eq.trans hb.digest_eq, hb.claim_in_preimages,
        (fun ba hba hpack =>
          claimBytes_unique_in_table hB.no_collision hb.digest_eq hb.claim_in_preimages
            ba hba (hvSum.preimagesSize ba hba) hpack),
        heval, hbind⟩
    · exact Or.inr (Or.inl hnz)

/-- **Concrete `VSet.{u}` Bound `FixedTraversalRel` Aggregation Fidelity & `no-False` Capstone
(`aggregate_fidelity_VSet`):**
instantiates `aggregate_fidelity` at `V := Ix.Kernel.VSet.{u}` under `hΩ`, concluding either a
concrete BLAKE3 collision/zero-Merkle witness or full `VSet.{u}` model soundness, owned-only
advice-free fidelity, unique leaf claim-preimage identity, concrete `X.find?`-backed
`AddrStoredInEnv` root subject storage, and `no-False` / `no-Empty` / `no-alias-False`. -/
theorem aggregate_fidelity_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Aiur.Generic.Source MultiStark.F} {kb vkA : ByteArray}
    {ixvmTbl : FlatIxvmTables}
    {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : StarkWire.Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (keyDigest blob) t)
    (hpre : AggregateSpec.PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (entryOf : (StarkWire.Digest32Words × ByteNode) → VerifiedLeafEntry)
    (hBound : ¬ Collision sum.hashed →
      NoZeroMerkleOn sum.preimages →
      ∀ lf ∈ t.checkEnvLeaves, FixedLeafEntryBound kb idxV sum.preimages lf (entryOf lf))
    (hRootEmpty : ¬ Collision sum.hashed →
      NoZeroMerkleOn sum.preimages →
      ∀ x, ¬ stmtAssumptions (AggregateSpec.canonicalAggrDecodersOn sum.preimages) od x)
    (hBaseStep : letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ¬ Collision sum.hashed →
      NoZeroMerkleOn sum.preimages →
      ∀ lf ∈ t.checkEnvLeaves, ∀ X₀,
        AggrStateValid Ix.Kernel.VSet.{u} (t.checkEnvLeaves.map (fun l => (entryOf l).r)) X₀ →
        (∀ a, stmtAssumptions (AggregateSpec.canonicalAggrDecodersOn sum.preimages) lf.1 a →
          AddrStoredInEnv (t.checkEnvLeaves.map (fun l => (entryOf l).r)) X₀ a) →
        LeafBase Ix.Kernel.VSet.{u} (entryOf lf).r X₀) :
    letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Collision sum.hashed ∨
    ¬ NoZeroMerkleOn sum.preimages ∨
    (let rs := t.checkEnvLeaves.map (fun lf => (entryOf lf).r)
     let X := aggrEnv rs
     EnvModelTU Ix.Kernel.VSet.{u} .verified X ∧
     EnvModelT Ix.Kernel.VSet.{u} .verified X ∧
     Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X) ∧
     AggrOwnedFidelity rs X ∧
     (∀ lf ∈ t.checkEnvLeaves,
       EnvExtCoherent (entryOf lf).r.env X ∧
       PublicFidelityFull (entryOf lf).r ∧
       blake3PureWords (entryOf lf).p.claim = digestWordsOfDigest32Words lf.1 ∧
       byteArrayOfByteList (entryOf lf).p.claim ∈ sum.preimages ∧
       (∀ ba ∈ sum.preimages,
         StarkWire.packDigest (StarkWire.blake3HashBytes (AggregateSpec.byteArrayToByteList ba)) = lf.1 →
         ba = byteArrayOfByteList (entryOf lf).p.claim)) ∧
     (∀ subjAddr, stmtSubjects (AggregateSpec.canonicalAggrDecodersOn sum.preimages) od subjAddr →
       AddrStoredInEnv rs X subjAddr) ∧
     (∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
     (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False) ∧
     (∀ pName cvP hint ciT,
       X.find? pName = some (.defnInfo cvP (.const falseName []) hint) →
       cvP.levelParams = [] →
       ciT ∈ X.consts →
       ciT.toConstantVal.type = .const pName [] → False)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  by_cases hcol : Collision sum.hashed
  · exact Or.inl hcol
  · by_cases hnz : NoZeroMerkleOn sum.preimages
    · right; right
      have hB := hvSum.blake3BindingOn hcol hnz
      obtain ⟨_, hOrd⟩ :=
        fixedTraversal_checkEnv_inorder_discharged hvSum t hvt hpre hce hcol hnz
      obtain ⟨hMU, hMT, hM, hFid, hLvs, hRoot, hNF, hNE, hAlias⟩ :=
        aggregate_fidelity_of_inorder_stored_VSet hΩ entryOf hOrd
          (hRootEmpty hcol hnz)
          (fun lf hlf => (hBound hcol hnz lf hlf).subj_in_seeds)
          (hBaseStep hcol hnz)
      refine ⟨hMU, hMT, hM, hFid, ?_, hRoot, hNF, hNE, hAlias⟩
      intro lf hlf
      obtain ⟨hx, hpub⟩ := hLvs lf hlf
      have hb := hBound hcol hnz lf hlf
      exact ⟨hx, hpub, (entryOf lf).claim_hash_eq.trans hb.digest_eq, hb.claim_in_preimages,
        fun ba hba hpack =>
          claimBytes_unique_in_table hB.no_collision hb.digest_eq hb.claim_in_preimages
            ba hba (hvSum.preimagesSize ba hba) hpack⟩
    · exact Or.inr (Or.inl hnz)

/-! ## Section 2: Bound `AggregatePure.verifyAggregateRoot` Pinned Root Capstone -/

/-- **Bound `AggregatePure.verifyAggregateRoot` Fidelity Capstone
(`aggregate_fidelity_verifyAggregateRoot`):**
combines `AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree`,
`AggregateSpec.blake3BindingOn_or_collision`, and `aggregate_fidelity_verifyAggregateRoot_pure`
directly on `leaves := aggrTreeCheckEnvLeaves outClaimDigest t` extracted from `t` and
`outClaimDigest` (ZERO caller-supplied `leaves`/`subj`/`asm`/`rootS`/`rootA`/`hOrd`/`InEnv`),
yielding either a concrete `Blake3CollisionWitness tbl` or BOTH full 19-shape pinned aggregation
tree acceptance (`AggregateRootAccepted`, `PinnedAcceptedAggrTree`, `AggrDerivation19`,
`AggrNodeHolds`) AND full multi-leaf owned-only advice-free content fidelity on `aggrEnv` with
unique preimage identity and concrete `X.find?`-backed `AddrStoredInEnv` root subject storage! -/
theorem aggregate_fidelity_verifyAggregateRoot (V : Type w) [SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {allowedDigest outClaimDigest : StarkWire.Digest32Words}
    {t : AggregatePure.AggrTreeWitness} {tbl : List ByteArray}
    (hok : AggregatePure.verifyAggregateRoot allowedDigest outClaimDigest t = 1)
    (hcov : AggregateSpec.AggrTreeCovered tbl t)
    (hce : IsCheckEnvAggrTree t)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible t)
    (hLeafProps : AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim allowedDigest tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    (entryOf : (StarkWire.Digest32Words × Option AggregatePure.ChildProofWitness) → VerifiedLeafEntry)
    (hBound : AggregateSpec.Blake3BindingOn tbl →
      ∀ lf ∈ aggrTreeCheckEnvLeaves outClaimDigest t,
        AggrTreeLeafEntryBound tbl (AggregateSpec.canonicalAggrDecodersOn tbl) lf (entryOf lf))
    (hRootEmpty : AggregateSpec.Blake3BindingOn tbl →
      ∀ x, ¬ aggrStmtAssumptions (AggregateSpec.canonicalAggrDecodersOn tbl) outClaimDigest x)
    (hBaseStep : AggregateSpec.Blake3BindingOn tbl →
      let leaves := aggrTreeCheckEnvLeaves outClaimDigest t
      let rs := leaves.map (fun l => (entryOf l).r)
      ∀ lf ∈ leaves, ∀ X₀,
        AggrStateValid V rs X₀ →
        (∀ a, aggrStmtAssumptions (AggregateSpec.canonicalAggrDecodersOn tbl) lf.1 a →
          AddrStoredInEnv rs X₀ a) →
        LeafBase V (entryOf lf).r X₀) :
    AggregateSpec.Blake3CollisionWitness tbl ∨
    (AggregateSpec.AggregateRootAccepted allowedDigest outClaimDigest t ∧
     Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
       ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest)) ∧
     _root_.Aggr.AggrDerivation19 sem batchClaim
       ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest) ∧
     _root_.Aggr.AggrNodeHolds sem
       ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest outClaimDigest) ∧
     (let leaves := aggrTreeCheckEnvLeaves outClaimDigest t
      let rs := leaves.map (fun lf => (entryOf lf).r)
      let X := aggrEnv rs
      leaves ≠ [] ∧
      EnvModelTU V .verified X ∧
      EnvModelT V .verified X ∧
      Nonempty (Ix.Kernel.Model V X) ∧
      ((∀ ci ∈ X.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
       (∀ ci ∈ X.consts, ci.toConstantVal.type = .const emptyName [] → False)) ∧
      AggrOwnedFidelity rs X ∧
      (∀ lf ∈ leaves,
        EnvExtCoherent (entryOf lf).r.env X ∧
        PublicFidelityFull (entryOf lf).r ∧
        blake3PureWords (entryOf lf).p.claim = digestWordsOfDigest32Words lf.1 ∧
        byteArrayOfByteList (entryOf lf).p.claim ∈ tbl ∧
        (∀ ba ∈ tbl, ba.size ≤ 1024 * 2 ^ 64 →
          StarkWire.packDigest (StarkWire.blake3HashBytes (AggregateSpec.byteArrayToByteList ba)) = lf.1 →
          ba = byteArrayOfByteList (entryOf lf).p.claim) ∧
        (∀ w, lf.2 = some w →
          AggregateSpec.TreeUsesChild t w ∧
          digestWordsOfDigest32Words (extractLeafChildDigest w.claimsBytes) = (entryOf lf).d)) ∧
      (∀ s, aggrStmtSubjects (AggregateSpec.canonicalAggrDecodersOn tbl) outClaimDigest s →
        AddrStoredInEnv rs X s))) := by
  rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
  · right
    let ctx := AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeafProps hB)
    obtain ⟨hAcc, hPin, hDeriv, hHolds⟩ :=
      AggregateSpec.verifyAggregateRoot_to_acceptedAggrTree hok ctx hcov hadm
    obtain ⟨_, _, _, _, hNe, hMU, hMT, hM, hCons, hFid, hLvs, hRoot⟩ :=
      aggregate_fidelity_verifyAggregateRoot_pure V hok ctx hcov hce entryOf
        (hBound hB) (hRootEmpty hB) (hBaseStep hB)
    refine ⟨hAcc, hPin, hDeriv, hHolds, hNe, hMU, hMT, hM, hCons, hFid, ?_, hRoot⟩
    intro lf hlf
    obtain ⟨hx, hpub, hhash, hmem, hchild, _, _⟩ := hLvs lf hlf
    have hb := hBound hB lf hlf
    exact ⟨hx, hpub, hhash, hmem,
      (fun ba hba hsz hpack =>
        claimBytes_unique_in_table hB.no_collision hb.digest_eq hb.claim_in_tbl ba hba hsz hpack),
      hchild⟩
  · exact Or.inl hCol

end IxCCAiur.Compression.Refine.AggrFidelity

/-- info: 'IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity

/-- info: 'IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity_VSet

/-- info: 'IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity_verifyAggregateRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity_verifyAggregateRoot
