import IxBackendBinders.Transitive
import IxBackendBinders.RecursorAgreement
import IxCCAiur.Compression.Refine.EndToEnd.SelectedSoundness

/-! # Unified three-checker input-binding from ZK proof conclusions

Combines IxCK uniform admission, IxVM-A's displayed two-run consumer
(`IxVMBridge.DisplayedConsumer`), and IxVM-C's displayed proof-level leaf or
paired-run conclusion (`ShippedLinkGateSound.DisplayedLeaf` / `DisplayedPair`)
into one entry point covering both singletons and mutual-block theorem
projections.

A single theorem yields both full 12-form expression/proof agreement
(`BinderAgreement`) and the complete transitive dependency walk across
definitions, headers, standard axioms, the 19 pinned basis declarations, and
user inductive/constructor families (`Agreement.transitiveValues`).
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement.Unified

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Consistency IxVM.Refinement
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify AxiomsTreeSemantics VerifySemantics
open MutualMemberSemantics IxCC.AiurBackend.IxVMCertChain
open Refine.EndToEnd.ShippedLinkGateSound

universe u

/-- One canonical theorem target in the shared input: either a standalone
    theorem record or a canonical projection into a mutual definition block. -/
inductive Target (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (rt : WRoleTable) (a : Address) :
    Ixon.Constant → Address → ByteArray → Ixon.Constant → Nat → Ixon.Definition →
    (LoadedEnv → RootConvCtx) → Binders.Self → Prop where
  | singleton {raw c d}
      (member : (a, raw) ∈ records)
      (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
      (info : c.info = .defn d) (kind : d.kind = .thm)
      (held : recordOf view.env a = some c) :
      Target limits records view t rt a c a raw c 0 d
        (fun st => theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c))
        (soloSelf t a)
  | member {owner raw c d ms} {i : UInt64}
      (projection : OpensRecord records limits a ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
      (member : (owner, raw) ∈ records)
      (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
      (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm)
      (siblings : ∀ j, j < ms.size → j ≠ i.toNat →
        OpensRecord records limits (IxVM.Refinement.Core.dprjAddr owner j)
          ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
      (heldProjection : recordOf view.env a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
      (heldBlock : recordOf view.env owner = some c) :
      Target limits records view t rt a ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩ owner raw c i.toNat d
        (fun st => mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
          (ofIxonConstant c) (ms.toList.map ofIxonMutConst))
        (blockSelf t owner ms)

variable {W : Type} [SetTheory W] {env : Env .anon}
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {a owner : Address} {target c : Ixon.Constant} {i : Nat} {d : Ixon.Definition}
    {t : RoleTable} {rt : WRoleTable} {b : Binding}
    {root : LoadedEnv → RootConvCtx} {self : Binders.Self}

/-- Shared input-binding premises across all three checkers. -/
structure CommonInput (env : Env .anon) (pre : Prelude .anon) (limits : Limits)
    (records : Records) (blobs : Ix.Kernel.Ingress.Blobs)
    (hint : ConstRef Address → Option ReducibilityHint) (view : View)
    (ctx : ClaimContext) (b : Binding) (t : RoleTable) (rt : WRoleTable) (a : Address) : Prop where
  host : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env
  admitted : admitBinding Address.admissionHash b = .ok t
  prepared : preludeFor t = .ok pre
  blobsInView : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
    some bytes → view.env.blobs.get? x = some bytes
  hashed : SelfHashed view
  trees : view.trees = []
  tableInView : view.env.roleBinding = some ⟨b.address, b.bytes⟩
  table : parseWRoleTableExact (byteListOfByteArray b.bytes) = some rt
  ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress a)) = false
  spec : ctx.spec = addressOfDigestWords specDigestWords
  binding : ctx.binding = b.address
  wf : (Claim.check ctx a none).WF
  scope : InScopeTyping (.check ctx a none)

/-- Unified three-checker agreement on a single target (singleton or mutual
    member) from ZK proof conclusions: full 12-form binder/proof agreement
    and the transitive dependency walk across definitions, headers, standard
    axioms, the 19 pinned basis declarations, and user inductive families. -/
theorem ofDisplayedLeaf {hΩ : VSet.OmegaUniverses.{u}}
    (input : CommonInput env pre limits records blobs hint view ctx b t rt a)
    (tgt : Target limits records view t rt a target owner raw c i d root self)
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : DisplayedLeaf hΩ (.check ctx a none)) :
    ∃ p,
      Agreement W env pre limits records blobs hint view ctx b t rt p a target owner raw c i d root ∧
      BinderAgreement W env view ctx b t rt p a target raw c i d root ∧
      (let claim := (Claim.check ctx a none).ser
       let bind := (Claim.binding ctx.spec b.address).ser
       let name := keyOf t a
       let lps := singletonLps d.lvls
       ∃ valueB heapB callsB valueA heapA callsA,
         Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world verifyClaim
           [digestValue (packDigest (Address.blake3Pure bind))] [] valueB heapB callsB ∧
         Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world verifyClaim
           [digestValue (packDigest (Address.blake3Pure claim))] [] valueA heapA callsA ∧
         (GenuineCollision view (claim :: bind :: committedFootprint) (callsA ++ callsB) ∨
           ClaimBytesCollision p claim ∨
           RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) b.bytes ∨
           ConstBytesCollision p (Ixon.serConstant target) ∨ ConstBytesCollision p raw ∨
           ∃ st eC eA declared proof,
             let cv : Ix.Kernel.ConstantVal .anon := ⟨name, lps, declared⟩
             let data : Dependencies.Reading := ⟨lps, declared.zeta.resetMeta, none, []⟩
             Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv proof ∧
             CheckRun p rt st eC ∧ Nonempty (Model W eC) ∧ Nonempty (Model W (claimedEnv eA)) ∧
             TheoremSlots W eC name (root st) (2 * i) (ofIxonDef d) ∧
             Dependencies.lookup env name = some data ∧ Dependencies.lookup eA name = some data ∧
             (Literal.Clash p view c st.blobs ∨
               Dependencies.lookup eC name = some data ∧
               Dependencies.Follow limits records view t p st env eA eC name ∧
               Dependencies.ExactBasis env eA eC ∧
               Dependencies.FollowThrough (fun k =>
                 Dependencies.Boundary limits records view t p st env eA eC k ∧
                 Family.Stop limits records view p rt st env eA eC k) env eA eC name))) := by
  cases tgt with
  | singleton member decode info kind held =>
    obtain ⟨p, agree⟩ := check_singleton_of_leaf W input.host input.admitted input.prepared
      member decode info kind input.blobsInView held input.hashed input.trees input.tableInView
      input.table input.ordinary input.spec input.binding input.wf input.scope native compiled.1
    exact ⟨p, agree, agree.singleton_binders input.admitted decode info kind held,
      agree.transitiveValues input.host input.admitted decode (.singleton held info) kind
        input.blobsInView⟩
  | member projection member decode info slot kind siblings heldProjection heldBlock =>
    obtain ⟨p, agree⟩ := check_member_of_leaf W input.host input.admitted input.prepared
      projection member decode info slot kind siblings input.blobsInView heldProjection heldBlock
      input.hashed input.trees input.tableInView input.table input.ordinary input.spec input.binding
      input.wf input.scope native compiled.1
    exact ⟨p, agree, agree.member_binders input.admitted decode info slot kind heldProjection heldBlock,
      agree.transitiveValues input.host input.admitted decode (.member heldProjection heldBlock info slot)
        kind input.blobsInView⟩

/-- Two-run variant taking IxVM-C's `DisplayedPair` (typing + binding proofs):
    yields the full unified three-checker agreement together with the compiled
    binding receipt on the same role table. -/
theorem ofDisplayedPair {hΩ : VSet.OmegaUniverses.{u}}
    (input : CommonInput env pre limits records blobs hint view ctx b t rt a)
    (tgt : Target limits records view t rt a target owner raw c i d root self)
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : DisplayedPair hΩ (.check ctx a none) b.address) :
    (∃ q, CompiledReceipt q
        (digestWordsOfAddress (Address.blake3Pure
          (Claim.binding (addressOfDigestWords specDigestWords) b.address).ser))) ∧
    ∃ p,
      Agreement W env pre limits records blobs hint view ctx b t rt p a target owner raw c i d root ∧
      BinderAgreement W env view ctx b t rt p a target raw c i d root := by
  obtain ⟨p, q, hp, hq, _⟩ := compiled.2
  have leaf : DisplayedLeaf hΩ (.check ctx a none) :=
    ⟨Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullLeafConclusion_of_compiledConclusion
       hΩ compiled.1.1.2.1,
     p, hp, CompiledReceipt.displayed hp⟩
  obtain ⟨p', agree, binders, _⟩ := ofDisplayedLeaf (W := W) input tgt native leaf
  exact ⟨⟨q, hq⟩, p', agree, binders⟩

#guard_kernel_axioms ofDisplayedLeaf [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms ofDisplayedPair [propext, Classical.choice, Quot.sound]

end Ix.Cert.BackendAgreement.Unified
