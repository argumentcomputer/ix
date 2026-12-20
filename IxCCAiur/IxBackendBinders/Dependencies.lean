import IxBackendBinders
import IxBackendBinders.DefinitionSource
import IxBackendBinders.DefinitionOrigin

/-! # Common definitions in the selected theorem's environments

The two VMs can load different closures. For each safe singleton
or mutual definition present as a definition in both environments, a common
canonical record determines the type and body. Each environment keeps
its own reducibility hint.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Consistency IxVM.Refinement
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify AxiomsTreeSemantics VerifySemantics
open MutualMemberSemantics IxCC.AiurBackend.IxVMCertChain
open Aiur.Generic.SourceSemantics (ObsFn)
open private Ix.Cert.BackendAgreement.Binders.tables Ix.Cert.BackendAgreement.Binders.Opening.tables
  from IxBackendBinders

variable {W : Type} [SetTheory W] {pre : Prelude .anon}
    {limits : Limits} {records : Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : ConstRef Address → Option ReducibilityHint} {view : View}
    {t : RoleTable} {rt : WRoleTable} {b : Binding} {p : VerifyParams}
    {st : LoadedEnv} {host native compiled : Env .anon}

namespace DefinitionSource

/-- A presence test, independent of the stored type, body and hint. -/
def Present (env : Env .anon) (k : Key .anon) : Prop :=
  ∃ cv val hint, env.find? k = some (.defnInfo cv val hint)

def Common (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (host native compiled : Env .anon) : Prop :=
  ∀ (a : Address) raw (c : Ixon.Constant) (d : Ixon.Definition),
    (a, raw) ∈ records →
    Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c →
    c.info = .defn d → d.kind = .defn → d.safety = .safe →
    recordOf view.env a = some c →
    Present native (keyOf t a) → Present compiled (keyOf t a) →
    ConstBytesCollision p raw ∨ Literal.Clash p view c st.blobs ∨
    ∃ ty val, Input view t a c d (soloSelf t a) ty val ∧
      Stored host (keyOf t a) (singletonLps d.lvls) ty val ∧
      Stored native (keyOf t a) (singletonLps d.lvls) ty val ∧
      Stored compiled (keyOf t a) (singletonLps d.lvls) ty val

def CommonMember (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (host native compiled : Env .anon) : Prop :=
  ∀ (owner : Address) raw (c : Ixon.Constant) (d : Ixon.Definition)
      (ms : Array Ixon.MutConst) (i : UInt64),
    let a := Core.dprjAddr owner i.toNat
    (owner, raw) ∈ records →
    Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c →
    c.info = .muts ms → ms[i.toNat]? = some (.defn d) → d.kind = .defn →
    (∀ j, j < ms.size → OpensRecord records limits (Core.dprjAddr owner j)
      ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩) →
    recordOf view.env owner = some c →
    recordOf view.env a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩ →
    Present native (keyOf t a) → Present compiled (keyOf t a) →
    ConstBytesCollision p (Ixon.serConstant (ProjectionIndex.record i owner)) ∨
    ConstBytesCollision p raw ∨ Literal.Clash p view c st.blobs ∨
    ∃ ty val, Input view t a c d (blockSelf t owner ms) ty val ∧
      Stored host (keyOf t a) (singletonLps d.lvls) ty val ∧
      Stored native (keyOf t a) (singletonLps d.lvls) ty val ∧
      Stored compiled (keyOf t a) (singletonLps d.lvls) ty val

private theorem transfer {a owner : Address} {raw : ByteArray}
    {c : Ixon.Constant} {d : Ixon.Definition} {pc : ParsedWConst}
    {ty val : Ix.Kernel.Expr .anon} {self : Binders.Self} {idx : Nat}
    {root : LoadedEnv → RootConvCtx}
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (hashed : SelfHashed view) (origin : ReadsDefinitions view t native)
    (valid : PartitionGlue.ParamsByteListOk p) (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (opening : Binders.Opening view.env a c d t rt owner root self)
    (digest : Address.blake3Pure raw = owner)
    (source : Input view t a c d self ty val)
    (atA : Present native (keyOf t a))
    (parse : parseWConstantWithRefs (byteListOfByteArray raw) = some pc) (projected : ofIxonConstant c = pc.c)
    (slots : DefinitionOrigin.Slots compiled (keyOf t a) (root st) idx (ofIxonDef d))
    (clash : ¬ Literal.Clash p view c st.blobs) :
    Stored native (keyOf t a) (singletonLps d.lvls) ty val ∧
    Stored compiled (keyOf t a) (singletonLps d.lvls) ty val := by
  obtain ⟨tyRead, valRead, tyBound, tyFree, valBound, valFree, _, reads⟩ := source
  have inNative : Stored native (keyOf t a) (singletonLps d.lvls) ty val := by
    obtain ⟨⟨name,lps,type⟩, body, hint, lookup⟩ := atA
    obtain ⟨n, ls, hty, hval⟩ := origin _ _ _ _ _ _ _ _ lookup reads
    change name = keyOf t a at n
    change lps = singletonLps d.lvls at ls
    subst name lps
    have typeAnn := Decl.annot_of_annotates hty tyFree tyBound 0
    have valAnn := Decl.annot_of_annotates hval valFree valBound 0
    exact ⟨type, body, hint, lookup,
      typeAnn.annotOf tyBound (fvarsBelow_zero_of_hasFvar_false tyFree),
      valAnn.annotOf valBound (fvarsBelow_zero_of_hasFvar_false valFree)⟩
  refine ⟨inNative, ?_⟩
  have width : owner.hash.size = 32 := digest ▸ (Blake3.Pure.hash raw).property
  have bytes := byteListOk_ofByteArray raw
  have wf := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).2.1
  obtain ⟨rootTable, blobs, digests, refs, levels, selfKeys⟩ :=
    Ix.Cert.BackendAgreement.Binders.Opening.tables opening st width parse bytes projected keys
  have table := Ix.Cert.BackendAgreement.Binders.tables refs levels parse bytes projected wf keys
  have literals := Literal.align valid hashed (blobs.symm ▸ auth) (blobs.symm ▸ clash)
    parse bytes projected digests
  have checked := ((admitBinding_ok_iff ..).mp admitted).wellFormed
  have tyWire := (Binders.readRoot checked tyRead table selfKeys literals levels parse bytes projected).2
  have valWire := (Binders.readRoot checked valRead table selfKeys literals levels parse bytes projected).2
  have small : (ofIxonConstant c).sharing.length < 4^16 := by
    rw [projected]
    exact Sharing.count bytes parse
  obtain ⟨_, _, _, _, _, tSlot, vSlot, found, typeAnn, valAnn⟩ := slots
  simp only [ofIxonDef, PrimEqnsBridge.levelParamsRange_eq] at found
  have te := tyWire.exact rootTable small tSlot
  have ve := valWire.exact rootTable small vSlot
  exact ⟨_, _, _, found,
    typeAnn.annotOf_of_reset te tyBound (fvarsBelow_zero_of_hasFvar_false tyFree),
    valAnn.annotOf_of_reset ve valBound (fvarsBelow_zero_of_hasFvar_false valFree)⟩

theorem compare (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok host)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (hashed : SelfHashed view)
    (origin : ReadsDefinitions view t native)
    (run : CheckRun p rt st compiled) (valid : PartitionGlue.ParamsByteListOk p)
    (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    Common limits records view t p st host native compiled := by
  intro a raw c d row decode info kind safe held atA atC
  obtain ⟨ordinary, ty, val, source, inHost⟩ := DefinitionSource.host W accepted admitted prepared
    ⟨raw, row, decode⟩ info kind safe held blobCompat
  have digest : Address.blake3Pure raw = a := by
    have h := (checkUniformWith_fidelity W accepted).1
    exact (h.1 _ row).symm
  have width : a.hash.size = 32 := digest ▸ (Blake3.Pure.hash raw).property
  have hash : blake3PureWords (byteListOfByteArray raw) = digestWordsOfAddress a := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray, digest]
  obtain ⟨_, _, _, lookup⟩ := atC
  have key := keys a width
  rw [← key] at ordinary lookup
  rcases DefinitionOrigin.singleton valid run decode info kind safe hash ordinary lookup with
    clash | ⟨⟨pc, parse, projected⟩, slots⟩
  · exact .inl clash
  right
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  right
  rw [key] at slots
  exact ⟨ty, val, source, inHost, transfer admitted hashed origin valid auth keys decode
    (.singleton held info) digest source atA parse projected slots clash⟩

theorem compareMember (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok host)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (hashed : SelfHashed view)
    (origin : ReadsDefinitions view t native)
    (run : CheckRun p rt st compiled) (valid : PartitionGlue.ParamsByteListOk p)
    (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    CommonMember limits records view t p st host native compiled := by
  intro owner raw c d ms i a row decode info slot kind siblings held projection atA atC
  obtain ⟨ordinary, ty, val, source, inHost⟩ := hostMember W accepted admitted prepared
    ⟨raw, row, decode⟩ info slot kind siblings projection held blobCompat
  have digest : Address.blake3Pure raw = owner :=
    ((checkUniformWith_fidelity W accepted).1.1 _ row).symm
  have project : Address.blake3Pure (Ixon.serConstant (ProjectionIndex.record i owner)) = a := by
    simp [ProjectionIndex.record, a, Core.dprjAddr, Core.projAddr]
  have width : a.hash.size = 32 := project ▸ (Blake3.Pure.hash _).property
  obtain ⟨_, _, _, lookup⟩ := atC
  have key := keys a width
  change reservedBasisNames.contains (keyOf t a) = false at ordinary
  rw [← key] at ordinary lookup
  rcases DefinitionOrigin.member valid run decode info slot kind digest
      (congrArg digestWordsOfAddress project) ordinary lookup with
    clash | clash | ⟨⟨pc, parse, projected⟩, slots⟩
  · exact .inl clash
  · exact .inr (.inl clash)
  refine .inr (.inr ?_)
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  rw [key] at slots
  exact .inr ⟨ty, val, source, inHost, transfer admitted hashed origin valid auth keys decode
    (.member projection held info slot) digest source atA parse projected slots clash⟩

end DefinitionSource

/-- One accepted claim selects both VM environments. Every common
definition can be opened inside that same pair of environments. -/
theorem Agreement.definitions {a owner : Address} {target c : Ixon.Constant} {raw : ByteArray}
    {ctx : ClaimContext} {d : Ixon.Definition} {i : Nat} {root : LoadedEnv → RootConvCtx}
    (h : Agreement W host pre limits records blobs hint view ctx b t rt p a target owner raw c i d root)
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok host)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    let claim := (Claim.check ctx a none).ser
    let bind := (Claim.binding ctx.spec b.address).ser
    ∃ valueB heapB callsB valueA heapA callsA,
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure bind))]
        [] valueB heapB callsB ∧
      ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure claim))]
        [] valueA heapA callsA ∧
      (GenuineCollision view (claim :: bind :: committedFootprint) (callsA ++ callsB) ∨
        ClaimBytesCollision p claim ∨ RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) b.bytes ∨
        ConstBytesCollision p (Ixon.serConstant target) ∨ ConstBytesCollision p raw ∨
        ∃ st eC eA declared proof,
          let cv : Ix.Kernel.ConstantVal .anon := ⟨keyOf t a, singletonLps d.lvls, declared⟩
          Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv proof ∧
          CheckRun p rt st eC ∧ Nonempty (Model W eC) ∧ Nonempty (Model W (claimedEnv eA)) ∧
          TheoremSlots W eC (keyOf t a) (root st) (2 * i) (ofIxonDef d) ∧
          (∃ stored body, eA.find? (keyOf t a) = some (.thmInfo stored body) ∧
            StoredAs (.thmInfo stored body) (.thmInfo cv proof)) ∧
          DefinitionSource.Common limits records view t p st host eA eC ∧
          DefinitionSource.CommonMember limits records view t p st host eA eC) := by
  intro claim bind
  obtain ⟨_, _, _, _, _, declared, proof, _, _, _, _, _, _, vb, hb, cb, va, ha, ca, ob, oa, result⟩ := h
  refine ⟨vb, hb, cb, va, ha, ca, ob, oa, ?_⟩
  rcases result with col | col | col | col | col |
    ⟨st, eC, kept, run, auth, valid, hashed, prepared, hashTable, tableInView, _, model, keys, _, slots, _⟩
  · exact .inl col
  · exact .inr (.inl col)
  · exact .inr (.inr (.inl col))
  · exact .inr (.inr (.inr (.inl col)))
  · exact .inr (.inr (.inr (.inr (.inl col))))
  by_cases clash : GenuineCollision view (claim :: bind :: committedFootprint) (ca ++ cb)
  · exact .inl clash
  obtain ⟨eA, modelA, origin, atA⟩ :=
    DefinitionSource.native W hashed clash hashTable admitted tableInView kept
  exact .inr (.inr (.inr (.inr (.inr ⟨st, eC, eA, declared, proof, kept, run, model, modelA,
    slots, atA, DefinitionSource.compare W accepted admitted prepared blobCompat
      hashed origin run valid auth keys,
    DefinitionSource.compareMember W accepted admitted prepared blobCompat
      hashed origin run valid auth keys⟩))))

#guard_kernel_axioms Agreement.definitions [propext, Classical.choice, Quot.sound]

end Ix.Cert.BackendAgreement
