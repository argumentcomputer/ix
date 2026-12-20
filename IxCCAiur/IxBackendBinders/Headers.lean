import IxBackendBinders.Dependencies

/-! # Header agreement beyond the selected theorem

The premises identify a canonical source and an installed declaration
of the right kind in each VM. Neither the type nor its universe
parameters are assumed. For an opaque the kernel stores only its header.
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

def HasHeader (env : Env .anon) (k : Key .anon) (kind : Ix.DefKind) : Prop :=
  ∃ ci, env.find? k = some ci ∧ HeaderKind kind ci

theorem HeaderKind.isValue {kind : Ix.DefKind} {ci : Ix.Kernel.ConstantInfo .anon}
    (h : HeaderKind kind ci) : DefinitionOrigin.ValueLike ci := by
  cases kind <;> cases ci <;> cases h
  all_goals trivial

def CommonHeader (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (host native compiled : Env .anon) : Prop :=
  ∀ (a : Address) raw (c : Ixon.Constant) (d : Ixon.Definition),
    (a, raw) ∈ records →
    Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c →
    c.info = .defn d → d.kind ≠ .defn → safetyDecline d = none →
    (d.kind = .opaq → (keyOf t a).isCompilerTrustOpaque = false) →
    recordOf view.env a = some c →
    HasHeader native (keyOf t a) d.kind → HasHeader compiled (keyOf t a) d.kind →
    ConstBytesCollision p raw ∨ Literal.Clash p view c st.blobs ∨
    ∃ ty, HeaderInput view t a c d (soloSelf t a) ty ∧
      StoredHeader d.kind host (keyOf t a) (singletonLps d.lvls) ty ∧
      StoredHeader d.kind native (keyOf t a) (singletonLps d.lvls) ty ∧
      StoredHeader d.kind compiled (keyOf t a) (singletonLps d.lvls) ty

def CommonMemberHeader (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (host native compiled : Env .anon) : Prop :=
  ∀ (owner : Address) raw (c : Ixon.Constant) (d : Ixon.Definition)
      (ms : Array Ixon.MutConst) (i : UInt64),
    let a := Core.dprjAddr owner i.toNat
    (owner, raw) ∈ records →
    Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c →
    c.info = .muts ms → ms[i.toNat]? = some (.defn d) → d.kind ≠ .defn →
    (d.kind = .opaq → (keyOf t a).isCompilerTrustOpaque = false) →
    (∀ j, j < ms.size → OpensRecord records limits (Core.dprjAddr owner j)
      ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩) →
    recordOf view.env owner = some c →
    recordOf view.env a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩ →
    HasHeader native (keyOf t a) d.kind → HasHeader compiled (keyOf t a) d.kind →
    ConstBytesCollision p (Ixon.serConstant (ProjectionIndex.record i owner)) ∨
    ConstBytesCollision p raw ∨ Literal.Clash p view c st.blobs ∨
    ∃ ty, HeaderInput view t a c d (blockSelf t owner ms) ty ∧
      StoredHeader d.kind host (keyOf t a) (singletonLps d.lvls) ty ∧
      StoredHeader d.kind native (keyOf t a) (singletonLps d.lvls) ty ∧
      StoredHeader d.kind compiled (keyOf t a) (singletonLps d.lvls) ty

private theorem transferHeader {a owner : Address} {raw : ByteArray}
    {c : Ixon.Constant} {d : Ixon.Definition} {pc : ParsedWConst}
    {ty : Ix.Kernel.Expr .anon} {self : Binders.Self} {idx : Nat}
    {root : LoadedEnv → RootConvCtx}
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (hashed : SelfHashed view) (origin : ReadsHeaders view t native)
    (valid : PartitionGlue.ParamsByteListOk p) (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (opening : Binders.Opening view.env a c d t rt owner root self)
    (digest : Address.blake3Pure raw = owner)
    (source : HeaderInput view t a c d self ty)
    (ordinary : reservedBasisNames.contains (keyOf t a) = false)
    (atA : HasHeader native (keyOf t a) d.kind)
    {ci : Ix.Kernel.ConstantInfo .anon} (kind : HeaderKind d.kind ci)
    (found : compiled.find? (keyOf t a) = some ci)
    (parse : parseWConstantWithRefs (byteListOfByteArray raw) = some pc) (projected : ofIxonConstant c = pc.c)
    (slots : DefinitionOrigin.HeaderSlot ci (root st) idx (ofIxonDef d))
    (clash : ¬ Literal.Clash p view c st.blobs) :
    StoredHeader d.kind native (keyOf t a) (singletonLps d.lvls) ty ∧
    StoredHeader d.kind compiled (keyOf t a) (singletonLps d.lvls) ty := by
  obtain ⟨tyRead, tyBound, tyFree, decl, read, cv⟩ := source
  have inNative : StoredHeader d.kind native (keyOf t a) (singletonLps d.lvls) ty := by
    obtain ⟨stored, lookup, tag⟩ := atA
    have actual := origin a stored decl ordinary lookup read
    rw [cv] at actual
    have hAnn := Decl.annot_of_annotates actual.2.2 tyFree tyBound 0
    exact ⟨stored, lookup, tag, actual.2.1,
      hAnn.annotOf tyBound (fvarsBelow_zero_of_hasFvar_false tyFree)⟩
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
  have small : (ofIxonConstant c).sharing.length < 4^16 := by
    rw [projected]
    exact Sharing.count bytes parse
  obtain ⟨_, tSlot, lps, typeAnn⟩ := slots
  simp only [ofIxonDef, PrimEqnsBridge.levelParamsRange_eq] at lps
  have te := tyWire.exact rootTable small tSlot
  exact ⟨ci, found, kind, lps,
    typeAnn.annotOf_of_reset te tyBound (fvarsBelow_zero_of_hasFvar_false tyFree)⟩

theorem compareHeader (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok host)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (hashed : SelfHashed view)
    (origin : ReadsHeaders view t native)
    (run : CheckRun p rt st compiled) (valid : PartitionGlue.ParamsByteListOk p)
    (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    CommonHeader limits records view t p st host native compiled := by
  intro a raw c d row decode info kind safe allow held atA atC
  obtain ⟨ordinary, stored⟩ := hostValue W accepted admitted prepared
    ⟨raw, row, decode⟩ info safe held allow blobCompat
  rw [ite_eq_right kind] at stored
  obtain ⟨ty, source, inHost⟩ := stored
  have digest : Address.blake3Pure raw = a := by
    have h := (checkUniformWith_fidelity W accepted).1
    exact (h.1 _ row).symm
  have width : a.hash.size = 32 := digest ▸ (Blake3.Pure.hash raw).property
  have hash : blake3PureWords (byteListOfByteArray raw) = digestWordsOfAddress a := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray, digest]
  obtain ⟨ci, lookup, tag⟩ := atC
  have key := keys a width
  have inputKey := ordinary
  have installed := lookup
  rw [← key] at ordinary lookup
  rcases DefinitionOrigin.singletonHeader tag.isValue valid run decode info kind hash ordinary lookup with
    clash | ⟨⟨pc, parse, projected⟩, slots⟩
  · exact .inl clash
  right
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  right
  exact ⟨ty, source, inHost, transferHeader admitted hashed origin valid auth keys decode
    (.singleton held info) digest source inputKey atA tag installed parse projected slots clash⟩

theorem compareMemberHeader (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok host)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (hashed : SelfHashed view)
    (origin : ReadsHeaders view t native)
    (run : CheckRun p rt st compiled) (valid : PartitionGlue.ParamsByteListOk p)
    (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    CommonMemberHeader limits records view t p st host native compiled := by
  intro owner raw c d ms i a row decode info slot kind allow siblings held projection atA atC
  obtain ⟨ordinary, stored⟩ := hostMemberValue W accepted admitted prepared
    ⟨raw, row, decode⟩ info slot siblings projection held allow blobCompat
  rw [ite_eq_right kind] at stored
  obtain ⟨ty, source, inHost⟩ := stored
  have digest : Address.blake3Pure raw = owner :=
    ((checkUniformWith_fidelity W accepted).1.1 _ row).symm
  have project : Address.blake3Pure (Ixon.serConstant (ProjectionIndex.record i owner)) = a := by
    simp [ProjectionIndex.record, a, Core.dprjAddr, Core.projAddr]
  have width : a.hash.size = 32 := project ▸ (Blake3.Pure.hash _).property
  obtain ⟨ci, lookup, tag⟩ := atC
  have key := keys a width
  change reservedBasisNames.contains (keyOf t a) = false at ordinary
  have inputKey := ordinary
  have installed := lookup
  rw [← key] at ordinary lookup
  rcases DefinitionOrigin.matchedMember tag.isValue valid run decode info slot digest
      (congrArg digestWordsOfAddress project) ordinary lookup with
    clash | clash | ⟨⟨pc, parse, projected⟩, _, matched⟩
  · exact .inl clash
  · exact .inr (.inl clash)
  refine .inr (.inr ?_)
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  obtain ⟨cv, _, levels, typ, _, lps, ann⟩ := declMatchesMutsDefnMember_type_annot matched
  have slots : DefinitionOrigin.HeaderSlot ci (mutsDefnRootCtx rt st.blobs
      (digestWordsOfAddress owner) (ofIxonConstant c) (ms.toList.map ofIxonMutConst))
      i.toNat (ofIxonDef d) := ⟨cv.type, typ, lps.trans levels, ann⟩
  exact .inr ⟨ty, source, inHost, transferHeader admitted hashed origin valid auth keys decode
    (.member projection held info slot) digest source inputKey atA tag installed parse projected slots clash⟩

end DefinitionSource

end Ix.Cert.BackendAgreement
