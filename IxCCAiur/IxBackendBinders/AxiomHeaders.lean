import IxBackendBinders.Headers

/-! # Common standard axiom headers in the three checker environments -/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Consistency IxVM.Refinement
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify AxiomsTreeSemantics VerifySemantics
open MutualMemberSemantics IxCC.AiurBackend.IxVMCertChain

open private Ix.Kernel.Admission.readAt from IxCK.Kernel.Admission.TheoremConsumer
open private IxVM.Refinement.Endpoint.uniform_store_exact from IxVM_A_Refinement.Endpoint.HostAgreement
open private Ix.Cert.BackendAgreement.DefinitionOrigin.origin from IxBackendBinders.DefinitionOrigin
open private Ix.Cert.BackendAgreement.Binders.tables from IxBackendBinders

namespace DefinitionSource

variable {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {t : RoleTable} {rt : WRoleTable} {b : Binding} {p : VerifyParams}
    {st : LoadedEnv} {host native compiled : Env .anon} {a : Address}
    {c : Ixon.Constant} {ax : Ixon.Axiom} {raw : ByteArray}

def Standard (k : Key .anon) : Prop := k = propextName ∨ k = choiceName

def HasAxiom (env : Env .anon) (k : Key .anon) : Prop :=
  ∃ cv, env.find? k = some (.axiomInfo cv)

def StoredAxiom (env : Env .anon) (k : Key .anon) (lps : List LevelParam)
    (ty : Ix.Kernel.Expr .anon) : Prop :=
  ∃ cv, env.find? k = some (.axiomInfo cv) ∧ cv.levelParams = lps ∧ AnnotOf ty cv.type

private theorem axiomInstall {k : Key .anon} {lps : List LevelParam} {ty : Ix.Kernel.Expr .anon}
    {ev ds} (run : Cached.StoredRun .verified ev Env.empty ds host)
    (std : Standard k) (mem : Declaration.axiomDecl ⟨k, lps, ty⟩ ∈ ds.map Prod.fst) :
    ty.looseBVarsBounded 0 = true ∧ ty.hasFvar = false ∧ StoredAxiom host k lps ty := by
  obtain ⟨⟨decl, rs⟩, hm, eq⟩ := List.mem_map.mp mem
  change decl = _ at eq
  subst decl
  obtain ⟨before, after, F, step, _, ext⟩ := run.at_entry hm
  have check := Ix.Kernel.Model.checkDeclU_run step
  change Semantics.DeclAxiomRun .verified F before ⟨k, lps, ty⟩ after at check
  rcases check with ⟨hq | ht, _⟩ | ⟨type, cv, result⟩
  · change k = quotSoundName at hq
    rcases std with rfl | rfl <;> cases hq
  · change k.isCompilerTrustAxiom = true at ht
    rcases std with rfl | rfl <;> cases ht
  obtain ⟨_, _, _, _, bounded, free, ann, _⟩ := cv
  rcases result with ⟨_, rfl⟩ | ⟨_, np, nc, _⟩
  · have member : Ix.Kernel.ConstantInfo.axiomInfo ⟨k, lps, type⟩ ∈ host.consts := by
      obtain ⟨_, eq⟩ := ext.2.1
      change host.consts = _ at eq
      rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
    exact ⟨bounded, free, _, Cached.find?_of_mem_nodup (run.extendsPrefix.2.2 List.nodup_nil) member,
      rfl, annotateCore_annotOf F ann bounded (Expr.WScoped.of_not_hasFvar free).fvarsBelow⟩
  · exact (std.elim np nc).elim

private theorem hostAxiom (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok host)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (row : (a, raw) ∈ records)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .axio ax) (std : Standard (keyOf t a))
    (held : recordOf view.env a = some c)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    ax.isUnsafe = false ∧ ∃ ty,
      (exprReader t (fun x => view.env.blobs.get? x) c id (fun _ => none)).read ax.typ = .ok ty ∧
      ty.looseBVarsBounded 0 = true ∧ ty.hasFvar = false ∧
      StoredAxiom host (keyOf t a) (singletonLps ax.lvls) ty ∧
      Reads t view.env a (.axiomInfo ⟨keyOf t a, singletonLps ax.lvls, ty⟩) := by
  obtain ⟨auth, _, cs, _, _, hadm, decoded, _, fidelity⟩ := checkUniformWith_fidelity W accepted
  cases Except.ok.inj (hadm.symm.trans admitted)
  have checked := (Claim.admitBinding_inv hadm).2.2.2.2.1
  have read := (decodeRecords_ok_iff ..).mp decoded
  have mem := Ix.Kernel.Admission.readAt read row decode
  have store := IxVM.Refinement.Endpoint.uniform_store_exact (hint := hint) auth read prepared
  let cx := streamContext Address.admissionHash t pre cs blobs hint
  have own := Assembly.streamContext_memberKey_singleton store checked (fidelity.owner _ _ mem)
    (by rw [info]; trivial)
  obtain ⟨_, _, _, _, _, _, _, hw, _, hd, _⟩ := readUniform_spec fidelity.read
  obtain ⟨_, recordsRead, _⟩ := readStreamBareWithStored_spec hw
  obtain ⟨state, result, input, decl, _⟩ := recordsRead.mem_input mem
  have complete : readRecord cx state a c = .ok result := by
    unfold readRecordBare at input
    simp only [info] at input
    exact input
  obtain ⟨_, single, entries⟩ := readRecord_singleton (by rw [info]; rfl) complete
  cases single with
  | defn bad | quot bad => rw [info] at bad; cases bad
  | @axio ax' key ty payload safe keyed typ =>
    cases Ixon.ConstantInfo.axio.inj (payload.symm.trans info)
    cases Except.ok.inj (keyed.symm.trans own)
    have entry := Frontend.mem_preparePrelude (pre := pre.ix)
      (decl (.axiomDecl ⟨keyOf t a, singletonLps ax.lvls, ty⟩) (by rw [entries]; exact Array.mem_singleton.mpr rfl))
    rw [← hd] at entry
    have item := Array.mem_toList_iff.mpr entry
    rw [Array.toList_map] at item
    obtain ⟨bounded, free, installed⟩ := axiomInstall fidelity.run std item
    have keys : ∀ x k, cx.keyAt x = .ok k → k = keyOf t x :=
      fun _ _ hk => Assembly.streamContext_keyAt_ok_inv store checked hk
    have reading : (exprReader t (fun x => view.env.blobs.get? x) c id (fun _ => none)).read ax.typ =
        .ok ty := ReaderReads.exprReader_mono (blob := cx.blob) blobCompat
          (ReaderReads.read_reads (self := fun _ => none) checked keys (by intro i k h; cases h) typ)
    refine ⟨safe, ty, reading, bounded, free, installed, c, held, ?_⟩
    rw [payload]
    refine ⟨?_, ?_, ty, reading, rfl⟩
    · simpa only [InLogic, payload] using safe
    · rcases std with h | h <;> rw [h] <;> rfl

private theorem compiledAxiom {addr : DigestWords} {cv : Ix.Kernel.ConstantVal .anon}
    (ok : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st compiled)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .axio ax) (safe : ax.isUnsafe = false)
    (hash : blake3PureWords (byteListOfByteArray raw) = addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (found : compiled.find? (keyOfAddr rt addr) = some (.axiomInfo cv)) :
    ConstBytesCollision p raw ∨
    (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant c = pc.c) ∧
    cv.levelParams = levelParamsRange ax.lvls.toNat ∧
    ∃ ty, (convertRootSlotCtx (theoremRootCtx rt st addr (ofIxonConstant c)) 0
        (ofIxonExpr ax.typ)).toExpr? = some ty ∧ Rules.Annot 0 ty cv.type := by
  have exactRead := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _
    (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).1).2.2
  rcases Ix.Cert.BackendAgreement.DefinitionOrigin.origin (by trivial) ok run exactRead hash ordinary found with
      clash | ⟨i, blk, small, width, same⟩ | ⟨pc, parse, projected, matched⟩
  · exact .inl clash
  · rw [ProjectionIndex.actual_bytes small width] at same
    rw [← same, ProjectionIndex.record_exact _ (addressOfDigestWords_size _)] at exactRead
    cases Except.ok.inj exactRead
    cases info
  rw [← projected] at matched
  have shape : (ofIxonConstant c).info = .axio (ofIxonAxiom ax) := by
    simp only [ofIxonConstant, info, ofIxonConstInfo]
  obtain ⟨_, _, _, _, conv, same, _, levels, ann⟩ :=
    declMatchesSingleton_type_annot matched (.inr ⟨_, shape⟩)
  refine .inr ⟨⟨pc, parse, projected⟩, ?_⟩
  simp only [wSingletonToDeclPre, shape, ofIxonAxiom, safe] at conv
  split at conv
  · cases conv
  all_goals
    rename_i _ hslot
    cases conv
    cases same
    refine ⟨levels, _, ?_, ann⟩
    unfold theoremRootCtx
    rw [hslot]
    rfl

def CommonAxiom (limits : Limits) (records : Records) (view : View) (t : RoleTable)
    (p : VerifyParams) (st : LoadedEnv) (host native compiled : Env .anon) : Prop :=
  ∀ (a : Address) raw (c : Ixon.Constant) (ax : Ixon.Axiom),
    (a, raw) ∈ records →
    Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c →
    c.info = .axio ax → Standard (keyOf t a) → recordOf view.env a = some c →
    HasAxiom native (keyOf t a) → HasAxiom compiled (keyOf t a) →
    ConstBytesCollision p raw ∨ Literal.Clash p view c st.blobs ∨
    ∃ ty, (exprReader t (fun x => view.env.blobs.get? x) c id (fun _ => none)).read ax.typ = .ok ty ∧
      StoredAxiom host (keyOf t a) (singletonLps ax.lvls) ty ∧
      StoredAxiom native (keyOf t a) (singletonLps ax.lvls) ty ∧
      StoredAxiom compiled (keyOf t a) (singletonLps ax.lvls) ty

theorem compareAxiom (W : Type) [SetTheory W]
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
    CommonAxiom limits records view t p st host native compiled := by
  intro a raw c ax row decode info std held atA atC
  obtain ⟨safe, ty, input, bounded, free, installed, reading⟩ :=
    hostAxiom W accepted admitted prepared row decode info std held blobCompat
  have ordinary : reservedBasisNames.contains (keyOf t a) = false := by
    rcases std with h | h <;> rw [h] <;> rfl
  obtain ⟨cv, lookup⟩ := atA
  have nativeRead := origin _ _ _ ordinary lookup reading
  have annA := Decl.annot_of_annotates nativeRead.2.2 free bounded 0
  have nativeSlot : StoredAxiom native (keyOf t a) (singletonLps ax.lvls) ty :=
    ⟨cv, lookup, nativeRead.2.1,
      annA.annotOf bounded (fvarsBelow_zero_of_hasFvar_false free)⟩
  have digest : Address.blake3Pure raw = a := ((checkUniformWith_fidelity W accepted).1.1 _ row).symm
  have width : a.hash.size = 32 := digest ▸ (Blake3.Pure.hash raw).property
  have hash : blake3PureWords (byteListOfByteArray raw) = digestWordsOfAddress a := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray, digest]
  obtain ⟨stored, found⟩ := atC
  have lookupC := found
  rw [← keys a width] at ordinary found
  rcases compiledAxiom valid run decode info safe hash ordinary found with
    clash | ⟨⟨pc, parse, projected⟩, params, wire, slot, annC⟩
  · exact .inl clash
  right
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  refine .inr ⟨ty, input, installed, nativeSlot, stored, lookupC, ?_, ?_⟩
  · rwa [PrimEqnsBridge.levelParamsRange_eq] at params
  have bytes := byteListOk_ofByteArray raw
  have wf := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).2.1
  let root := theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c)
  have table : Binders.Tables t c root.actx.conv :=
    Ix.Cert.BackendAgreement.Binders.tables rfl rfl parse bytes projected wf keys
  have self : Binders.SelfKeysMatch root.actx.conv (fun _ => none) := by intro _ _ h; cases h
  have literals : Literal.Aligned c root.actx.conv (fun x => view.env.blobs.get? x) :=
    Literal.align valid hashed auth clash parse bytes projected rfl
  have checked := ((admitBinding_ok_iff ..).mp admitted).wellFormed
  have readingC := (Binders.readRoot checked input table self literals rfl parse bytes projected).2
  have small : (ofIxonConstant c).sharing.length < 4^16 := by
    rw [projected]
    exact Sharing.count bytes parse
  have eq := readingC.exact (r := root) rfl small slot
  exact annC.annotOf_of_reset eq bounded (fvarsBelow_zero_of_hasFvar_false free)

end DefinitionSource
end Ix.Cert.BackendAgreement
