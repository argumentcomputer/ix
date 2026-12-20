import IxCCAiur.IxVM.CanonicalMember

/-! # Opening an installed definition dependency

A dependency need not be a seed. Its lookup in the compiled checker's
environment supplies the owner bytes. A projection of a mutual definition
cannot coincide with a direct definition record.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement.DefinitionOrigin

open Ix.Kernel IxCCAiur.IxVM Wire IxonWire ClaimVerify WireLift VerifySemantics
open AxiomsTreeSemantics MutualMemberSemantics IxCC.AiurBackend.IxVMCertChain

variable {p : VerifyParams} {st : LoadedEnv} {env : Env .anon} {rt : WRoleTable}
    {raw : ByteArray} {c : Ixon.Constant} {d : Ixon.Definition}
    {addr : DigestWords} {limit nodes : Nat}

private theorem distinct {blk : DigestWords} {i : Nat}
    (small : i < 4^16) (ok : DigestWordsOk blk)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok c) (info : c.info = .defn d) :
    byteArrayOfByteList (serWProjConstant 7 i none blk) ≠ raw := by
  rw [ProjectionIndex.actual_bytes small ok]
  intro same
  have exactRead := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _
    (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ read).1).2.2
  rw [← same, ProjectionIndex.record_exact _ (addressOfDigestWords_size _)] at exactRead
  cases Except.ok.inj exactRead
  cases info

/-- The actual raw type and value passed to the kernel, with its two
annotations. Reducibility hints have no bearing on these expressions. -/
def Slots (env : Env .anon) (k : Key .anon) (root : RootConvCtx)
    (idx : Nat) (wd : WDef) : Prop :=
  ∃ ty val storedTy storedVal hint,
    (convertRootSlotCtx root (2*idx) wd.typ).toExpr? = some ty ∧
    (convertRootSlotCtx root (2*idx+1) wd.value).toExpr? = some val ∧
    env.find? k = some (.defnInfo ⟨k, levelParamsRange wd.lvls, storedTy⟩ storedVal hint) ∧
    Rules.Annot 0 ty storedTy ∧ Rules.Annot 0 val storedVal

/-- Shapes with a typed singleton or mutual definition origin. An opaque
    and an ordinary axiom both install an axiom header. -/
def ValueLike : Ix.Kernel.ConstantInfo .anon → Prop
  | .defnInfo .. | .thmInfo .. | .axiomInfo .. => True
  | _ => False

private theorem origin {ci : Ix.Kernel.ConstantInfo .anon}
    (shape : ValueLike ci)
    (ok : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (canonical : Ixon.deConstantExact raw = .ok c)
    (digest : blake3PureWords (byteListOfByteArray raw) = addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (found : env.find? (keyOfAddr rt addr) = some ci) :
    ConstBytesCollision p raw ∨
    (∃ i blk, i < 4^16 ∧ DigestWordsOk blk ∧
      byteArrayOfByteList (serWProjConstant 7 i none blk) = raw) ∨
    ∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧
      ofIxonConstant c = pc.c ∧
      DeclMatchesSingleton rt st.blobs addr pc.c ci := by
  obtain ⟨auth, _, inv, origins, _⟩ := run
  have storedName := Semantics.Env.find?_name found
  have notReserved : reservedBasisNames.contains ci.name = false := storedName ▸ ordinary
  have notAux : ci.name.isAux = false := storedName ▸ keyOfAddr_isAux_false rt _
  have width := digest ▸ digestWordsOk_blake3PureWords (byteListOfByteArray raw)
  obtain ⟨decl, loadedDecl, source, stored⟩ := origins ci (List.mem_of_find?_eq_some found)
  have origin : (∃ b j, MutsDefnMemberTyped rt st b j decl) ∨ SingletonDeclOrigin rt st decl := by
    rcases source with member | singleton | other
    · exact .inl member
    · exact .inr singleton
    cases decl with
    | defnDecl | thmDecl | opaqueDecl => cases other
    | axiomDecl =>
      rcases loadedDecl with impossible | ⟨a, lc, d, pre, lookup, info, converted, same⟩ |
          ⟨_, _, impossible, _⟩ | ⟨_, _, _, _, _, ⟨_, _, impossible⟩ | ⟨_, impossible⟩ | ⟨_, impossible⟩⟩
      · cases impossible
      · refine .inr ⟨a, lc, d, pre, lookup, ?_, converted, same⟩
        cases h : lc.c.info <;> rw [h] at info <;> first | contradiction | simp
      all_goals cases impossible
    | quotDecl | basisDecl =>
      exact (Bool.false_ne_true (notReserved.symm.trans (pinnedBasis_reserved ⟨_, stored⟩))).elim
    | indDecl =>
      rcases stored with pin | aux | ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩
      · exact (Bool.false_ne_true (notReserved.symm.trans (pinnedBasis_reserved pin))).elim
      · exact (Bool.false_ne_true (notAux.symm.trans aux)).elim
      all_goals cases shape
  rcases origin with ⟨b, j, lc, ms, wd, lookup, block, slot, member⟩ |
      ⟨a, lc, original, pre, lookup, _, converted, same⟩
  · have matched : DeclMatchesMutsDefnMember rt st.blobs b lc.c ms j wd ci :=
      ⟨decl, member, stored⟩
    obtain ⟨_, key, _, _, name, _⟩ := declMatchesMutsDefnMember_type_annot matched
    have eq := keyOfAddr_inj_of_authRoleTable auth (digestWordsOk_blake3PureWords _) width
      (key.symm.trans (name.symm.trans storedName))
    obtain ⟨bytes, pc, loaded, parse, cEq⟩ := inv.consts b lc lookup
    obtain ⟨atAddr, hash⟩ := readAuth_sound loaded
    have small := ProjectionIndex.memberIndex_lt (ok.2.1 _ (index_consts_mem atAddr))
      parse (by rw [cEq]; exact block) slot
    have image : LoadedBlockProjOrigin st 7 j none b :=
      ⟨lc, ms, .inl lookup, block, .inr (.inr (.inr ⟨rfl, ⟨wd, slot⟩, rfl⟩))⟩
    have clash := PartitionGlue.addressBlake3_eq_of_blake3PureWords_eq
      (a := _root_.Address.blake3Pure raw) (Blake3.Pure.hash raw).property
      (eq.trans (digest.symm.trans (by
        rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray])))
    by_cases same : byteArrayOfByteList (serWProjConstant 7 j none b) = raw
    · exact .inr (.inl ⟨j, b, small, hash ▸ digestWordsOk_blake3PureWords bytes, same⟩)
    exact .inl (.inr ⟨_, loadedBlockProjOrigin_to_blockProjImageIn inv image, same, clash⟩)
  · subst decl
    have named := wSingletonToDeclPre_decl_name converted
    have key : ci.name = keyOfAddr rt a := by
      cases original with
      | defnDecl | thmDecl =>
        obtain ⟨_, _, eq, _⟩ := stored
        rw [eq]
        exact named
      | axiomDecl | opaqueDecl =>
        obtain ⟨_, eq, _⟩ := stored
        rw [eq]
        exact named
      | quotDecl =>
        exact (Bool.false_ne_true (notReserved.symm.trans (pinnedBasis_reserved ⟨.quotK, stored⟩))).elim
      | basisDecl | indDecl => cases named
    obtain ⟨bytes, pc, loaded, parse, cEq⟩ := inv.consts a lc lookup
    obtain ⟨atAddr, hash⟩ := readAuth_sound loaded
    have sameAddr := keyOfAddr_inj_of_authRoleTable auth (hash ▸ digestWordsOk_blake3PureWords bytes)
      width (key.symm.trans storedName)
    rw [sameAddr] at converted atAddr hash
    by_cases eq : bytes = byteListOfByteArray raw
    · subst bytes
      obtain ⟨parsed, exactRead, projected⟩ := parseWConstantWithRefs_refines_deConstantExact parse
      cases Except.ok.inj (exactRead.symm.trans canonical)
      refine .inr (.inr ⟨pc, parse, projected, lc.hintTag, _, _, pre, ?_, rfl, stored⟩)
      rw [cEq]
      exact converted
    · obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk (ok.2.1 _ (index_consts_mem atAddr))
        (byteListOk_ofByteArray _) eq (hash.trans digest.symm)
      rw [byteArrayOfByteList_ofByteArray] at ne clash
      rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray] at digest
      exact .inl (.inl ⟨_, digest.symm ▸ index_consts_mem atAddr, ne, clash⟩)

theorem singleton {cv : Ix.Kernel.ConstantVal .anon} {value hint}
    (ok : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok c) (info : c.info = .defn d)
    (kind : d.kind = .defn) (safe : d.safety = .safe)
    (digest : blake3PureWords (byteListOfByteArray raw) = addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (found : env.find? (keyOfAddr rt addr) = some (.defnInfo cv value hint)) :
    ConstBytesCollision p raw ∨
    (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant c = pc.c) ∧
    Slots env (keyOfAddr rt addr) (theoremRootCtx rt st addr (ofIxonConstant c)) 0 (ofIxonDef d) := by
  have exactRead := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _
    (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ read).1).2.2
  rcases origin (by trivial) ok run exactRead digest ordinary found with clash | ⟨i,b,lt,bw,same⟩ |
    ⟨pc, parse, projected, matched⟩
  · exact .inl clash
  · exact (distinct lt bw read info same).elim
  rw [← projected] at matched
  have shape : (ofIxonConstant c).info = .defn (ofIxonDef d) := by
    simp only [ofIxonConstant, info, ofIxonConstInfo]
  have k : (ofIxonDef d).kind = .defn := by simp only [ofIxonDef, kind, ofIxonDefKind]
  have s : (ofIxonDef d).safety = .safe := by simp only [ofIxonDef, safe, ofIxonDefSafety]
  obtain ⟨_, _, _, _, _, _, readSlot, eq, typeAnn, valueAnn⟩ :=
    declMatchesSingleton_defn_annot matched shape k s
  simp only [wSingletonToDeclPre, shape, k, s] at readSlot
  split at readSlot
  · contradiction
  split at readSlot
  · contradiction
  cases readSlot
  rw [eq] at found
  exact .inr ⟨⟨pc, parse, projected⟩, _, _, _, _, _, by assumption, by assumption,
    found, typeAnn, valueAnn⟩

open private IxCC.AiurBackend.IxVMCertChain.ownerFromLookup from IxCCAiur.IxVM.CanonicalMember

/-- An installed definition at a canonical projection fixes the owner's
physical slot. Its 32-bit bound follows from the image the fold used. -/
theorem matchedMember {ci : Ix.Kernel.ConstantInfo .anon} (isValue : ValueLike ci) {owner : _root_.Address}
    {i : UInt64} {ms : Array Ixon.MutConst}
    (ok : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d))
    (digest : _root_.Address.blake3Pure raw = owner)
    (project : digestWordsOfAddress (_root_.Address.blake3Pure
      (Ixon.serConstant (ProjectionIndex.record i owner))) = addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (found : env.find? (keyOfAddr rt addr) = some ci) :
    ConstBytesCollision p (Ixon.serConstant (ProjectionIndex.record i owner)) ∨
    ConstBytesCollision p raw ∨
    (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant c = pc.c) ∧
    blake3PureWords (serWProjConstant 7 i.toNat none (digestWordsOfAddress owner)) = addr ∧
    DeclMatchesMutsDefnMember rt st.blobs (digestWordsOfAddress owner) (ofIxonConstant c)
      (ms.toList.map ofIxonMutConst) i.toNat (ofIxonDef d) ci := by
  have width : owner.hash.size = 32 := digest ▸ (Blake3.Pure.hash raw).property
  have tag : blake3PureWords (byteListOfByteArray (Ixon.serConstant (ProjectionIndex.record i owner))) =
      addr := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray, project]
  have smallOr : ConstBytesCollision p (Ixon.serConstant (ProjectionIndex.record i owner)) ∨
      i.toNat < 4 ^ 16 := by
    rcases origin isValue ok run (ProjectionIndex.record_exact i width) tag ordinary found with
      clash | ⟨_, _, lt, valid, image⟩ | ⟨_, _, projected, _, _, _, _, convert, _⟩
    · exact .inl clash
    · have eq := (ProjectionIndex.actual_eq lt valid width image).1
      exact .inr (eq ▸ lt)
    · rw [← projected] at convert
      cases convert
  rcases smallOr with clash | small
  · exact .inl clash
  have image := ProjectionIndex.record_bytes (i := i) small width
  have projHash : blake3PureWords (serWProjConstant 7 i.toNat none (digestWordsOfAddress owner)) =
      addr := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, image, project]
  have blockHash : blake3PureWords (byteListOfByteArray raw) = digestWordsOfAddress owner := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray, digest]
  rcases IxCC.AiurBackend.IxVMCertChain.ownerFromLookup ok run small blockHash projHash ordinary found with
    clash | clash | ⟨pc, members, wd, parse, wireInfo, wireSlot, matched⟩
  · exact .inl (image ▸ clash)
  · exact .inr (.inl clash)
  obtain ⟨parsed, actual, projected⟩ := parseWConstantWithRefs_refines_deConstantExact parse
  have canonical := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _
    (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ read).1).2.2
  cases Except.ok.inj (actual.symm.trans canonical)
  have shape : pc.c.info = .muts (ms.toList.map ofIxonMutConst) := by
    rw [← projected]
    simp only [ofIxonConstant, info, ofIxonConstInfo]
  have atIndex : (ms.toList.map ofIxonMutConst)[i.toNat]? = some (.defn (ofIxonDef d)) := by
    rw [List.getElem?_map, Array.getElem?_toList, slot]
    rfl
  cases WConstInfo.muts.inj (wireInfo.symm.trans shape)
  cases WMutConst.defn.inj (Option.some.inj (wireSlot.symm.trans atIndex))
  rw [← projected] at matched
  exact .inr (.inr ⟨⟨pc, parse, projected⟩, projHash, matched⟩)

/-- Type conversion and annotation for an installed theorem or opaque header. -/
def HeaderSlot (ci : Ix.Kernel.ConstantInfo .anon) (root : RootConvCtx)
    (idx : Nat) (wd : WDef) : Prop :=
  ∃ ty, (convertRootSlotCtx root (2*idx) wd.typ).toExpr? = some ty ∧
    ci.toConstantVal.levelParams = levelParamsRange wd.lvls ∧
    Rules.Annot 0 ty ci.toConstantVal.type

theorem singletonHeader {ci : Ix.Kernel.ConstantInfo .anon} (isValue : ValueLike ci)
    (ok : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok c) (info : c.info = .defn d)
    (kind : d.kind ≠ .defn)
    (digest : blake3PureWords (byteListOfByteArray raw) = addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (found : env.find? (keyOfAddr rt addr) = some ci) :
    ConstBytesCollision p raw ∨
    (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant c = pc.c) ∧
    HeaderSlot ci (theoremRootCtx rt st addr (ofIxonConstant c)) 0 (ofIxonDef d) := by
  have exactRead := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _
    (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ read).1).2.2
  rcases origin isValue ok run exactRead digest ordinary found with clash | ⟨i,b,lt,bw,same⟩ |
    ⟨pc, parse, projected, matched⟩
  · exact .inl clash
  · exact (distinct lt bw read info same).elim
  rw [← projected] at matched
  have shape : (ofIxonConstant c).info = .defn (ofIxonDef d) := by
    simp only [ofIxonConstant, info, ofIxonConstInfo]
  obtain ⟨_, _, _, _, conv, same, _, levels, ann⟩ :=
    declMatchesSingleton_type_annot matched (.inl ⟨_, shape⟩)
  refine .inr ⟨⟨pc, parse, projected⟩, ?_⟩
  have nonDef : (ofIxonDef d).kind ≠ .defn := by
    cases k : d.kind <;> simp only [ofIxonDef, k, ofIxonDefKind] <;> first | contradiction | exact nofun
  simp only [wSingletonToDeclPre, shape] at conv
  split at conv
  · contradiction
  case' h_3 =>
    split at conv
    · cases conv
  all_goals
    split at conv
    · cases conv
    split at conv
    · cases conv
    cases conv
    cases same
    exact ⟨_, by assumption, levels, ann⟩

theorem member {cv : Ix.Kernel.ConstantVal .anon} {value hint} {owner : _root_.Address}
    {i : UInt64} {ms : Array Ixon.MutConst}
    (ok : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .defn)
    (digest : _root_.Address.blake3Pure raw = owner)
    (project : digestWordsOfAddress (_root_.Address.blake3Pure
      (Ixon.serConstant (ProjectionIndex.record i owner))) = addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (found : env.find? (keyOfAddr rt addr) = some (.defnInfo cv value hint)) :
    ConstBytesCollision p (Ixon.serConstant (ProjectionIndex.record i owner)) ∨
    ConstBytesCollision p raw ∨
    (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant c = pc.c) ∧
    Slots env (keyOfAddr rt addr) (mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
      (ofIxonConstant c) (ms.toList.map ofIxonMutConst)) i.toNat (ofIxonDef d) := by
  rcases matchedMember (by trivial) ok run read info slot digest project ordinary found with
    clash | clash | ⟨parsed, projHash, matched⟩
  · exact .inl clash
  · exact .inr (.inl clash)
  obtain ⟨_, ⟨cv₀, val₀, name, levels, typ, val, casesD⟩, stored⟩ := matched
  have k : (ofIxonDef d).kind = .defn := by simp only [ofIxonDef, kind, ofIxonDefKind]
  rcases casesD with ⟨_, _, _, rfl⟩ | ⟨bad, _⟩ | ⟨bad, _⟩
  · obtain ⟨_, _, eq, typeAnn, valueAnn⟩ := stored
    rw [projHash] at name
    rw [eq, name, levels] at found
    exact .inr (.inr ⟨parsed, _, _, _, _, _, typ, val, found, typeAnn, valueAnn⟩)
  · cases k.symm.trans bad
  · cases k.symm.trans bad

end Ix.Cert.BackendAgreement.DefinitionOrigin
