import IxCCAiur.IxVM.TheoremConsumer
import IxCCAiur.IxVM.ProjectionIndex

/-! # Canonical mutual theorem openings

The seed lookup authenticates the projection record. The origin of the
installed declaration identifies the owner that the collector read. These
two records have separate run-scoped collision alternatives.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.IxVMCertChain

open Ix.Kernel IxCCAiur.IxVM Wire IxonWire ClaimVerify WireLift VerifySemantics
open AxiomsTreeSemantics MutualMemberSemantics

universe u

variable {p : VerifyParams} {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon}
  {binding addr blk : DigestWords} {idx : Nat} {raw : ByteArray}

private def MemberOrigin (p : VerifyParams) (rt : WRoleTable) (st : LoadedEnv)
    (ci : ConstantInfo .anon) (raw : ByteArray) (blk : DigestWords) (idx : Nat) : Prop :=
  ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) ∨
  ConstBytesCollision p raw ∨
  ∃ pc ms wd, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧
    pc.c.info = .muts ms ∧ ms[idx]? = some (.defn wd) ∧
    DeclMatchesMutsDefnMember rt st.blobs blk pc.c ms idx wd ci

/-- Equality of projection images identifies the owner and index. Both
indices are bounded by actual parsers, independently of the caller. -/
private theorem loadedMember {ci : ConstantInfo .anon} {d : Declaration .anon}
    {b : DigestWords} {j : Nat}
    (ok : PartitionGlue.ParamsByteListOk p) (auth : AuthRoleTableIn p binding rt)
    (inv : LoadedEnvInv p.index st)
    (small : idx < 4294967296)
    (digest : blake3PureWords (byteListOfByteArray raw) = blk)
    (name : ci.name = keyOfAddr rt (blake3PureWords (serWProjConstant 7 idx none blk)))
    (typed : MutsDefnMemberTyped rt st b j d) (stored : StoredFromDecl d ci) :
    MemberOrigin p rt st ci raw blk idx := by
  obtain ⟨lc, ms, wd, lookup, info, slot, decl⟩ := typed
  have matched : DeclMatchesMutsDefnMember rt st.blobs b lc.c ms j wd ci :=
    ⟨d, decl, stored⟩
  obtain ⟨cv, key, _, _, cvName, _⟩ := declMatchesMutsDefnMember_type_annot matched
  have k := key.symm.trans (cvName.symm.trans name)
  have equal := keyOfAddr_inj_of_authRoleTable auth (digestWordsOk_blake3PureWords _)
    (digestWordsOk_blake3PureWords _) k
  by_cases same : serWProjConstant 7 j none b = serWProjConstant 7 idx none blk
  · obtain ⟨bytes, pc, read, parse, cEq⟩ := inv.consts b lc lookup
    obtain ⟨atAddr, hash⟩ := readAuth_sound read
    have mem := index_consts_mem atAddr
    have boundary := ProjectionIndex.memberIndex_lt (ok.2.1 _ mem) parse (by rw [cEq]; exact info) slot
    obtain ⟨rfl, rfl⟩ := ProjectionIndex.serWProjConstant7_inj boundary small
      (hash ▸ digestWordsOk_blake3PureWords bytes)
      (digest ▸ digestWordsOk_blake3PureWords (byteListOfByteArray raw)) same
    by_cases exactBytes : bytes = byteListOfByteArray raw
    · rw [← cEq] at info matched
      exact .inr (.inr ⟨pc, ms, wd, exactBytes ▸ parse, info, slot, matched⟩)
    obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk (ok.2.1 _ mem)
      (byteListOk_ofByteArray raw) exactBytes (hash.trans digest.symm)
    rw [byteArrayOfByteList_ofByteArray] at ne clash
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray] at digest
    exact .inr (.inl (.inl ⟨bytes, digest.symm ▸ mem, ne, clash⟩))
  · obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk
      (byteListOk_serWProjConstant _ _ _ _) (byteListOk_serWProjConstant _ _ _ _) same equal
    have origin : LoadedBlockProjOrigin st 7 j none b :=
      ⟨lc, ms, .inl lookup, info, .inr (.inr (.inr ⟨rfl, ⟨wd, slot⟩, rfl⟩))⟩
    exact .inl (.inr ⟨_, loadedBlockProjOrigin_to_blockProjImageIn inv origin, ne, clash⟩)

/-- A projection can never be the singleton or recursor that installed a
constant. Equality of their keys therefore exposes a byte collision. -/
private theorem directCollision {a : DigestWords} {c : WConstant}
    (ok : PartitionGlue.ParamsByteListOk p) (auth : AuthRoleTableIn p binding rt)
    (loaded : AuthConstStoreEq p.index a c)
    (key : keyOfAddr rt a =
      keyOfAddr rt (blake3PureWords (serWProjConstant 7 idx none blk)))
    (shape : ∀ i b, c.info ≠ .dPrj i b) :
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) := by
  obtain ⟨bytes, pc, read, parse, cEq⟩ := loaded
  obtain ⟨atAddr, hash⟩ := readAuth_sound read
  have eq := keyOfAddr_inj_of_authRoleTable auth
    (hash ▸ digestWordsOk_blake3PureWords bytes) (digestWordsOk_blake3PureWords _)
    key
  have different : bytes ≠ serWProjConstant 7 idx none blk := by
    intro same
    rw [same] at parse
    obtain ⟨i, b, prj⟩ := serWProjConstant7_parse_dPrj parse
    exact shape i b (cEq ▸ prj)
  have mem := index_consts_mem atAddr
  obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk (ok.2.1 _ mem)
    (byteListOk_serWProjConstant _ _ _ _) different (hash.trans eq)
  refine .inl ⟨bytes, ?_, ne, clash⟩
  rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, ← eq]
  exact mem

private theorem ownerFromLookup {ci : ConstantInfo .anon}
    (ok : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st env)
    (small : idx < 4294967296)
    (digest : blake3PureWords (byteListOfByteArray raw) = blk)
    (project : blake3PureWords (serWProjConstant 7 idx none blk) = addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (found : env.find? (keyOfAddr rt addr) = some ci) :
    MemberOrigin p rt st ci raw blk idx := by
  subst addr
  obtain ⟨auth, _, inv, origin, _⟩ := run
  have name := Semantics.Env.find?_name found
  have notAux : ci.name.isAux = false := name ▸ keyOfAddr_isAux_false rt _
  have notReserved : reservedBasisNames.contains ci.name = false := name ▸ ordinary
  have direct : ∀ a c, AuthConstStoreEq p.index a c →
      ci.name = keyOfAddr rt a → (∀ i b, c.info ≠ .dPrj i b) →
      ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none blk)) := by
    intro a c loaded key
    exact directCollision ok auth loaded (key.symm.trans name)
  have projected : ∀ v j opt b, (v = 4 ∨ v = 5 ∨ v = 6) → LoadedBlockProjOrigin st v j opt b →
      ci.name = keyOfAddr rt (blake3PureWords (serWProjConstant v j opt b)) →
      MemberOrigin p rt st ci raw blk idx := by
    intro v j opt b variant loaded k
    have same : keyOfAddr rt (blake3PureWords (serWProjConstant v j opt b)) =
        keyOfAddr rt (blake3PureWords (serWProjConstant 7 idx none blk)) := by
      exact k.symm.trans name
    have hash := keyOfAddr_inj_of_authRoleTable auth
      (digestWordsOk_blake3PureWords _) (digestWordsOk_blake3PureWords _) same
    obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk
      (byteListOk_serWProjConstant _ _ _ _) (byteListOk_serWProjConstant _ _ _ _)
      (serWProjConstant_ne_of_variant variant) hash
    exact .inl (.inr ⟨_, loadedBlockProjOrigin_to_blockProjImageIn inv loaded, ne, clash⟩)
  obtain ⟨d, fromLoaded, typed, stored⟩ := origin ci (List.mem_of_find?_eq_some found)
  rcases typed with ⟨b, j, member⟩ | singleton | other
  · exact loadedMember ok auth inv small digest name member stored
  · obtain ⟨a, lc, d₀, pre, lookup, shape, convert, same⟩ := singleton
    apply Or.inl
    have named := wSingletonToDeclPre_decl_name convert
    have key : ci.name = keyOfAddr rt a := by
      rcases same with rfl
      · cases d with
        | defnDecl | thmDecl => obtain ⟨_, _, rfl, _⟩ := stored; exact named
        | axiomDecl | opaqueDecl => obtain ⟨_, rfl, _⟩ := stored; exact named
        | quotDecl =>
          exact (Bool.false_ne_true (notReserved.symm.trans (pinnedBasis_reserved ⟨.quotK, stored⟩))).elim
        | basisDecl | indDecl => cases named
    apply direct a lc.c (inv.consts _ _ lookup) key
    intro i b proj
    rcases shape with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [proj] at h <;> cases h
  rcases fromLoaded with rfl | ⟨a, lc, d₀, pre, lookup, info, convert, same⟩ |
      ⟨block, n, rfl, sources⟩ | ⟨j, b, cv, loaded, key, shape⟩
  · exact (Bool.false_ne_true (notReserved.symm.trans (pinnedBasis_reserved ⟨.punitK, stored⟩))).elim
  · apply Or.inl
    have named := wSingletonToDeclPre_decl_name convert
    have key : ci.name = keyOfAddr rt a := by
      rcases same with rfl
      · cases d with
        | axiomDecl => obtain ⟨_, rfl, _⟩ := stored; exact named
        | quotDecl =>
          exact (Bool.false_ne_true (notReserved.symm.trans (pinnedBasis_reserved ⟨.quotK, stored⟩))).elim
        | basisDecl | indDecl => cases named
        | defnDecl | thmDecl | opaqueDecl => cases other
    apply direct a lc.c (inv.consts _ _ lookup) key
    intro i b proj
    rw [proj] at info
    exact info
  · rcases stored with pinned | aux | ⟨ci₀, mem, eq, _⟩
    · exact (Bool.false_ne_true (notReserved.symm.trans (pinnedBasis_reserved pinned))).elim
    · exact (Bool.false_ne_true (notAux.symm.trans aux)).elim
    rcases sources ci₀ mem with aux | reserved | ⟨v, j, opt, b, variant, loaded, k⟩ |
        ⟨a, lc, r, lookup, info, k⟩ | ⟨k, lc, r, mem, info, key⟩
    · rw [← eq, notAux] at aux; cases aux
    · rw [← eq, notReserved] at reserved; cases reserved
    · rw [← eq] at k
      exact projected _ _ _ _ variant loaded k
    · exact .inl (direct a lc.c (inv.consts _ _ lookup) (eq.trans k)
        (by intro i b; rw [info]; exact nofun))
    · exact .inl (direct lc.addr lc.c (inv.recs k lc mem).1 (eq.trans key)
        (by intro i b; rw [info]; exact nofun))
  · rcases shape with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact other.elim

private theorem seedProjection {a : _root_.Address} {i : UInt64}
    (ok : PartitionGlue.ParamsByteListOk p) (width : a.hash.size = 32)
    (project : digestWordsOfAddress (_root_.Address.blake3Pure
      (Ixon.serConstant (ProjectionIndex.record i a))) = addr)
    (seed : SeedStoredInEnv rt p env addr) :
    ConstBytesCollision p (Ixon.serConstant (ProjectionIndex.record i a)) ∨
    i.toNat < 4294967296 ∧ ∃ ci, env.find? (keyOfAddr rt addr) = some ci := by
  let image := Ixon.serConstant (ProjectionIndex.record i a)
  obtain ⟨actual, pc, mem, hash, parse, kept⟩ := seed
  by_cases same : actual = byteListOfByteArray image
  · rw [same] at parse
    obtain ⟨c, exactRead, eq⟩ := parseWConstantWithRefs_refines_deConstantExact parse
    cases Except.ok.inj (exactRead.symm.trans (ProjectionIndex.record_exact i width))
    have shape : pc.c.info = .dPrj i.toNat (digestWordsOfAddress a) := by
      rw [← eq]
      rfl
    rw [shape] at kept
    exact .inr ⟨ProjectionIndex.projectionIndex_lt (byteListOk_ofByteArray _) parse shape, kept⟩
  · have h : blake3PureWords (byteListOfByteArray image) = addr := by
      rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray]
      exact project
    obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk (ok.2.1 _ mem)
      (byteListOk_ofByteArray _) same (hash.trans h.symm)
    rw [byteArrayOfByteList_ofByteArray] at ne clash
    exact .inl (.inl ⟨actual, project.symm ▸ mem, ne, clash⟩)

/-- The definition projection used by the compiled reader is byte-for-byte
the IxCK serialization of the same owner and physical index. -/
theorem definitionProjectionBytes_eq {i : UInt64} {a : _root_.Address}
    (small : i.toNat < 4294967296) (width : a.hash.size = 32) :
    byteArrayOfByteList (serWProjConstant 7 i.toNat none (digestWordsOfAddress a)) =
      Ixon.serConstant ⟨.dPrj ⟨i, a⟩, #[], #[], #[], #[]⟩ :=
  ProjectionIndex.record_bytes small width

/-- A self-contained Check targeting a canonical definition projection.
The IxCK decoder supplies the complete mutual block. The authenticated
run supplies the parser results and the bounds on both indices. The
statement and proof occupy consecutive slots in physical member order. -/
theorem CompiledReceipt.canonicalMemberTheorem {V : Type u} [SetTheory V]
    {p : VerifyParams} {d : DigestWords}
    (h : CompiledReceipt p d) {claim roles raw : ByteArray} {ctx : Ix.ClaimContext}
    {limit nodes : Nat} {decl : Ixon.Constant} {ms : Array Ixon.MutConst}
    {thm : Ixon.Definition} {i : UInt64} {target : _root_.Address}
    (digest : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (decode : Ix.Claim.de claim = .ok (.check ctx target none))
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : _root_.Address.blake3Pure roles = ctx.binding)
    (table : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress target)) = false)
    (project : _root_.Address.blake3Pure (Ixon.serConstant
      ⟨.dPrj ⟨i, _root_.Address.blake3Pure raw⟩, #[], #[], #[], #[]⟩) = target)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok decl)
    (info : decl.info = .muts ms) (atIndex : ms[i.toNat]? = some (.defn thm))
    (kind : thm.kind = .thm) :
    let owner := _root_.Address.blake3Pure raw
    let image := Ixon.serConstant ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩
    ClaimBytesCollision p claim ∨
    RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) roles ∨
    ConstBytesCollision p image ∨ ConstBytesCollision p raw ∨
    ∃ st env,
      CheckRun p rt st env ∧
      BlobTrieAuthIn p st.blobs ∧ Model.ThmTyped env ∧
      (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant decl = pc.c) ∧
      TheoremSlots V env (keyOfAddr rt (digestWordsOfAddress target))
        (mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
          (ofIxonConstant decl) (ms.toList.map ofIxonMutConst)) (2 * i.toNat) (ofIxonDef thm) := by
  intro owner image
  rcases h.theoremAt (V := V) digest decode spec binding table ordinary with col | col |
      ⟨st, env, seed, run, blobs, ⟨model⟩, typed, _⟩
  · exact .inl col
  · exact .inr (.inl col)
  refine .inr (.inr ?_)
  have ok := h.valid
  have width : owner.hash.size = 32 := (Blake3.Pure.hash raw).property
  rcases seedProjection (i := i) ok width (congrArg digestWordsOfAddress project) seed with
      col | ⟨small, ci, found⟩
  · exact .inl col
  have imageEq : byteArrayOfByteList (serWProjConstant 7 i.toNat none
      (digestWordsOfAddress owner)) = image :=
    definitionProjectionBytes_eq small (Blake3.Pure.hash raw).property
  have projectWire : blake3PureWords (serWProjConstant 7 i.toNat none
      (digestWordsOfAddress owner)) = digestWordsOfAddress target := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, imageEq, project]
  have hash : blake3PureWords (byteListOfByteArray raw) = digestWordsOfAddress owner := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray]
  rw [← imageEq]
  rcases ownerFromLookup ok run small hash projectWire ordinary found with
      col | col | ⟨pc, members, wd, parse, wireInfo, wireSlot, actual⟩
  · exact .inl col
  · exact .inr (.inl col)
  obtain ⟨parsed, exactRead, projection⟩ := parseWConstantWithRefs_refines_deConstantExact parse
  have bounded := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ read).1
  have canonical := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _ bounded).2.2
  cases Except.ok.inj (exactRead.symm.trans canonical)
  have shape : pc.c.info = .muts (ms.toList.map ofIxonMutConst) := by
    rw [← projection]; simp only [ofIxonConstant, info, ofIxonConstInfo]
  have slot : (ms.toList.map ofIxonMutConst)[i.toNat]? = some (.defn (ofIxonDef thm)) := by
    rw [List.getElem?_map, Array.getElem?_toList, atIndex]
    rfl
  have k : (ofIxonDef thm).kind = .thm := by simp only [ofIxonDef, kind, ofIxonDefKind]
  cases WConstInfo.muts.inj (wireInfo.symm.trans shape)
  cases WMutConst.defn.inj (Option.some.inj (wireSlot.symm.trans slot))
  rw [← projection] at actual
  obtain ⟨_, ⟨cv, _, name, levels, ty, val, form⟩, stored⟩ := actual
  rcases form with ⟨hk, _⟩ | ⟨_, rfl⟩ | ⟨hk, _⟩
  · rw [k] at hk; cases hk
  · obtain ⟨_, _, rfl, hty, hval⟩ := stored
    rw [projectWire] at name
    rw [name, levels] at found
    exact .inr (.inr ⟨_, _, run, blobs, typed, ⟨pc, parse, projection⟩,
      _, _, ty, val,
      theoremAt_of_lookup model found hty hval (.inr rfl), _, _, found, hty, hval⟩)
  · rw [k] at hk; cases hk

theorem IxVMKernelConclusion.canonicalMemberTheorem {V : Type u} [SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : DigestWords}
    (h : IxVMKernelConclusion V p d) {claim roles raw : ByteArray} {ctx : Ix.ClaimContext}
    {limit nodes : Nat} {decl : Ixon.Constant} {ms : Array Ixon.MutConst}
    {thm : Ixon.Definition} {i : UInt64} {target : _root_.Address}
    (digest : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (decode : Ix.Claim.de claim = .ok (.check ctx target none))
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : _root_.Address.blake3Pure roles = ctx.binding)
    (table : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress target)) = false)
    (project : _root_.Address.blake3Pure (Ixon.serConstant
      ⟨.dPrj ⟨i, _root_.Address.blake3Pure raw⟩, #[], #[], #[], #[]⟩) = target)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok decl)
    (info : decl.info = .muts ms) (atIndex : ms[i.toNat]? = some (.defn thm))
    (kind : thm.kind = .thm) :
    let params := toPureVerifyParams p
    let owner := _root_.Address.blake3Pure raw
    let image := Ixon.serConstant ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩
    ClaimBytesCollision params claim ∨
    RoleTableBytesCollision params (digestWordsOfAddress ctx.binding) roles ∨
    ConstBytesCollision params image ∨ ConstBytesCollision params raw ∨
    ∃ st env,
      CheckRun params rt st env ∧
      BlobTrieAuthIn params st.blobs ∧ Model.ThmTyped env ∧
      (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant decl = pc.c) ∧
      TheoremSlots V env (keyOfAddr rt (digestWordsOfAddress target))
        (mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
          (ofIxonConstant decl) (ms.toList.map ofIxonMutConst)) (2 * i.toNat) (ofIxonDef thm) :=
  h.receipt.canonicalMemberTheorem (V := V) digest decode spec binding table ordinary project read info atIndex kind

end IxCC.AiurBackend.IxVMCertChain

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.definitionProjectionBytes_eq
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.canonicalMemberTheorem
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.canonicalMemberTheorem
  [propext, Classical.choice, Quot.sound]
