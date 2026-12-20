import IxCK.Ixon.Verify.Canonical
import IxCCAiur.IxVM.CollectorKeys
import IxCCAiur.IxVM.EvalSound
import IxCCAiur.IxVM.CompiledReceipt
import IxCCAiur.IxVM.MutualMemberSemantics
import IxCK.Kernel.Admission.TheoremAt

/-! # A theorem selected by a compiled Check claim

The caller supplies the claim, binding and declaration bytes. The verifier's
store supplies the literal blobs and reference map. The two declaration
forms use different slots, but both yield the same kernel theorem lookup.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.IxVMCertChain

open Ix.Kernel IxCCAiur.IxVM Wire IxonWire ClaimVerify WireLift VerifySemantics
open AxiomsTreeSemantics MutualMemberSemantics

universe u

/-- Conversion of the statement and proof at consecutive root slots. -/
def TheoremSlots (V : Type u) [SetTheory V] (env : Env .anon) (key : Key .anon)
    (ctx : RootConvCtx) (slot : Nat) (wd : WDef) : Prop :=
  ∃ ty proof,
    (convertRootSlotCtx ctx slot wd.typ).toExpr? = some ty ∧
    (convertRootSlotCtx ctx (slot + 1) wd.value).toExpr? = some proof ∧
    TheoremAt V env key (levelParamsRange wd.lvls) ty proof ∧
    ∃ storedTy storedProof,
      env.find? key = some (.thmInfo ⟨key, levelParamsRange wd.lvls, storedTy⟩ storedProof) ∧
      Rules.Annot 0 ty storedTy ∧ Rules.Annot 0 proof storedProof

/-- The singleton's own address is an ordinary key. Other references use
the same role table that selects the declaration key. -/
def theoremRootCtx (rt : WRoleTable) (st : LoadedEnv) (addr : DigestWords)
    (c : WConstant) : RootConvCtx :=
  mkRootConvCtx
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := idxKeyInsert .empty 0 (keyOfAddr rt addr)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
    c.binders false 0 c.sharing

variable {V : Type u} [SetTheory V] {env : Env .anon} {rt : WRoleTable}
  {st : LoadedEnv} {ci : ConstantInfo .anon} {addr : DigestWords} {wd : WDef}
  {c : WConstant}

private theorem singletonSlots (model : Model V env)
    (found : env.find? (keyOfAddr rt addr) = some ci)
    (matchDecl : DeclMatchesSingleton rt st.blobs addr c ci)
    (info : c.info = .defn wd) (kind : wd.kind = .thm) :
    TheoremSlots V env (keyOfAddr rt addr) (theoremRootCtx rt st addr c) 0 wd := by
  obtain ⟨_, _, _, _, read, same, stored⟩ := matchDecl
  simp only [wSingletonToDeclPre, info, kind] at read
  split at read
  · cases read
  split at read
  · cases read
  cases read
  rcases same with rfl
  · obtain ⟨_, _, rfl, hty, hval⟩ := stored
    exact ⟨_, _, by assumption, by assumption, theoremAt_of_lookup model found hty hval (.inr rfl),
      _, _, found, hty, hval⟩

private theorem memberSlots {blk : DigestWords} {ms : List WMutConst} {idx : Nat}
    (model : Model V env)
    (found : env.find? (keyOfAddr rt (blake3PureWords (serWProjConstant 7 idx none blk))) = some ci)
    (matchDecl : DeclMatchesMutsDefnMember rt st.blobs blk c ms idx wd ci)
    (kind : wd.kind = .thm) :
    TheoremSlots V env (keyOfAddr rt (blake3PureWords (serWProjConstant 7 idx none blk)))
      (mutsDefnRootCtx rt st.blobs blk c ms) (2 * idx) wd := by
  obtain ⟨_, ⟨cv, _, name, levels, ty, val, shape⟩, stored⟩ := matchDecl
  rcases shape with ⟨hk, _⟩ | ⟨_, rfl⟩ | ⟨hk, _⟩
  · rw [kind] at hk; cases hk
  · obtain ⟨_, _, rfl, hty, hval⟩ := stored
    rw [name, levels] at found
    exact ⟨_, _, ty, val, theoremAt_of_lookup model found hty hval (.inr rfl),
      _, _, found, hty, hval⟩
  · rw [kind] at hk; cases hk

private theorem seedLookup {p : VerifyParams} {raw : ByteList}
    (ok : PartitionGlue.ParamsByteListOk p) (seed : SeedStoredInEnv rt p env addr)
    (rawOk : ByteListOk raw) (hash : blake3PureWords raw = addr)
    (single : ∀ pc, parseWConstantWithRefs raw = some pc → ∀ ms, pc.c.info ≠ .muts ms) :
    (∃ ci, env.find? (keyOfAddr rt addr) = some ci) ∨
      ConstBytesCollision p (byteArrayOfByteList raw) := by
  obtain ⟨actual, pc, mem, digest, parse, kept⟩ := seed
  by_cases eq : actual = raw
  · subst actual
    left
    cases info : pc.c.info <;> rw [info] at kept <;> first | exact kept | exact (single pc parse _ info).elim
  · obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk (ok.2.1 _ mem) rawOk eq
      (digest.trans hash.symm)
    refine .inr (.inl ⟨actual, ?_, ne, clash⟩)
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, hash]
    exact mem

/-- A caller can open the selected address as a single theorem or as the
canonical projection of a theorem from a mutual definition block.
The parsed member position supplies the projection index bound. -/
def TheoremOpenings (V : Type u) [SetTheory V] (p : VerifyParams) (rt : WRoleTable)
    (st : LoadedEnv) (env : Env .anon) (addr : DigestWords) : Prop :=
  (∀ raw pc wd, parseWConstantWithRefs (byteListOfByteArray raw) = some pc →
    pc.c.info = .defn wd → wd.kind = .thm →
    digestWordsOfAddress (_root_.Address.blake3Pure raw) = addr →
    ConstBytesCollision p raw ∨
      TheoremSlots V env (keyOfAddr rt addr) (theoremRootCtx rt st addr pc.c) 0 wd) ∧
  (∀ raw pc ms idx wd, parseWConstantWithRefs (byteListOfByteArray raw) = some pc →
    pc.c.info = .muts ms → ms[idx]? = some (.defn wd) → wd.kind = .thm →
    let blk := digestWordsOfAddress (_root_.Address.blake3Pure raw)
    let image := serWProjConstant 7 idx none blk
    blake3PureWords image = addr →
    ConstBytesCollision p (byteArrayOfByteList image) ∨ ConstBytesCollision p raw ∨
      TheoremSlots V env (keyOfAddr rt addr)
        (mutsDefnRootCtx rt st.blobs blk pc.c ms) (2 * idx) wd)

private theorem openings {p : VerifyParams} {binding : DigestWords}
    (ok : PartitionGlue.ParamsByteListOk p) (model : Model V env)
    (auth : AuthRoleTableIn p binding rt) (inv : LoadedEnvInv p.index st)
    (origin : ∀ ci ∈ env.consts, ConstOriginTyped rt st ci)
    (seed : SeedStoredInEnv rt p env addr)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt addr) = false) :
    TheoremOpenings V p rt st env addr := by
  constructor
  · intro raw pc wd parse info kind hash
    have digest : blake3PureWords (byteListOfByteArray raw) = addr := by
      rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray, hash]
    have find := seedLookup ok seed (byteListOk_ofByteArray raw) digest (by
      intro other read ms
      cases Option.some.inj (read.symm.trans parse)
      rw [info]; exact nofun)
    rw [byteArrayOfByteList_ofByteArray] at find
    rcases find with ⟨ci, found⟩ | collision
    · have source := constOriginTyped_to_inLoaded (origin ci (List.mem_of_find?_eq_some found))
      rcases singleton_keptIn_of_origin_runHashed ok (byteListOk_ofByteArray raw) auth inv
          found source digest parse (.inl ⟨wd, info⟩) with decl | pin | collision
      · exact .inr (singletonSlots model found decl info kind)
      · rw [ordinary] at pin; cases pin
      · rw [byteArrayOfByteList_ofByteArray] at collision
        exact .inl collision
    · exact .inl collision
  · intro raw pc ms idx wd parse info atIdx kind blk image hash
    have digest : blake3PureWords (byteListOfByteArray raw) = blk := by
      rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray]
    subst addr
    rcases seedLookup ok seed (byteListOk_serWProjConstant 7 idx none blk) rfl (by
        intro other read _
        obtain ⟨_, _, prj⟩ := serWProjConstant7_parse_dPrj read
        rw [prj]; exact nofun) with ⟨ci, found⟩ | collision
    · have source := origin ci (List.mem_of_find?_eq_some found)
      rcases mutsDefnMember_keptIn_of_origin_runHashed ok (byteListOk_ofByteArray raw)
          auth inv rfl found source digest parse info atIdx with decl | pin | coll | coll
      · exact .inr (.inr (memberSlots model found decl kind))
      · exact (Bool.false_ne_true (ordinary.symm.trans pin)).elim
      · exact .inl coll
      · rw [byteArrayOfByteList_ofByteArray] at coll
        exact .inr (.inl coll)
    · exact .inl collision

/-- The decoded public claim selects the key. The claim and role comparison
use only the caller's bytes. The same successful kernel call gives the model
and the proof's typing derivation, even with arbitrary collector advice. -/
theorem CompiledReceipt.theoremAt {p : VerifyParams} {d : DigestWords}
    (h : CompiledReceipt p d) {claim roles : ByteArray} {ctx : Ix.ClaimContext}
    {target : _root_.Address}
    (digest : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (decode : Ix.Claim.de claim = .ok (.check ctx target none))
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : _root_.Address.blake3Pure roles = ctx.binding)
    (table : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress target)) = false) :
    ClaimBytesCollision p claim ∨
    RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) roles ∨
    ∃ st env,
      SeedStoredInEnv rt p env (digestWordsOfAddress target) ∧
      CheckRun p rt st env ∧
      BlobTrieAuthIn p st.blobs ∧ Nonempty (Model V env) ∧ Model.ThmTyped env ∧
      TheoremOpenings V p rt st env (digestWordsOfAddress target) := by
  have ok := h.valid
  obtain ⟨_, verified, claimHash, _⟩ := h
  rcases claim_eq_or_claimBytesCollision (p := p) (claimHash.trans digest.symm) with eq | col
  · right
    have claimEq : p.claim = byteListOfByteArray claim := by
      rw [← eq, byteListOfByteArray_ofByteList ok.1]
    have wire := claimDe_check_refines_wire spec decode
    rw [← claimEq] at wire
    obtain ⟨hdr, kind, validator, ctxOk, bind, _, targetOk, targetEq, _, asm, _⟩ := wire
    have val : (parseClaimHeader p.claim).validator = 3 ∨
        (parseClaimHeader p.claim).validator = 4 := by
      rw [validator]; split <;> simp
    have hr := (parseClaimHeader_reads ok.1 rfl hdr (.inr (.inl ⟨kind, val⟩))).1
    obtain ⟨bindOk, _, rest, _⟩ := parseClaimContext_reads hr rfl ctxOk
    have addrOk := (parseAddrWords_reads rest rfl targetOk).1
    have b := congrArg digestWordsOfAddress bind
    have a := congrArg digestWordsOfAddress targetEq
    rw [digestWordsOfAddress_ofDigestWords bindOk] at b
    rw [digestWordsOfAddress_ofDigestWords addrOk] at a
    have sc : ClaimBytesSelfContained p.claim := by
      simp only [ClaimBytesSelfContained, kind]
      split at asm
      · cases asm
      · exact Bool.eq_false_iff.mpr (by assumption)
    have frontier := claimStoreFrontier_eq_none_of_claimBytes (p := p)
      (d0 := d.w0) (d1 := d.w1) (d2 := d.w2) (d3 := d.w3)
      (d4 := d.w4) (d5 := d.w5) (d6 := d.w6) (d7 := d.w7) sc
    obtain ⟨_, actual, st, env, run⟩ :=
      verify_check_selfContained_semantic_typed_run V verified kind frontier
    obtain ⟨auth, seed, inv, origin, _, _, _, _, _, _, checked, _⟩ := id run
    rw [b] at auth
    rw [a] at seed
    rcases authRoleTableIn_eq_ref_or_collision ok auth (congrArg digestWordsOfAddress binding)
        table with rfl | collision
    · obtain ⟨_, _, _, _, envModel, typed⟩ := EvalSound.runCertifiedKernelTrie_full V checked
      have bundle := Soundness.kernelModelBundle_of_envModelT V envModel
      obtain ⟨⟨model⟩, _⟩ := model_and_consistent_of_bundle V bundle
      exact .inr ⟨st, env, seed, run, blobTrieAuthStrict_to_verifyParams inv.blobs, ⟨model⟩, typed,
        openings ok model auth inv origin seed ordinary⟩
    · exact .inl collision
  · exact .inl col

theorem IxVMKernelConclusion.theoremAt {p : ParamsEntry.VerifyParams} {d : DigestWords}
    (h : IxVMKernelConclusion V p d) {claim roles : ByteArray} {ctx : Ix.ClaimContext}
    {target : _root_.Address}
    (digest : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (decode : Ix.Claim.de claim = .ok (.check ctx target none))
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : _root_.Address.blake3Pure roles = ctx.binding)
    (table : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress target)) = false) :
    let params := toPureVerifyParams p
    ClaimBytesCollision params claim ∨
    RoleTableBytesCollision params (digestWordsOfAddress ctx.binding) roles ∨
    ∃ st env,
      SeedStoredInEnv rt params env (digestWordsOfAddress target) ∧
      CheckRun params rt st env ∧
      BlobTrieAuthIn params st.blobs ∧ Nonempty (Model V env) ∧ Model.ThmTyped env ∧
      TheoremOpenings V params rt st env (digestWordsOfAddress target) :=
  h.receipt.theoremAt (V := V) digest decode spec binding table ordinary

/-- For a singleton, use IxCK's canonical decoder directly. The successful
lookup yields the VM parser result, so the caller need not assume that the
VM accepted the supplied bytes or supplied the same type and value slots. -/
theorem CompiledReceipt.canonicalTheorem {p : VerifyParams} {d : DigestWords}
    (h : CompiledReceipt p d) {claim roles raw : ByteArray} {ctx : Ix.ClaimContext}
    {limit nodes : Nat} {decl : Ixon.Constant} {thm : Ixon.Definition}
    (digest : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (decode : Ix.Claim.de claim = .ok (.check ctx (_root_.Address.blake3Pure raw) none))
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : _root_.Address.blake3Pure roles = ctx.binding)
    (table : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (ordinary : reservedBasisNames.contains
      (keyOfAddr rt (digestWordsOfAddress (_root_.Address.blake3Pure raw))) = false)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok decl)
    (info : decl.info = .defn thm) (kind : thm.kind = .thm) :
    let target := digestWordsOfAddress (_root_.Address.blake3Pure raw)
    ClaimBytesCollision p claim ∨
    RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) roles ∨
    ConstBytesCollision p raw ∨
    ∃ st env,
      CheckRun p rt st env ∧
      BlobTrieAuthIn p st.blobs ∧ Model.ThmTyped env ∧
      (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant decl = pc.c) ∧
      TheoremSlots V env (keyOfAddr rt target)
        (theoremRootCtx rt st target (ofIxonConstant decl)) 0 (ofIxonDef thm) := by
  intro target
  rcases h.theoremAt (V := V) digest decode spec binding table ordinary with col | col |
    ⟨st, env, seed, run, blobs, _, typed, single, _⟩
  · exact .inl col
  · exact .inr (.inl col)
  refine .inr (.inr ?_)
  have ok := h.valid
  obtain ⟨actual, pc, mem, hash, parse, _⟩ := seed
  have refHash : blake3PureWords (byteListOfByteArray raw) = target := by
    rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray]
  by_cases same : actual = byteListOfByteArray raw
  · subst actual
    obtain ⟨parsed, exactRead, projection⟩ := parseWConstantWithRefs_refines_deConstantExact parse
    have bounded := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ read).1
    have canonical := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _ bounded).2.2
    cases Except.ok.inj (exactRead.symm.trans canonical)
    have shape : pc.c.info = .defn (ofIxonDef thm) := by
      rw [← projection]; simp only [ofIxonConstant, info, ofIxonConstInfo]
    have k : (ofIxonDef thm).kind = .thm := by simp only [ofIxonDef, kind, ofIxonDefKind]
    rcases single raw pc _ parse shape k rfl with col | slots
    · exact .inl col
    · refine .inr ⟨_, _, run, blobs, typed, ⟨pc, parse, projection⟩, ?_⟩
      rw [projection]; exact slots
  · obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk (ok.2.1 _ mem)
      (byteListOk_ofByteArray raw) same (hash.trans refHash.symm)
    rw [byteArrayOfByteList_ofByteArray] at ne clash
    exact .inl (.inl ⟨_, mem, ne, clash⟩)

theorem IxVMKernelConclusion.canonicalTheorem {p : ParamsEntry.VerifyParams} {d : DigestWords}
    (h : IxVMKernelConclusion V p d) {claim roles raw : ByteArray} {ctx : Ix.ClaimContext}
    {limit nodes : Nat} {decl : Ixon.Constant} {thm : Ixon.Definition}
    (digest : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (decode : Ix.Claim.de claim = .ok (.check ctx (_root_.Address.blake3Pure raw) none))
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : _root_.Address.blake3Pure roles = ctx.binding)
    (table : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (ordinary : reservedBasisNames.contains
      (keyOfAddr rt (digestWordsOfAddress (_root_.Address.blake3Pure raw))) = false)
    (read : Ixon.Canonical.deConstant limit nodes raw = .ok decl)
    (info : decl.info = .defn thm) (kind : thm.kind = .thm) :
    let params := toPureVerifyParams p
    let target := digestWordsOfAddress (_root_.Address.blake3Pure raw)
    ClaimBytesCollision params claim ∨
    RoleTableBytesCollision params (digestWordsOfAddress ctx.binding) roles ∨
    ConstBytesCollision params raw ∨
    ∃ st env,
      CheckRun params rt st env ∧
      BlobTrieAuthIn params st.blobs ∧ Model.ThmTyped env ∧
      (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧ ofIxonConstant decl = pc.c) ∧
      TheoremSlots V env (keyOfAddr rt target)
        (theoremRootCtx rt st target (ofIxonConstant decl)) 0 (ofIxonDef thm) :=
  h.receipt.canonicalTheorem (V := V) digest decode spec binding table ordinary read info kind

end IxCC.AiurBackend.IxVMCertChain

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.theoremAt
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.canonicalTheorem
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.theoremAt
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.canonicalTheorem
  [propext, Classical.choice, Quot.sound]
