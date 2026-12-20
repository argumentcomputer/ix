import IxBackendAgreement
import IxCK.Kernel.Verify.Rules.AnnotOf
import IxBackendBinders.Reading
import IxBackendBinders.SelfKeys
import IxVM_A_Refinement.Endpoint.HostProjection
import IxVM_A_Refinement.Decl.Common

/-! # Agreement for all theorem statements and proofs

The host stores the proof as read. Both VMs store annotations of the
same proof. Each checker stores an annotation of the same statement.
`AnnotOf` permits exactly binder metadata and capture-avoiding let
substitution, retaining projection keys and instantiated levels.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Consistency IxVM.Refinement
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify AxiomsTreeSemantics VerifySemantics
open MutualMemberSemantics IxCC.AiurBackend.IxVMCertChain

namespace Literal

variable {c : Ixon.Constant} {ctx : ConvCtx}

/-- Both images are supplied at one of the owner's reference addresses.
Only a blob loaded by the compiled run can witness this alternative. -/
def Clash (p : VerifyParams) (view : View) (c : Ixon.Constant) (loaded : BlobTrie) : Prop :=
  ∃ a ∈ c.refs, ∃ host bytes,
    view.env.blobs.get? a = some host ∧
    blobTrieLookup loaded (digestWordsOfAddress a) = some bytes ∧
    (digestWordsOfAddress a, bytes) ∈ p.blobs ∧
    _root_.Address.blake3Pure host = a ∧
    _root_.Address.blake3Pure (byteArrayOfByteList bytes) = a ∧
    host ≠ byteArrayOfByteList bytes

theorem align {p : VerifyParams} {view : View} {pc : ParsedWConst} {s : ByteList}
    (ok : PartitionGlue.ParamsByteListOk p) (hashed : SelfHashed view)
    (auth : BlobTrieAuthIn p ctx.blobs) (clear : ¬Clash p view c ctx.blobs)
    (parse : parseWConstantWithRefs s = some pc) (bytes : ByteListOk s)
    (projected : ofIxonConstant c = pc.c)
    (refs : ctx.refsTree = buildIdxDigestTree (ofIxonConstant c).refs) :
    Aligned c ctx (fun x => view.env.blobs.get? x) := by
  intro i a host found held
  have slot : pc.c.refs[i.toNat]? = some (digestWordsOfAddress a) := by
    rw [← projected]
    simp only [ofIxonConstant, List.getElem?_map, Array.getElem?_toList, found, Option.map_some]
  have small := ProjectionIndex.referenceIndex_lt bytes parse slot
  rw [← projected] at slot
  refine ⟨by rw [refs]; exact digest_lookup slot small, ?_⟩
  intro raw lookup
  obtain ⟨member, hash⟩ := auth _ _ lookup
  have native := hashed.2.1 a host held
  have width : a.hash.size = 32 := native ▸ (Blake3.Pure.hash host).property
  have wire := PartitionGlue.addressBlake3_eq_of_blake3PureWords_eq width hash
  have equal : host = byteArrayOfByteList raw := by
    by_contra different
    exact clear ⟨a, Array.mem_of_getElem? found, host, raw, held, lookup, member, native, wire, different⟩
  rw [equal, byteListOfByteArray_ofByteList (ok.2.2.1 _ member)]


end Literal

namespace Binders

variable {W : Type} [SetTheory W] {env : Env .anon} {a owner : _root_.Address}
    {declared body : Ix.Kernel.Expr .anon} {defn : Ixon.Definition}
    {c : Ixon.Constant} {t : RoleTable} {rt : WRoleTable} {ctx : ConvCtx}
    {s : ByteList} {pc : ParsedWConst} {root : LoadedEnv → RootConvCtx} {self : Self}

abbrev Closed (e : Ix.Kernel.Expr .anon) : Prop :=
  e.looseBVarsBounded 0 = true ∧ e.hasFvar = false

/-- The lookup belongs to the actual checker environment. In IxVM-A
the model is over its claimed subenvironment. -/
def Installed (W : Type) [SetTheory W] (env semanticEnv : Env .anon) (k : Key .anon)
    (lps : List LevelParam) (declared : Ix.Kernel.Expr .anon) (proofAt : Ix.Kernel.Expr .anon → Prop) : Prop :=
  Nonempty (Model W semanticEnv) ∧
  ∃ ty proof, env.find? k = some (.thmInfo ⟨k, lps, ty⟩ proof) ∧
    AnnotOf declared ty ∧ proofAt proof ∧
    ∀ (M : Model W semanticEnv) (φ : LevelParam → Nat) (ρ : BVarIdx → W),
      ∃ T, Denotes M.cval semanticEnv φ ρ ty T ∧ SetTheory.Mem (M.cval k φ) T

open private Ix.HostAdmission.prefix_levels from IxVM_A_Refinement.Endpoint.HostProjection

private theorem host {cx : Ctx .anon} {pre : Prelude .anon} {cs ev ds target i}
    (prepared : preludeFor t = .ok pre)
    (reading : TheoremReading W cx pre.state cs env ev ds a target owner c i defn)
    (name : cx.memberKey (.member owner i) = .ok (keyOf t a))
    (typed : (definitionMemberReader cx owner c).read defn.typ = .ok declared)
    (value : (definitionMemberReader cx owner c).read defn.value = .ok body) :
    Closed declared ∧ Closed body ∧
      Installed W env env (keyOf t a) (singletonLps defn.lvls) declared (Eq body) := by
  obtain ⟨_, _, _, st, _, _, _, _, _, _, _, _, _, _, _, rows, key, typ, raw, _, _, _, _,
    cvRun, valRun, annot, _, _, _, _, found, atKey⟩ := reading
  cases Except.ok.inj (key.symm.trans name)
  cases Except.ok.inj (typ.symm.trans typed)
  cases Except.ok.inj (raw.symm.trans value)
  have empty := Ix.HostAdmission.prefix_levels rows (Assembly.preludeFor_projLevels_empty prepared)
  rw [Assembly.projRewrite_eq_none empty] at found valRun
  obtain ⟨_, _, _, _, bounded, noFree, _⟩ := cvRun
  obtain ⟨model, _⟩ := atKey
  exact ⟨⟨bounded, noFree⟩, ⟨valRun.1, valRun.2.1⟩,
    model, _, _, found, annot, rfl, fun M => M.mem _ (List.mem_of_find?_eq_some found)⟩

private theorem compiled {r : RootConvCtx} {offset}
    (slots : TheoremSlots W env (keyOf t a) r offset (ofIxonDef defn))
    (typeScope : Closed declared) (proofScope : Closed body)
    (ty : RootDecodes r.actx.conv c (ofIxonExpr defn.typ) declared)
    (val : RootDecodes r.actx.conv c (ofIxonExpr defn.value) body)
    (table : RootTables r c) (small : (ofIxonConstant c).sharing.length < 4 ^ 16) :
    Installed W env env (keyOf t a) (singletonLps defn.lvls) declared (AnnotOf body) := by
  obtain ⟨_, _, typeAt, proofAt, ⟨model, _⟩, _, _, found, tyAnn, valAnn⟩ := slots
  have typeEq := ty.exact table small typeAt
  have proofEq := val.exact table small proofAt
  simp only [ofIxonDef, PrimEqnsBridge.levelParamsRange_eq] at found
  exact ⟨model, _, _, found,
    tyAnn.annotOf_of_reset typeEq typeScope.1 (fvarsBelow_zero_of_hasFvar_false typeScope.2),
    valAnn.annotOf_of_reset proofEq proofScope.1 (fvarsBelow_zero_of_hasFvar_false proofScope.2),
    fun M => M.mem _ (List.mem_of_find?_eq_some found)⟩

private theorem native {view : View} {callsA callsB binding}
    (typeScope : Closed declared) (proofScope : Closed body)
    (h : Endpoint.TheoremAt view t callsA callsB binding [a] a a
      ⟨keyOf t a, singletonLps defn.lvls, declared⟩ body) :
    ∃ e, Installed W e (claimedEnv e) (keyOf t a) (singletonLps defn.lvls) declared (AnnotOf body) := by
  obtain ⟨_, _, _, _, e, _, _, _, _, stored, proof, _, _, _, _, _, _, _, _, _, _, _, found,
    _, name, levels, ann, proofAnn, models, den⟩ := h
  obtain ⟨n, lps, type⟩ := stored
  change n = keyOf t a at name
  change lps = singletonLps defn.lvls at levels
  change Annotates type declared at ann
  subst n lps
  have ty := Decl.annot_of_annotates ann typeScope.2 typeScope.1 0
  have val := Decl.annot_of_annotates proofAnn proofScope.2 proofScope.1 0
  exact ⟨e, models W, type, proof, found,
    ty.annotOf typeScope.1 (fvarsBelow_zero_of_hasFvar_false typeScope.2),
    val.annotOf proofScope.1 (fvarsBelow_zero_of_hasFvar_false proofScope.2), den W⟩

private theorem tables
    (refs : ctx.refKeysTree = buildRefKeysTree rt (ofIxonConstant c).refs)
    (univs : ctx.univsTree = buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs))
    (parse : parseWConstantWithRefs s = some pc) (bytes : ByteListOk s)
    (projected : ofIxonConstant c = pc.c) (wf : c.wireWF)
    (keys : ∀ x : _root_.Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    Tables t c ctx := by
  constructor
  · intro i dep found
    have slot : pc.c.refs[i]? = some (digestWordsOfAddress dep) := by
      rw [← projected]
      simp only [ofIxonConstant, List.getElem?_map, Array.getElem?_toList, found, Option.map_some]
    have small := ProjectionIndex.referenceIndex_lt bytes parse slot
    rw [← projected] at slot
    rw [refs, AxiomsTreeSemantics.idxKeyLookup_buildRefKeysTree rt slot small]
    exact congrArg some (keys dep (wf.2.2.2.2.1 dep (Array.mem_of_getElem? found)))
  · intro i u found
    rw [univs]
    exact LevelReading.lookup bytes parse projected found

/-- A singleton and a projected block member select their self references
differently. Their reference and universe tables are those of the owner. -/
inductive Opening (E : Ixon.Env) (a : _root_.Address) (c : Ixon.Constant)
    (defn : Ixon.Definition) (t : RoleTable) (rt : WRoleTable) :
    _root_.Address → (LoadedEnv → RootConvCtx) → Self → Prop where
  | singleton (held : recordOf E a = some c) (info : c.info = .defn defn) :
      Opening E a c defn t rt a
        (fun st => theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c))
        (soloSelf t a)
  | member {i : UInt64} {owner : _root_.Address} {ms : Array Ixon.MutConst}
      (projection : recordOf E a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
      (held : recordOf E owner = some c) (info : c.info = .muts ms)
      (slot : ms[i.toNat]? = some (.defn defn)) :
      Opening E a c defn t rt owner
        (fun st => mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
          (ofIxonConstant c) (ms.toList.map ofIxonMutConst)) (blockSelf t owner ms)

private theorem Opening.tables {E : Ixon.Env} (h : Opening E a c defn t rt owner root self)
    (st : LoadedEnv) (width : owner.hash.size = 32)
    (parse : parseWConstantWithRefs s = some pc) (bytes : ByteListOk s)
    (projected : ofIxonConstant c = pc.c)
    (keys : ∀ x : _root_.Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    let conv := (root st).actx.conv
    RootTables (root st) c ∧ conv.blobs = st.blobs ∧
      conv.refsTree = buildIdxDigestTree (ofIxonConstant c).refs ∧
      conv.refKeysTree = buildRefKeysTree rt (ofIxonConstant c).refs ∧
      conv.univsTree = buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs) ∧
      SelfKeysMatch conv self := by
  cases h with
  | singleton =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, SelfKeys.singleton rfl (keys _ width)⟩
  | member _ _ info _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, SelfKeys.member bytes parse projected info width rfl keys⟩

private theorem Opening.read {E : Ixon.Env} (h : Opening E a c defn t rt owner root self)
    (kind : defn.kind = .thm)
    (read : Reads t E a (.thmInfo ⟨keyOf t a, singletonLps defn.lvls, declared⟩ body)) :
    (exprReader t (fun x => E.blobs.get? x) c id self).read defn.typ = .ok declared ∧
      (exprReader t (fun x => E.blobs.get? x) c id self).read defn.value = .ok body := by
  obtain ⟨record, found, source⟩ := read
  cases h with
  | singleton held info =>
    obtain rfl := Option.some.inj (held.symm.trans found)
    rw [info] at source
    obtain ⟨_, _, _, ty, val, shape⟩ := source
    simp only [DefnShape, kind] at shape
    cases shape
    exact ⟨ty, val⟩
  | member proj held info slot =>
    obtain rfl := Option.some.inj (proj.symm.trans found)
    obtain ⟨_, _, _, ⟨atOwner, block, mem, _⟩, _, _, ty, val, shape⟩ := source
    cases Option.some.inj (held.symm.trans atOwner)
    rw [info] at block
    cases block
    cases Option.some.inj (slot.symm.trans mem)
    simp only [DefnShape, kind] at shape
    cases shape
    exact ⟨ty, val⟩

end Binders

open Ix.Kernel.Admission IxVM.Refinement
open IxCC.AiurBackend.IxVMCertChain
open ClaimVerify AxiomsTreeSemantics VerifySemantics MutualMemberSemantics
open Aiur.Generic.SourceSemantics (ObsFn)

variable {W : Type} [SetTheory W] {env : Env .anon}
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {p : IxCCAiur.IxVM.VerifyParams} {a owner : Address}
    {target c : Ixon.Constant} {i : Nat} {d : Ixon.Definition}
    {t : RoleTable} {rt : WRoleTable} {b : Binding} {root : LoadedEnv → RootConvCtx}

/-- Common raw statement and proof for the host and IxVM-A, and
agreement with the actual compiled slots after inlining lets and resetting
binder metadata. A distinct literal blob must occur at a reference of
the very record being compared. -/
def BinderAgreement (W : Type) [SetTheory W] (env : Env .anon)
    (view : View) (ctx : ClaimContext) (b : Binding) (t : RoleTable) (rt : WRoleTable)
    (p : IxCCAiur.IxVM.VerifyParams) (a : Address) (target : Ixon.Constant)
    (raw : ByteArray) (c : Ixon.Constant) (i : Nat) (d : Ixon.Definition)
    (root : LoadedEnv → RootConvCtx) : Prop :=
  let claim := (Claim.check ctx a none).ser
  let bind := (Claim.binding ctx.spec b.address).ser
  let name := keyOf t a
  let lps := singletonLps d.lvls
  ∃ valueB heapB callsB valueA heapA callsA,
    ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure bind))]
      [] valueB heapB callsB ∧
    ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure claim))]
      [] valueA heapA callsA ∧
    (GenuineCollision view (claim :: bind :: committedFootprint) (callsA ++ callsB) ∨
      ClaimBytesCollision p claim ∨ RoleTableBytesCollision p (digestWordsOfAddress ctx.binding) b.bytes ∨
      ConstBytesCollision p (Ixon.serConstant target) ∨ ConstBytesCollision p raw ∨
      ∃ st eC declared body self,
        let cv : Ix.Kernel.ConstantVal .anon := ⟨name, lps, declared⟩
        let conv := (root st).actx.conv
        let mr := exprReader t (fun x => view.env.blobs.get? x) c id self
        CheckRun p rt st eC ∧
        Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv body ∧
        TheoremSlots W eC name (root st) (2 * i) (ofIxonDef d) ∧
        Binders.Tables t c conv ∧ Binders.SelfKeysMatch conv self ∧
        mr.read d.typ = .ok declared ∧ mr.read d.value = .ok body ∧
        Binders.Installed W env env name lps declared (Eq body) ∧
        (∃ eA, Binders.Installed W eA (claimedEnv eA) name lps declared (AnnotOf body)) ∧
        (Literal.Clash p view c st.blobs ∨
          declared.RefsIn (Binders.Dependency t c self) ∧
          body.RefsIn (Binders.Dependency t c self) ∧
          Binders.RootDecodes conv c (ofIxonExpr d.typ) declared ∧
          Binders.RootDecodes conv c (ofIxonExpr d.value) body ∧
          Binders.Installed W eC eC name lps declared (AnnotOf body)))

theorem Agreement.binders {self : Binders.Self}
    (h : Agreement W env pre limits records blobs hint view ctx b t rt p a target owner raw c i d root)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (opening : Binders.Opening view.env a c d t rt owner root self) (kind : d.kind = .thm) :
    BinderAgreement W env view ctx b t rt p a target raw c i d root := by
  obtain ⟨hash, _, _, _, _, declared, body, _, reading, name, typ, value, read,
    vb, hb, cb, va, ha, ca, ob, oa, result⟩ := h
  refine ⟨vb, hb, cb, va, ha, ca, ob, oa, ?_⟩
  rcases result with col | col | col | col | col |
    ⟨st, eC, kept, run, auth, valid, hashed, prepared, _, _, _, _, keys, ⟨pc, parse, projected⟩, slots, _⟩
  · exact .inl col
  · exact .inr (.inl col)
  · exact .inr (.inr (.inl col))
  · exact .inr (.inr (.inr (.inl col)))
  · exact .inr (.inr (.inr (.inr (.inl col))))
  have checked := ((admitBinding_ok_iff ..).mp admitted).wellFormed
  have wf := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).2.1
  obtain ⟨tyRead, proofRead⟩ := opening.read kind read
  have bytes := byteListOk_ofByteArray raw
  have width : owner.hash.size = 32 := hash ▸ (Blake3.Pure.hash raw).property
  obtain ⟨rootTable, blobs, digests, refs, levels, selfKeys⟩ :=
    opening.tables st width parse bytes projected keys
  have table := Binders.tables refs levels parse bytes projected wf keys
  obtain ⟨typeScope, proofScope, host⟩ := Binders.host prepared reading name typ value
  have native := Binders.native (W := W) typeScope proofScope kept
  refine .inr (.inr (.inr (.inr (.inr ⟨st, eC, declared, body, self, run, kept, slots, table,
    selfKeys, tyRead, proofRead, host, native, ?_⟩))))
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  have literals := Literal.align valid hashed (blobs.symm ▸ auth) (blobs.symm ▸ clash)
    parse bytes projected digests
  have small : (ofIxonConstant c).sharing.length < 4 ^ 16 := by
    rw [projected]
    exact Sharing.count bytes parse
  obtain ⟨typeDeps, ty⟩ := Binders.readRoot checked tyRead table selfKeys literals levels parse bytes projected
  obtain ⟨proofDeps, val⟩ := Binders.readRoot checked proofRead table selfKeys literals levels parse bytes projected
  exact .inr ⟨typeDeps, proofDeps, ty, val,
    Binders.compiled slots typeScope proofScope ty val rootTable small⟩

theorem Agreement.singleton_binders
    (h : Agreement W env pre limits records blobs hint view ctx b t rt p a c a raw c 0 d
      (fun st => theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c)))
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .defn d) (kind : d.kind = .thm) (held : recordOf view.env a = some c) :
    BinderAgreement W env view ctx b t rt p a c raw c 0 d
      (fun st => theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c)) :=
  h.binders admitted decode (.singleton held info) kind

theorem Agreement.member_binders {j : UInt64} {ms : Array Ixon.MutConst}
    (h : Agreement W env pre limits records blobs hint view ctx b t rt p a
      ⟨.dPrj ⟨j, owner⟩, #[], #[], #[], #[]⟩ owner raw c j.toNat d
      (fun st => mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
        (ofIxonConstant c) (ms.toList.map ofIxonMutConst)))
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .muts ms) (slot : ms[j.toNat]? = some (.defn d)) (kind : d.kind = .thm)
    (projection : recordOf view.env a = some ⟨.dPrj ⟨j, owner⟩, #[], #[], #[], #[]⟩)
    (held : recordOf view.env owner = some c) :
    BinderAgreement W env view ctx b t rt p a
      ⟨.dPrj ⟨j, owner⟩, #[], #[], #[], #[]⟩ raw c j.toNat d
      (fun st => mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
        (ofIxonConstant c) (ms.toList.map ofIxonMutConst)) :=
  h.binders admitted decode (.member projection held info slot) kind

#guard_kernel_axioms Agreement.binders [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Agreement.singleton_binders [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Agreement.member_binders [propext, Classical.choice, Quot.sound]

end Ix.Cert.BackendAgreement
