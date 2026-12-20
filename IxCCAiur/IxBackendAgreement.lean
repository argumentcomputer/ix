import IxCCAiur.Compression.Refine.EndToEnd.CompiledConsumer
import IxVM_A_Refinement.Endpoint.HostMemberAgreement
import IxCCAiur.IxVM.CanonicalMember
import IxVM_A_Refinement.Endpoint.ApplicationReading
import IxCCAiur.IxVM.ApplicationReading
import IxCCAiur.IxVM.LevelReading
import IxVM_A_Refinement.Endpoint.HostAgreement
import IxCK.Kernel.Admission.TheoremConsumer
import IxVM_A_Refinement.Endpoint.TheoremConsumer
import IxCCAiur.IxVM.TheoremConsumer
import IxCCAiur.IxVM.RoleAgreement
import IxCCAiur.IxVM.ProjectionIndex

/-! # The same theorem address across the three checkers

The comparison lives downstream of the independent verifier libraries.
It compares checkers on a common claim, leaving each checker's acceptance
proof independent of the other two implementations.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement

open Ix.Kernel Ix.Kernel.Admission Ix.Kernel.Reader
open IxVM.Consistency IxVM.Refinement
open IxCC.AiurBackend.IxVMCertChain
open IxCCAiur.IxVM Wire IxonWire ClaimVerify WireLift AxiomsTreeSemantics VerifySemantics MutualMemberSemantics

variable {W : Type} [SetTheory W] {c : Ixon.Constant} {d : Ixon.Definition}
  {t : RoleTable} {rt : WRoleTable} {b : Binding} {a : Address}
  {stmt proof : Ix.Kernel.Expr .anon} {env : Env .anon}

/-- The exact statement at a theorem key. Proof representations may differ. -/
def Stores (env : Env .anon) (name : Key .anon) (params : List LevelParam) (ty : Ix.Kernel.Expr .anon) : Prop :=
  ∃ value, env.find? name = some (.thmInfo ⟨name, params, ty⟩ value)

/-- Universe and reference indices are bounded by the wire parser. The
two table lookups are compared at each reference, including roles. -/
private theorem transfer {s : ByteList} {pc : ParsedWConst}
    {ctx : ConvCtx} {e : Ixon.Expr}
    (refs : ctx.refKeysTree = buildRefKeysTree rt (ofIxonConstant c).refs)
    (univs : ctx.univsTree = buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs))
    (parse : parseWConstantWithRefs s = some pc) (bytes : ByteListOk s)
    (projected : ofIxonConstant c = pc.c) (wf : c.wireWF)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (h : IxVM.Refinement.ApplicationReading.Reads t c e stmt) :
    IxCCAiur.IxVM.ApplicationReading.Reads ctx (ofIxonExpr e) stmt := by
  induction h with
  | @ref idx us dep ls found levels =>
    have slot : pc.c.refs[idx.toNat]? = some (digestWordsOfAddress dep) := by
      rw [← projected]
      simp only [ofIxonConstant, List.getElem?_map, Array.getElem?_toList, found, Option.map_some]
    have small := ProjectionIndex.referenceIndex_lt bytes parse slot
    rw [← projected] at slot
    rw [ofIxonExpr]
    refine .ref ?_ (by rw [univs]; exact LevelReading.resolve bytes parse projected levels)
    rw [refs, idxKeyLookup_buildRefKeysTree rt slot small]
    exact congrArg some (keys dep (wf.2.2.2.2.1 dep (Array.mem_of_getElem? found)))
  | sort lvl =>
    rw [ofIxonExpr]
    exact .sort (by rw [univs]; exact LevelReading.lookup bytes parse projected lvl)
  | app _ _ f a =>
    rw [ofIxonExpr]
    exact .app f a

private theorem compiled_statement {ctx : RootConvCtx} {offset : Nat}
    (slots : TheoremSlots W env (keyOf t a) ctx offset (ofIxonDef d))
    (shape : IxVM.Refinement.ApplicationReading.Reads t c d.typ stmt)
    (reading : IxCCAiur.IxVM.ApplicationReading.Reads ctx.actx.conv (ofIxonExpr d.typ) stmt) :
    Stores env (keyOf t a) (singletonLps d.lvls) stmt := by
  obtain ⟨_, _, ok, _, _, _, _, found, annot, _⟩ := slots
  cases reading.exact ok
  cases shape.annot annot
  simp only [ofIxonDef, PrimEqnsBridge.levelParamsRange_eq] at found
  exact ⟨_, found⟩

private theorem host_statement {cx : Ctx .anon} {start cs ev ds} {owner target i}
    (reading : TheoremReading W cx start cs env ev ds a target owner c i d)
    (name : cx.memberKey (.member owner i) = .ok (keyOf t a))
    (shape : IxVM.Refinement.ApplicationReading.Reads t c d.typ stmt)
    (typed : (definitionMemberReader cx owner c).read d.typ = .ok stmt) :
    Stores env (keyOf t a) (singletonLps d.lvls) stmt := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, key, typ, _, _, _, _, _, _, _, _, _, _, _, _, _, atKey⟩ :=
    reading
  cases Except.ok.inj (key.symm.trans name)
  cases Except.ok.inj (typ.symm.trans typed)
  obtain ⟨_, _, _, _, found, ann, _⟩ := atKey
  cases shape.annot ann
  exact ⟨_, found⟩

private theorem native_statement {view : View} {callsA callsB binding}
    (shape : IxVM.Refinement.ApplicationReading.Reads t c d.typ stmt)
    (h : Endpoint.TheoremAt view t callsA callsB binding [a] a a
      ⟨keyOf t a, singletonLps d.lvls, stmt⟩ proof) :
    ∃ e, Stores e (keyOf t a) (singletonLps d.lvls) stmt ∧
      ∀ (U : Type) [SetTheory U], Nonempty (Model U (claimedEnv e)) := by
  obtain ⟨_, _, _, _, e, _, _, _, _, stored, body, _, _, _, _, _, _, _, _, _, _, _, found,
    _, name, levels, ann, _, models, _⟩ := h
  obtain ⟨n, lps, type⟩ := stored
  change n = keyOf t a at name
  change lps = singletonLps d.lvls at levels
  change Annotates type stmt at ann
  subst n lps
  cases shape.annotates ann
  exact ⟨e, ⟨body, found⟩, models⟩

/-- Syntactic membership alone suffices. The accepted calls supply the
reference and universe lookups and preserve the full application tree. -/
def SameStatement (W : Type) [SetTheory W] (t : RoleTable) (a : Address)
    (c : Ixon.Constant) (d : Ixon.Definition) (declared : Ix.Kernel.Expr .anon)
    (host compiled : Env .anon) : Prop :=
  IxVM.Refinement.ApplicationReading.Shape d.typ →
    IxVM.Refinement.ApplicationReading.Reads t c d.typ declared ∧
    Stores host (keyOf t a) (singletonLps d.lvls) declared ∧
    Stores compiled (keyOf t a) (singletonLps d.lvls) declared ∧
    ∃ native, Stores native (keyOf t a) (singletonLps d.lvls) declared ∧
      Nonempty (Model W (claimedEnv native))

private theorem sameStatement {cx : Ctx .anon} {start cs ev ds owner target i}
    {view : View} {callsA callsB binding} {r : RootConvCtx} {offset : Nat}
    {s : ByteList} {pc : ParsedWConst} {eC : Env .anon}
    (reading : TheoremReading W cx start cs env ev ds a target owner c i d)
    (name : cx.memberKey (.member owner i) = .ok (keyOf t a))
    (typ : (definitionMemberReader cx owner c).read d.typ = .ok stmt)
    (kept : Endpoint.TheoremAt view t callsA callsB binding [a] a a
      ⟨keyOf t a, singletonLps d.lvls, stmt⟩ proof)
    (slots : TheoremSlots W eC (keyOf t a) r offset (ofIxonDef d))
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (parse : parseWConstantWithRefs s = some pc) (bytes : ByteListOk s)
    (projected : ofIxonConstant c = pc.c) (wf : c.wireWF)
    (refs : r.actx.conv.refKeysTree = buildRefKeysTree rt (ofIxonConstant c).refs)
    (univs : r.actx.conv.univsTree = buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs))
    (read : IxVM.Refinement.ApplicationReading.Shape d.typ →
      IxVM.Refinement.ApplicationReading.Reads t c d.typ stmt) :
    SameStatement W t a c d stmt env eC := by
  intro syntaxTree
  have shape := read syntaxTree
  have converted := transfer refs univs parse bytes projected wf keys shape
  obtain ⟨eA, atA, modelA⟩ := native_statement shape kept
  exact ⟨shape, host_statement reading name shape typ, compiled_statement slots shape converted,
    eA, atA, modelA W⟩

open Aiur.Generic.SourceSemantics (ObsFn)

/-- The host result and both VM conclusions use the same input declaration.
A mutual projection commits to an owner and position. For a singleton,
the owner is the target and its statement starts at slot zero. -/
def Agreement (W : Type) [SetTheory W] (env : Env .anon)
    (pre : Prelude .anon) (limits : Limits) (records : Records)
    (blobs : Ix.Kernel.Ingress.Blobs) (hint : ConstRef Address → Option ReducibilityHint)
    (view : View) (ctx : ClaimContext) (b : Binding) (t : RoleTable) (rt : WRoleTable)
    (p : IxCCAiur.IxVM.VerifyParams) (a : Address) (target : Ixon.Constant)
    (owner : Address) (raw : ByteArray) (c : Ixon.Constant) (i : Nat) (d : Ixon.Definition)
    (root : LoadedEnv → RootConvCtx) : Prop :=
    let claim := (Claim.check ctx a none).ser
    let bind := (Claim.binding ctx.spec b.address).ser
    let params := p
    let name := keyOf t a
    let lps := singletonLps d.lvls
    Address.blake3Pure raw = owner ∧ Address.blake3Pure (Ixon.serConstant target) = a ∧
    ∃ cs ev ds declared body,
      let cx := streamContext Address.admissionHash t pre cs blobs hint
      let mr := definitionMemberReader cx owner c
      let cv : Ix.Kernel.ConstantVal .anon := ⟨name, lps, declared⟩
      decodeRecords limits records = .ok cs ∧
      TheoremReading W cx pre.state cs env ev ds a target owner c i d ∧
      cx.memberKey (.member owner i) = .ok name ∧
      mr.read d.typ = .ok declared ∧ mr.read d.value = .ok body ∧
      Reads t view.env a (.thmInfo cv body) ∧
      ∃ valueB heapB callsB valueA heapA callsA,
        ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure bind))]
          [] valueB heapB callsB ∧
        ObsFn IxVM_A.source.world verifyClaim [digestValue (packDigest (Address.blake3Pure claim))]
          [] valueA heapA callsA ∧
        (GenuineCollision view (claim :: bind :: committedFootprint) (callsA ++ callsB) ∨
          ClaimBytesCollision params claim ∨
          RoleTableBytesCollision params (digestWordsOfAddress ctx.binding) b.bytes ∨
          ConstBytesCollision params (Ixon.serConstant target) ∨ ConstBytesCollision params raw ∨
          ∃ st eC,
            Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv body ∧
            CheckRun params rt st eC ∧ BlobTrieAuthIn params st.blobs ∧
            PartitionGlue.ParamsByteListOk params ∧ SelfHashed view ∧ preludeFor t = .ok pre ∧
            IxVM.Refinement.Hashed callsB b.bytes ∧
            view.env.roleBinding = some ⟨b.address, b.bytes⟩ ∧
            Model.ThmTyped eC ∧ Nonempty (Model W eC) ∧
            (∀ x : Address, x.hash.size = 32 → keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) ∧
            (∃ pc, parseWConstantWithRefs (byteListOfByteArray raw) = some pc ∧
              ofIxonConstant c = pc.c) ∧
            TheoremSlots W eC name (root st) (2 * i) (ofIxonDef d) ∧
            SameStatement W t a c d declared env eC)

/-- One serialized Check, one binding and one canonical theorem record.
For statements built from references, sorts and applications, all three
lookups have exactly the same key, level parameters and type. The proof
keeps the two observations, the actual trie run and each collision case.
The two successful decodings of the same role bytes determine the keys. -/
private theorem check_singleton_receipt (W : Type) [SetTheory W]
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {p : IxCCAiur.IxVM.VerifyParams}
    (host : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (member : (a, raw) ∈ records)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .defn d) (kind : d.kind = .thm)
    (blobsInView : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (held : recordOf view.env a = some c)
    (hashed : SelfHashed view) (trees : view.trees = [])
    (tableInView : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (table : parseWRoleTableExact (byteListOfByteArray b.bytes) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress a)) = false)
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : ctx.binding = b.address)
    (wf : (Claim.check ctx a none).WF) (scope : InScopeTyping (.check ctx a none))
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : CompiledReceipt p
      (digestWordsOfAddress (Address.blake3Pure (Claim.check ctx a none).ser))) :
    Agreement W env pre limits records blobs hint view ctx b t rt p a c a raw c 0 d
      (fun st => theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c)) := by
  let claim := (Claim.check ctx a none).ser
  have opening : OpensRecord records limits a c := ⟨raw, member, decode⟩
  obtain ⟨cs, ev, ds, declared, body, decoded, reading, name, typ, value, reads⟩ :=
    Endpoint.uniform_singleton_reads W (V := view) host admitted prepared opening info kind held blobsInView
  have good := (admitBinding_ok_iff ..).mp admitted
  have hash : Address.blake3Pure raw = a := by
    have auth := (checkUniformWith_theoremAt W host (.single opening info kind)).1
    exact (auth.1 _ member).symm
  have ser := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).2.2
  refine ⟨hash, by rw [ser, hash], cs, ev, ds, declared, body, decoded, reading, name, typ, value, reads, ?_⟩
  have covered : SeedConstant view.env a a := .inl ⟨rfl, by
    intro other ms h
    cases Option.some.inj (held.symm.trans h)
    rw [info]; exact nofun⟩
  obtain ⟨vb, hb, cb, ob, va, ha, ca, oa, result⟩ := Endpoint.displayedConsumer_theorem
    native wf scope (ctx := ctx) rfl binding hashed tableInView admitted
    (seeds := [a]) ⟨trees, rfl⟩ List.mem_cons_self covered reads
  refine ⟨vb, hb, cb, va, ha, ca, ob, oa, ?_⟩
  rcases result with col | ⟨hashedTable, _, kept⟩
  · exact .inl col
  right
  have hsize : a.hash.size = 32 := hash ▸ (Blake3.Pure.hash raw).property
  have notPin := ordinary
  have decodeClaim : Claim.de claim = .ok (.check ctx (Address.blake3Pure raw) none) := by
    rw [hash]; exact Claim.de_ser _ wf
  have bindingHash : Address.blake3Pure b.bytes = ctx.binding :=
    good.authentic.trans binding.symm
  rw [← hash] at notPin
  rcases compiled.canonicalTheorem (V := W) (claim := claim) rfl decodeClaim spec bindingHash
      table notPin decode info kind with col | col | col | ⟨st, eC, run, authBlobs, typed, ⟨pc, parse, projected⟩, slots⟩
  · exact .inl col
  · exact .inr (.inl col)
  · exact .inr (.inr (.inr (.inl col)))
  · obtain ⟨_, _, _, _, valid⟩ := run.1
    have canonical := (RoleTable.ofBytes_eq_some_iff b.bytes t).mpr good.canonical
    have keys := fun (x : Address) (hx : x.hash.size = 32) =>
      RoleAgreement.keyEq_of_bytes table canonical valid hx
    have key := keys a hsize
    obtain ⟨_, _, _, _, ⟨model, _⟩, _⟩ := id slots
    rw [hash, key] at slots
    refine .inr (.inr (.inr (.inr ⟨st, eC, kept, run, authBlobs,
      compiled.valid, hashed, prepared, hashedTable, tableInView, typed, model, keys,
      ⟨pc, parse, projected⟩, slots, ?_⟩)))
    have wfC := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).2.1
    exact sameStatement reading name typ kept slots keys parse (byteListOk_ofByteArray raw)
      projected wfC rfl rfl (fun shape => shape.statement good.wellFormed held info kind reads)

/-- The common reading of a theorem inside a mutual definition block.
Sibling projections supply the keys for references within the block.
Their physical positions do not depend on the host's installation order. -/
private theorem check_member_receipt (W : Type) [SetTheory W]
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {p : IxCCAiur.IxVM.VerifyParams}
    (host : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    {owner : Address} {ms : Array Ixon.MutConst} {i : UInt64}
    (projection : OpensRecord records limits a ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (member : (owner, raw) ∈ records)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm)
    (siblings : ∀ j, j < ms.size → j ≠ i.toNat →
      OpensRecord records limits (IxVM.Refinement.Core.dprjAddr owner j)
        ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
    (blobsInView : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (heldProjection : recordOf view.env a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (heldBlock : recordOf view.env owner = some c)
    (hashed : SelfHashed view) (trees : view.trees = [])
    (tableInView : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (table : parseWRoleTableExact (byteListOfByteArray b.bytes) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress a)) = false)
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : ctx.binding = b.address)
    (wf : (Claim.check ctx a none).WF) (scope : InScopeTyping (.check ctx a none))
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : CompiledReceipt p
      (digestWordsOfAddress (Address.blake3Pure (Claim.check ctx a none).ser))) :
    Agreement W env pre limits records blobs hint view ctx b t rt p a
      ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩ owner raw c i.toNat d
      (fun st => mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
        (ofIxonConstant c) (ms.toList.map ofIxonMutConst)) := by
  let claim := (Claim.check ctx a none).ser
  have block : OpensRecord records limits owner c := ⟨raw, member, decode⟩
  obtain ⟨cs, ev, ds, declared, body, decoded, reading, name, typ, value, expr, _, reads⟩ :=
    Endpoint.uniform_member_reads W (V := view) host admitted prepared projection block info slot kind
      siblings heldProjection heldBlock blobsInView
  have good := (admitBinding_ok_iff ..).mp admitted
  obtain ⟨auth, subject, _⟩ :=
    checkUniformWith_theoremAt W host (.projected projection rfl block info slot kind)
  have hash : Address.blake3Pure raw = owner := (auth.1 _ member).symm
  rw [Address.admissionHash_eq] at subject
  refine ⟨hash, subject.symm, cs, ev, ds, declared, body, decoded, reading, name, typ, value, reads, ?_⟩
  have covered : SeedConstant view.env a a := .inl ⟨rfl, by
    intro other ms h
    cases Option.some.inj (heldProjection.symm.trans h)
    exact nofun⟩
  obtain ⟨vb, hb, cb, ob, va, ha, ca, oa, result⟩ := Endpoint.displayedConsumer_theorem
    native wf scope (ctx := ctx) rfl binding hashed tableInView admitted
    (seeds := [a]) ⟨trees, rfl⟩ List.mem_cons_self covered reads
  refine ⟨vb, hb, cb, va, ha, ca, ob, oa, ?_⟩
  rcases result with col | ⟨hashedTable, _, kept⟩
  · exact .inl col
  right
  have hsize : a.hash.size = 32 := by rw [subject]; exact (Blake3.Pure.hash _).property
  have bindingHash : Address.blake3Pure b.bytes = ctx.binding :=
    good.authentic.trans binding.symm
  have project : Address.blake3Pure (Ixon.serConstant
      ⟨.dPrj ⟨i, Address.blake3Pure raw⟩, #[], #[], #[], #[]⟩) = a := by
    rw [hash]; exact subject.symm
  have result := compiled.canonicalMemberTheorem (V := W) (claim := claim) rfl (Claim.de_ser _ wf)
    spec bindingHash table ordinary project decode info slot kind
  dsimp only at result
  rw [hash] at result
  rcases result with col | col | col | col |
      ⟨st, eC, run, authBlobs, typed, ⟨pc, parse, projected⟩, slots⟩
  · exact .inl col
  · exact .inr (.inl col)
  · exact .inr (.inr (.inl col))
  · exact .inr (.inr (.inr (.inl col)))
  · obtain ⟨_, _, _, _, valid⟩ := run.1
    have canonical := (RoleTable.ofBytes_eq_some_iff b.bytes t).mpr good.canonical
    have keys := fun (x : Address) (hx : x.hash.size = 32) =>
      RoleAgreement.keyEq_of_bytes table canonical valid hx
    have key := keys a hsize
    obtain ⟨_, _, _, _, ⟨model, _⟩, _⟩ := id slots
    rw [key] at slots
    refine .inr (.inr (.inr (.inr ⟨st, eC, kept, run, authBlobs,
      compiled.valid, hashed, prepared, hashedTable, tableInView, typed, model, keys,
      ⟨pc, parse, projected⟩, slots, ?_⟩)))
    have wfC := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decode).2.1
    exact sameStatement reading name typ kept slots keys parse (byteListOk_ofByteArray raw)
      projected wfC rfl rfl (fun shape => shape.read good.wellFormed expr)

universe u

/-- The execution-level conclusion supplies all required bounds on the actual input. -/
theorem check_singleton (W : Type) [SetTheory W]
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams}
    (host : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (member : (a, raw) ∈ records)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .defn d) (kind : d.kind = .thm)
    (blobsInView : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (held : recordOf view.env a = some c)
    (hashed : SelfHashed view) (trees : view.trees = [])
    (tableInView : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (table : parseWRoleTableExact (byteListOfByteArray b.bytes) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress a)) = false)
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : ctx.binding = b.address)
    (wf : (Claim.check ctx a none).WF) (scope : InScopeTyping (.check ctx a none))
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : IxVMKernelConclusion W p
      (digestWordsOfAddress (Address.blake3Pure (Claim.check ctx a none).ser))) :
    Agreement W env pre limits records blobs hint view ctx b t rt (toPureVerifyParams p) a c a raw c 0 d
      (fun st => theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c)) :=
  check_singleton_receipt W host admitted prepared member decode info kind blobsInView held
    hashed trees tableInView table ordinary spec binding wf scope native compiled.receipt

/-- The proof-level leaf conclusion determines the verifier input. The
caller supplies the public statement and no private execution witness. -/
theorem check_singleton_of_leaf (W : Type) [SetTheory W]
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {hΩ : VSet.OmegaUniverses.{u}}
    (host : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (member : (a, raw) ∈ records)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .defn d) (kind : d.kind = .thm)
    (blobsInView : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (held : recordOf view.env a = some c)
    (hashed : SelfHashed view) (trees : view.trees = [])
    (tableInView : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (table : parseWRoleTableExact (byteListOfByteArray b.bytes) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress a)) = false)
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : ctx.binding = b.address)
    (wf : (Claim.check ctx a none).WF) (scope : InScopeTyping (.check ctx a none))
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullLeafConclusion hΩ
      (packDigest (Address.blake3Pure (Claim.check ctx a none).ser))) :
    ∃ p, Agreement W env pre limits records blobs hint view ctx b t rt p a c a raw c 0 d
      (fun st => theoremRootCtx rt st (digestWordsOfAddress a) (ofIxonConstant c)) := by
  obtain ⟨p, hp⟩ := fullClaimReceipt (claim := (Claim.check ctx a none).ser) compiled
  exact ⟨p, check_singleton_receipt W host admitted prepared member decode info kind blobsInView held
    hashed trees tableInView table ordinary spec binding wf scope native hp⟩

/-- The execution-level conclusion supplies all required bounds on the actual input. -/
theorem check_member (W : Type) [SetTheory W]
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams}
    (host : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    {owner : Address} {ms : Array Ixon.MutConst} {i : UInt64}
    (projection : OpensRecord records limits a ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (member : (owner, raw) ∈ records)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm)
    (siblings : ∀ j, j < ms.size → j ≠ i.toNat →
      OpensRecord records limits (IxVM.Refinement.Core.dprjAddr owner j)
        ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
    (blobsInView : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (heldProjection : recordOf view.env a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (heldBlock : recordOf view.env owner = some c)
    (hashed : SelfHashed view) (trees : view.trees = [])
    (tableInView : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (table : parseWRoleTableExact (byteListOfByteArray b.bytes) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress a)) = false)
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : ctx.binding = b.address)
    (wf : (Claim.check ctx a none).WF) (scope : InScopeTyping (.check ctx a none))
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : IxVMKernelConclusion W p
      (digestWordsOfAddress (Address.blake3Pure (Claim.check ctx a none).ser))) :
    Agreement W env pre limits records blobs hint view ctx b t rt (toPureVerifyParams p) a
      ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩ owner raw c i.toNat d
      (fun st => mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
        (ofIxonConstant c) (ms.toList.map ofIxonMutConst)) :=
  check_member_receipt W host admitted prepared projection member decode info slot kind siblings blobsInView heldProjection heldBlock
    hashed trees tableInView table ordinary spec binding wf scope native compiled.receipt

/-- The proof-level leaf conclusion determines the verifier input. The
caller supplies the public statement and no private execution witness. -/
theorem check_member_of_leaf (W : Type) [SetTheory W]
    {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {view : View} {raw : ByteArray} {ctx : ClaimContext}
    {hΩ : VSet.OmegaUniverses.{u}}
    (host : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    {owner : Address} {ms : Array Ixon.MutConst} {i : UInt64}
    (projection : OpensRecord records limits a ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (member : (owner, raw) ∈ records)
    (decode : Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes raw = .ok c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .thm)
    (siblings : ∀ j, j < ms.size → j ≠ i.toNat →
      OpensRecord records limits (IxVM.Refinement.Core.dprjAddr owner j)
        ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
    (blobsInView : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (heldProjection : recordOf view.env a = some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (heldBlock : recordOf view.env owner = some c)
    (hashed : SelfHashed view) (trees : view.trees = [])
    (tableInView : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (table : parseWRoleTableExact (byteListOfByteArray b.bytes) = some rt)
    (ordinary : reservedBasisNames.contains (keyOfAddr rt (digestWordsOfAddress a)) = false)
    (spec : ctx.spec = addressOfDigestWords specDigestWords)
    (binding : ctx.binding = b.address)
    (wf : (Claim.check ctx a none).WF) (scope : InScopeTyping (.check ctx a none))
    (native : IxVMBridge.DisplayedConsumer ctx.spec b.address (.check ctx a none))
    (compiled : Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullLeafConclusion hΩ
      (packDigest (Address.blake3Pure (Claim.check ctx a none).ser))) :
    ∃ p, Agreement W env pre limits records blobs hint view ctx b t rt p a
      ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩ owner raw c i.toNat d
      (fun st => mutsDefnRootCtx rt st.blobs (digestWordsOfAddress owner)
        (ofIxonConstant c) (ms.toList.map ofIxonMutConst)) := by
  obtain ⟨p, hp⟩ := fullClaimReceipt (claim := (Claim.check ctx a none).ser) compiled
  exact ⟨p, check_member_receipt W host admitted prepared projection member decode info slot kind siblings blobsInView heldProjection heldBlock
    hashed trees tableInView table ordinary spec binding wf scope native hp⟩

end Ix.Cert.BackendAgreement

#guard_kernel_axioms Ix.Cert.BackendAgreement.check_singleton [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cert.BackendAgreement.check_member [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cert.BackendAgreement.check_singleton_of_leaf [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.Cert.BackendAgreement.check_member_of_leaf [propext, Classical.choice, Quot.sound]
