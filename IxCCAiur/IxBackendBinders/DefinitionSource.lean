import IxVM_A_Refinement.Endpoint.HostMemberAgreement
import IxVM_A_Refinement.Endpoint.HostProjection
import IxVM_A_Refinement.Endpoint.TheoremConsumer
import IxVM_A_Refinement.Assembly.TypingModel

/-! # Host definition readings and native dependency provenance

Only definitions in the logical stream are compared. Reducibility hints
can differ between the readers and are kept separate from the body.
-/

set_option autoImplicit false

namespace Ix.Cert.BackendAgreement.DefinitionSource

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Refinement IxVM.Consistency
open private IxVM.Refinement.Endpoint.blockShape from IxVM_A_Refinement.Endpoint.HostMemberAgreement
open private IxVM.Refinement.Endpoint.input_wire IxVM.Refinement.Endpoint.uniform_store_exact from IxVM_A_Refinement.Endpoint.HostAgreement
open private Ix.Kernel.Admission.readAt from IxCK.Kernel.Admission.TheoremConsumer
open private Ix.HostAdmission.prefix_levels from IxVM_A_Refinement.Endpoint.HostProjection

variable {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {env : Env .anon} {t : RoleTable} {a : Address} {c : Ixon.Constant}
    {d : Ixon.Definition} {view : View} {b : Binding}

def Stored (env : Env .anon) (k : Key .anon) (lps : List LevelParam)
    (rawType rawValue : Ix.Kernel.Expr .anon) : Prop :=
  ∃ ty value hint, env.find? k = some (.defnInfo ⟨k, lps, ty⟩ value hint) ∧
    AnnotOf rawType ty ∧ AnnotOf rawValue value

def Input (view : View) (t : RoleTable) (a : Address) (c : Ixon.Constant) (d : Ixon.Definition)
    (self : Nat → Option (ReadM (CName .anon))) (rawType rawValue : Ix.Kernel.Expr .anon) : Prop :=
  let mr := exprReader t (fun x => view.env.blobs.get? x) c id self
  mr.read d.typ = .ok rawType ∧ mr.read d.value = .ok rawValue ∧
  rawType.looseBVarsBounded 0 = true ∧ rawType.hasFvar = false ∧
  rawValue.looseBVarsBounded 0 = true ∧ rawValue.hasFvar = false ∧
  ∃ h, Reads t view.env a (.defnInfo ⟨keyOf t a, singletonLps d.lvls, rawType⟩ rawValue h)

/-- Opaques install only the header. A compiler-trust opaque installs nothing. -/
def HeaderKind (kind : Ix.DefKind) (ci : Ix.Kernel.ConstantInfo .anon) : Prop :=
  match kind, ci with
  | .thm, .thmInfo .. | .opaq, .axiomInfo .. => True
  | _, _ => False

def StoredHeader (kind : Ix.DefKind) (env : Env .anon) (k : Key .anon)
    (lps : List LevelParam) (rawType : Ix.Kernel.Expr .anon) : Prop :=
  ∃ ci, env.find? k = some ci ∧ HeaderKind kind ci ∧
    ci.toConstantVal.levelParams = lps ∧ AnnotOf rawType ci.toConstantVal.type

def HeaderInput (view : View) (t : RoleTable) (a : Address) (c : Ixon.Constant)
    (d : Ixon.Definition) (self : Nat → Option (ReadM (CName .anon))) (ty : Ix.Kernel.Expr .anon) : Prop :=
  (exprReader t (fun x => view.env.blobs.get? x) c id self).read d.typ = .ok ty ∧
  ty.looseBVarsBounded 0 = true ∧ ty.hasFvar = false ∧
  ∃ ci, Reads t view.env a ci ∧ ci.toConstantVal = ⟨keyOf t a, singletonLps d.lvls, ty⟩

def ValueReading (view : View) (t : RoleTable) (a : Address) (c : Ixon.Constant)
    (d : Ixon.Definition) (self : Nat → Option (ReadM (CName .anon))) (env : Env .anon) : Prop :=
  reservedBasisNames.contains (keyOf t a) = false ∧
  if d.kind = .defn then
    ∃ ty val, Input view t a c d self ty val ∧ Stored env (keyOf t a) (singletonLps d.lvls) ty val
  else
    ∃ ty, HeaderInput view t a c d self ty ∧ StoredHeader d.kind env (keyOf t a) (singletonLps d.lvls) ty

private theorem valueReading_of_install {W : Type} [SetTheory W]
    {m : Cached.StrongModel W env} {before after F decl}
    {self : Nat → Option (ReadM (CName .anon))} {rawType rawValue : Ix.Kernel.Expr .anon}
    (allow : d.kind = .opaq → (keyOf t a).isCompilerTrustOpaque = false)
    (installed : Cached.ValueInstalled m before after F
      ⟨keyOf t a, singletonLps d.lvls, rawType⟩ rawValue none d.kind decl)
    (ty : (exprReader t (fun x => view.env.blobs.get? x) c id self).read d.typ = .ok rawType)
    (val : (exprReader t (fun x => view.env.blobs.get? x) c id self).read d.value = .ok rawValue)
    (reads : ∀ ci, DefnShape d.kind ⟨keyOf t a, singletonLps d.lvls, rawType⟩ rawValue ci →
      Reads t view.env a ci) : ValueReading view t a c d self env := by
  rcases installed with ⟨isOpaque, trust, _⟩ | ⟨_, _, cv, value, hty, hval, _, _, result⟩
  · exact (Bool.false_ne_true ((allow isOpaque).symm.trans trust)).elim
  obtain ⟨_, ordinary, _, _, bounded, noFree, _⟩ := cv
  refine ⟨ordinary, ?_⟩
  cases kind : d.kind <;> rw [kind] at result reads
  · obtain ⟨hostHint, _, found, _⟩ := result
    rw [kind] at hval value
    simp only [ite_true]
    refine ⟨rawType, rawValue, ?_, _, _, _, found, hty, hval⟩
    exact ⟨ty, val, bounded, noFree, value.1, value.2.1, hostHint,
      reads _ ⟨hostHint, rfl⟩⟩
  · simp only [reduceCtorEq, ite_false]
    exact ⟨rawType, ⟨ty, bounded, noFree, _, reads _ rfl, rfl⟩,
      _, result, trivial, rfl, hty⟩
  · simp only [reduceCtorEq, ite_false]
    exact ⟨rawType, ⟨ty, bounded, noFree, _, reads _ rfl, rfl⟩,
      _, result.1, trivial, rfl, hty⟩

theorem hostValue (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (opening : OpensRecord records limits a c)
    (info : c.info = .defn d) (safe : safetyDecline d = none)
    (held : recordOf view.env a = some c)
    (allow : d.kind = .opaq → (keyOf t a).isCompilerTrustOpaque = false)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    ValueReading view t a c d (soloSelf t a) env := by
  obtain ⟨auth, _, cs, _, _, hadm, decode, _, fidelity⟩ := checkUniformWith_fidelity W accepted
  cases Except.ok.inj (hadm.symm.trans admitted)
  have checked := (Claim.admitBinding_inv hadm).2.2.2.2.1
  have read := (decodeRecords_ok_iff ..).mp decode
  obtain ⟨_, row, image⟩ := opening
  have mem := Ix.Kernel.Admission.readAt read row image
  have exactStore := IxVM.Refinement.Endpoint.uniform_store_exact (hint := hint) auth read prepared
  let cx := streamContext Address.admissionHash t pre cs blobs hint
  have stored : cx.store a = some c := fidelity.owner _ _ mem
  have own := Assembly.streamContext_memberKey_singleton exactStore checked stored
    (by rw [info]; trivial)
  obtain ⟨_, values⟩ := fidelity.values
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rawType, rawValue, _, _, _, _, stream, _, _, _, key,
    ty, val, _, _, _, _, _, installed⟩ := values a c 0 d mem (.single info)
  cases Except.ok.inj (key.symm.trans own)
  have empty := Ix.HostAdmission.prefix_levels stream (Assembly.preludeFor_projLevels_empty prepared)
  rw [Assembly.projRewrite_eq_none empty] at installed
  have keys : ∀ x k, cx.keyAt x = .ok k → k = keyOf t x :=
    fun _ _ hk => Assembly.streamContext_keyAt_ok_inv exactStore checked hk
  have self : ∀ i k,
      (if (i == 0) = true then some (cx.memberKey (.member a 0)) else none) = some (.ok k) →
      soloSelf t a i = some (.ok k) := by
    intro i k hi
    unfold soloSelf
    rw [own] at hi
    exact hi
  have move {e : Ixon.Expr} {v : Ix.Kernel.Expr .anon}
      (h : (definitionMemberReader cx a c).read e = .ok v) :
      (exprReader t (fun x => view.env.blobs.get? x) c id (soloSelf t a)).read e = .ok v := by
    simp only [definitionMemberReader, info, definitionReader] at h
    exact ReaderReads.exprReader_mono (blob := cx.blob) blobCompat
      (ReaderReads.read_reads checked keys self h)
  have reads : ∀ ci, DefnShape d.kind ⟨keyOf t a, singletonLps d.lvls, rawType⟩ rawValue ci →
      Reads t view.env a ci := by
    intro ci shape
    refine ReadsIn.of_defn held info ?_ ⟨rawType, rawValue, move ty, move val, shape⟩
    simpa only [InLogic, info] using safe
  exact valueReading_of_install allow installed (move ty) (move val) reads

theorem host (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (opening : OpensRecord records limits a c)
    (info : c.info = .defn d) (kind : d.kind = .defn) (safe : d.safety = .safe)
    (held : recordOf view.env a = some c)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    reservedBasisNames.contains (keyOf t a) = false ∧
    ∃ rawType rawValue, Input view t a c d (soloSelf t a) rawType rawValue ∧
      Stored env (keyOf t a) (singletonLps d.lvls) rawType rawValue := by
  have safety : safetyDecline d = none := by rw [safetyDecline, kind, safe]; rfl
  have h := hostValue W accepted admitted prepared opening info safety held
    (by intro eq; cases kind.symm.trans eq) blobCompat
  simpa only [ValueReading, kind, ite_true] using h

/-- Physical sibling projections fix the self keys, independently of
the order in which the host checks the declarations. -/
theorem hostMemberValue (W : Type) [SetTheory W]
    {i : UInt64} {owner : Address} {ms : Array Ixon.MutConst}
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (opening : OpensRecord records limits owner c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d))
    (siblings : ∀ j, j < ms.size → OpensRecord records limits (Core.dprjAddr owner j)
      ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
    (heldProjection : recordOf view.env (Core.dprjAddr owner i.toNat) =
      some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (heldBlock : recordOf view.env owner = some c)
    (allow : d.kind = .opaq → (keyOf t (Core.dprjAddr owner i.toNat)).isCompilerTrustOpaque = false)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    let a := Core.dprjAddr owner i.toNat
    ValueReading view t a c d (blockSelf t owner ms) env := by
  intro a
  obtain ⟨auth, _, cs, _, _, hadm, decode, _, fidelity⟩ := checkUniformWith_fidelity W accepted
  cases Except.ok.inj (hadm.symm.trans admitted)
  have checked := (Claim.admitBinding_inv hadm).2.2.2.2.1
  have read := (decodeRecords_ok_iff ..).mp decode
  obtain ⟨_, row, image⟩ := opening
  have mem := Ix.Kernel.Admission.readAt read row image
  have store := IxVM.Refinement.Endpoint.uniform_store_exact (hint := hint) auth read prepared
  let cx := streamContext Address.admissionHash t pre cs blobs hint
  have held : cx.store owner = some c := fidelity.owner owner c mem
  have wire := (IxVM.Refinement.Endpoint.input_wire read (owner, c) mem).1
  change c.info.wireWF at wire
  rw [info] at wire
  have width : ms.size < UInt64.size := wire.1
  obtain ⟨_, _, _, _, _, _, _, stream, _⟩ := readUniform_spec fidelity.read
  obtain ⟨_, rows, _, _⟩ := readStreamBareWithStored_spec stream
  obtain ⟨_, _, readBlock, _⟩ := rows.mem_input mem
  obtain ⟨all, logic⟩ := IxVM.Refinement.Endpoint.blockShape readBlock info slot
  have key : ∀ j, j < ms.size →
      cx.memberKey (.member owner j) = .ok (keyOf t (Core.dprjAddr owner j)) := by
    intro j lt
    obtain ⟨e, atJ⟩ := all j lt
    have proj : cx.store (Core.dprjAddr owner j) =
        some ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩ := by
      obtain ⟨bytes, input, parsed⟩ := siblings j lt
      exact fidelity.owner _ _ (Ix.Kernel.Admission.readAt read input parsed)
    exact Assembly.streamContext_memberKey_dprj_at store checked held info atJ
      (Nat.lt_trans lt width) (fun _ _ => ⟨_, proj⟩)
      (fun _ hit => Option.some.inj (hit.symm.trans proj))
  have selectedKey := key i.toNat (Array.getElem?_eq_some_iff.mp slot).1
  have self : ∀ j k, (if j < ms.size then some (cx.memberKey (.member owner j)) else none) =
      some (.ok k) → blockSelf t owner ms j = some (.ok k) := by
    intro j k hit
    split at hit
    · rename_i lt
      obtain ⟨e, atJ⟩ := all j lt
      rw [key j lt] at hit
      rw [blockSelf, atJ]
      exact hit
    · cases hit
  have keys : ∀ x k, cx.keyAt x = .ok k → k = keyOf t x :=
    fun _ _ hk => Assembly.streamContext_keyAt_ok_inv store checked hk
  have move {e : Ixon.Expr} {v : Ix.Kernel.Expr .anon}
      (h : (definitionMemberReader cx owner c).read e = .ok v) :
      (exprReader t (fun x => view.env.blobs.get? x) c id (blockSelf t owner ms)).read e =
        .ok v := by
    simp only [definitionMemberReader, info] at h
    exact ReaderReads.exprReader_mono (blob := cx.blob) blobCompat
      (ReaderReads.read_reads checked keys self h)
  obtain ⟨_, values⟩ := fidelity.values
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rawType, rawValue, _, _, _, _, prefixRead, _, _, _, memberKey,
    ty, val, _, _, _, _, _, installed⟩ := values owner c i.toNat d mem (.member info slot)
  cases Except.ok.inj (memberKey.symm.trans selectedKey)
  have empty := Ix.HostAdmission.prefix_levels prefixRead (Assembly.preludeFor_projLevels_empty prepared)
  rw [Assembly.projRewrite_eq_none empty] at installed
  have reads : ∀ ci, DefnShape d.kind ⟨keyOf t a, singletonLps d.lvls, rawType⟩ rawValue ci →
      Reads t view.env a ci := by
    intro ci shape
    refine ⟨_, heldProjection, c, ms, d, ?_, rawType, rawValue, move ty, move val, shape⟩
    refine ⟨heldBlock, info, slot, ?_, rfl, logic⟩
    simp [IxVM.Consistency.memberProjection]
  exact valueReading_of_install allow installed (move ty) (move val) reads

/-- Physical sibling projections fix the self keys, independently of
the order in which the host checks the declarations. -/
theorem hostMember (W : Type) [SetTheory W]
    {i : UInt64} {owner : Address} {ms : Array Ixon.MutConst}
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (opening : OpensRecord records limits owner c)
    (info : c.info = .muts ms) (slot : ms[i.toNat]? = some (.defn d)) (kind : d.kind = .defn)
    (siblings : ∀ j, j < ms.size → OpensRecord records limits (Core.dprjAddr owner j)
      ⟨.dPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩)
    (heldProjection : recordOf view.env (Core.dprjAddr owner i.toNat) =
      some ⟨.dPrj ⟨i, owner⟩, #[], #[], #[], #[]⟩)
    (heldBlock : recordOf view.env owner = some c)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes) :
    let a := Core.dprjAddr owner i.toNat
    reservedBasisNames.contains (keyOf t a) = false ∧
    ∃ rawType rawValue, Input view t a c d (blockSelf t owner ms) rawType rawValue ∧
      Stored env (keyOf t a) (singletonLps d.lvls) rawType rawValue := by
  intro a
  have h := hostMemberValue W accepted admitted prepared opening info slot siblings
    heldProjection heldBlock (by intro eq; cases kind.symm.trans eq) blobCompat
  simpa only [ValueReading, kind, ite_true] using h

variable {callsA callsB : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)}

def ReadsDefinitions (view : View) (t : RoleTable) (env : Env .anon) : Prop :=
  ∀ (a : Address) cv body h lps rawTy rawValue hint,
    env.find? (keyOf t a) = some (.defnInfo cv body h) →
    Reads t view.env a (.defnInfo ⟨keyOf t a, lps, rawTy⟩ rawValue hint) →
    cv.name = keyOf t a ∧ cv.levelParams = lps ∧ Annotates cv.type rawTy ∧ Annotates body rawValue

private theorem nativeDefinitions {R E : Ixon.Env} {extra : List ByteArray}
    (hashed : SelfHashed view) (noCol : ¬GenuineCollision view extra (callsA ++ callsB))
    (loadA : LoadedBy callsA E) (loadB : LoadedBy callsB R)
    (hashTable : IxVM.Refinement.Hashed callsB b.bytes)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (table : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (origins : ∀ ci ∈ (claimedEnv env).consts, (∃ tbl, ci = .projInfo tbl) ∨
      PinnedBasis ci ∨ ∃ a, KeptIn t (storeOver E R) (blobOver E R) a ci) :
    ReadsDefinitions view t env := by
  obtain ⟨_, _, _, _, agree⟩ := Endpoint.noCollision_agrees_with_view
    hashed noCol loadA loadB hashTable admitted table rfl admitted
  intro a cv body h lps rawTy rawValue hint found read
  obtain ⟨mem, _⟩ := seed_claimed found
  rcases origins _ mem with ⟨_, impossible⟩ | pin | ⟨a', kept⟩
  · cases impossible
  · exact (Endpoint.pinnedBasis_not_defn_thm pin).1 _ _ _ rfl |>.elim
  have unique := (RoleTable.check_nodup (Claim.admitBinding_inv admitted).2.2.2.2.1).1
  have same := keyOf_inj unique ((Typing.keptIn_name kept).symm.trans (Semantics.Env.find?_name found))
  subst a'
  obtain ⟨_, _, actual, stored⟩ := kept
  rcases agree a _ _ actual read with eq | ⟨_, _, _, _, eq, eq'⟩ | ⟨_, _, _, _, eq'⟩
  · rw [eq] at stored
    exact ⟨stored.1.1, stored.1.2.1, stored.1.2.2, stored.2.1⟩
  · cases eq'
    rw [eq] at stored
    exact ⟨stored.1.1, stored.1.2.1, stored.1.2.2, stored.2.1⟩
  · cases eq'

/-- Header agreement is independent of reducibility hints and inductive capabilities. -/
def ReadsHeaders (view : View) (t : RoleTable) (env : Env .anon) : Prop :=
  ∀ a ci decl, reservedBasisNames.contains (keyOf t a) = false →
    env.find? (keyOf t a) = some ci → Reads t view.env a decl →
    ValStored ci.toConstantVal decl.toConstantVal

private theorem nativeHeaders {R E : Ixon.Env} {extra : List ByteArray}
    (hashed : SelfHashed view) (noCol : ¬GenuineCollision view extra (callsA ++ callsB))
    (loadA : LoadedBy callsA E) (loadB : LoadedBy callsB R)
    (hashTable : IxVM.Refinement.Hashed callsB b.bytes)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (table : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (origins : ∀ ci ∈ (claimedEnv env).consts, (∃ tbl, ci = .projInfo tbl) ∨
      PinnedBasis ci ∨ ∃ a, KeptIn t (storeOver E R) (blobOver E R) a ci) :
    ReadsHeaders view t env := by
  obtain ⟨_, _, _, _, agree⟩ := Endpoint.noCollision_agrees_with_view
    hashed noCol loadA loadB hashTable admitted table rfl admitted
  intro a ci decl ordinary found read
  obtain ⟨mem, notAux⟩ := seed_claimed found
  rcases origins _ mem with ⟨tbl, rfl⟩ | ⟨kind, pin⟩ | ⟨a', kept⟩
  · exact (notAux _ _ rfl).elim
  · have all : ∀ k : BasisKind,
        (k.declsA (md := .anon)).all (fun c => reservedBasisNames.contains c.name) = true := by
      intro k; cases k <;> decide
    have res := List.all_eq_true.mp (all kind) ci pin
    rw [Semantics.Env.find?_name found, ordinary] at res
    cases res
  have unique := (RoleTable.check_nodup (Claim.admitBinding_inv admitted).2.2.2.2.1).1
  have same := keyOf_inj unique ((Typing.keptIn_name kept).symm.trans (Semantics.Env.find?_name found))
  subst a'
  obtain ⟨_, original, actual, stored⟩ := kept
  have valEq : original.toConstantVal = decl.toConstantVal := by
    rcases agree a _ _ actual read with rfl | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ <;> rfl
  rw [← valEq]
  exact stored.1

/-- All nineteen pinned declarations are present after the native fold. -/
def Pins (env : Env .anon) : Prop :=
  ∀ k, reservedBasisNames.contains k = true → env.find? k = some (pinnedInfo k)

private theorem nativePins {envT : Env .anon} {R : Ixon.Env}
    (shape : TableShape.{0} t (fun _ => True) R envT)
    (nodup : (env.consts.map (·.name)).Nodup)
    (extendsT : ∀ ci ∈ envT.consts, ci ∈ env.consts) : Pins env := by
  intro k reserved
  have names : TableInhabit.basisEnv.consts.map (·.name) = reservedBasisNames.reverse := rfl
  have present : k ∈ TableInhabit.basisEnv.consts.map (·.name) := by
    rw [names, List.mem_reverse]
    exact List.contains_iff_mem.mp reserved
  obtain ⟨ci, mem, rfl⟩ := List.mem_map.mp present
  obtain ⟨kind, pin⟩ := TableInhabit.basisEnv_pinned ci mem
  have installed := extendsT ci (shape.pins kind ci pin)
  have lookup : env.find? ci.name = some ci :=
    Ix.Cert.AcceptedKeys.find?_name_of_nodup nodup ci installed
  rw [lookup]
  simp only [TableInhabit.basisEnv, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- One native fold supplies the root, the provenance of ordinary
    declarations, and the installed kernel basis. -/
theorem nativeValues (W : Type) [SetTheory W] {extra : List ByteArray}
    {cv : Ix.Kernel.ConstantVal .anon} {proof : Ix.Kernel.Expr .anon}
    (hashed : SelfHashed view) (noCol : ¬GenuineCollision view extra (callsA ++ callsB))
    (hashTable : IxVM.Refinement.Hashed callsB b.bytes)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (table : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (target : Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv proof) :
    ∃ e, Nonempty (Model W (claimedEnv e)) ∧ ReadsDefinitions view t e ∧ ReadsHeaders view t e ∧ Pins e ∧
      ∃ stored body, e.find? (keyOf t a) = some (.thmInfo stored body) ∧
        StoredAs (.thmInfo stored body) (.thmInfo cv proof) := by
  obtain ⟨_, _, _, _, e, _, _, _, _, stored, body, loadB, shape, _, _, _, _, loadA, _, nodup, extendsT,
    origins, found, _, name, levels, type, value, models, _⟩ := target
  exact ⟨e, models W, nativeDefinitions hashed noCol loadA loadB hashTable admitted table origins,
    nativeHeaders hashed noCol loadA loadB hashTable admitted table origins,
    nativePins shape nodup extendsT, stored, body, found, ⟨name, levels, type⟩, value⟩

/-- A single native environment witnesses both the selected theorem and
the origin of every definition lookup in that same fold. -/
theorem native (W : Type) [SetTheory W] {extra : List ByteArray}
    {cv : Ix.Kernel.ConstantVal .anon} {proof : Ix.Kernel.Expr .anon}
    (hashed : SelfHashed view) (noCol : ¬GenuineCollision view extra (callsA ++ callsB))
    (hashTable : IxVM.Refinement.Hashed callsB b.bytes)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (table : view.env.roleBinding = some ⟨b.address, b.bytes⟩)
    (target : Endpoint.TheoremAt view t callsA callsB b.address [a] a a cv proof) :
    ∃ e, Nonempty (Model W (claimedEnv e)) ∧ ReadsDefinitions view t e ∧
      ∃ stored body, e.find? (keyOf t a) = some (.thmInfo stored body) ∧
        StoredAs (.thmInfo stored body) (.thmInfo cv proof) := by
  obtain ⟨e, model, defs, _, _, root⟩ := nativeValues W hashed noCol hashTable admitted table target
  exact ⟨e, model, defs, root⟩

end Ix.Cert.BackendAgreement.DefinitionSource
