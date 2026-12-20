import IxBackendBinders.FamilyMember
import IxBackendBinders.AxiomHeaders

/-! # User-defined inductive and constructor dependencies

The compiled lookup supplies the owner and slot. The host and native
readings are compared when the owner is open in both inputs.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Ix.Cert.BackendAgreement.Family

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Refinement IxVM.Consistency
open IxCCAiur.IxVM Wire WireLift IxonWire ClaimVerify VerifySemantics MutualMemberSemantics
open AxiomsTreeSemantics
open private Ix.Cert.BackendAgreement.Binders.tables from IxBackendBinders
open private Ix.Cert.BackendAgreement.Binders.Decodes.tree from IxBackendBinders.Reading

variable {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {hostEnv native compiled : Env .anon} {t : RoleTable} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {view : View} {b : Binding}
    {rt : WRoleTable} {st : LoadedEnv} {p : VerifyParams}

private theorem convert {src : Ixon.Expr} {ty val : Term} {s : ByteList} {pc : ParsedWConst}
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (valid : PartitionGlue.ParamsByteListOk p) (hashed : SelfHashed view)
    (auth : BlobTrieAuthIn p st.blobs) (clear : ¬ Literal.Clash p view c st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (width : owner.hash.size = 32) (wf : c.wireWF) (shape : c.info = .muts ms)
    (bytes : ByteListOk s) (parse : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c)
    (read : (exprReader t (fun x => view.env.blobs.get? x) c id (blockSelf t owner ms)).read src = .ok ty)
    (slot : FamilyInstallation.term (ctx rt st owner c ms) (ofIxonConstant c) (ofIxonExpr src) = some val) :
    val = ty := by
  let conv := ctx rt st owner c ms
  have table : Binders.Tables t c conv :=
    Ix.Cert.BackendAgreement.Binders.tables rfl rfl parse bytes projected wf keys
  have selfKeys : Binders.SelfKeysMatch conv (blockSelf t owner ms) :=
    SelfKeys.member bytes parse projected shape width rfl keys
  have literals : Literal.Aligned c conv (fun x => view.env.blobs.get? x) :=
    Literal.align valid hashed auth clear parse bytes projected rfl
  have ok := ((admitBinding_ok_iff ..).mp admitted).wellFormed
  have dec := (Binders.readRoot ok read table selfKeys literals rfl parse bytes projected).2
  have small : (ofIxonConstant c).sharing.length < 4^16 := by
    rw [projected]
    exact Sharing.count bytes parse
  have history := Sharing.plain conv small
  unfold Binders.RootDecodes at dec
  rw [show c.sharing.size = (ofIxonConstant c).sharing.length by simp [ofIxonConstant]] at dec
  have tree : FamilyInstallation.shareTree conv (ofIxonConstant c) =
      buildSharingTreeAux conv 0 .empty (ofIxonConstant c).sharing := by
    unfold FamilyInstallation.shareTree
    cases (ofIxonConstant c).sharing <;> rfl
  change FamilyInstallation.term conv _ _ = _ at slot
  unfold FamilyInstallation.term at slot
  rw [tree] at slot
  exact Ix.Cert.BackendAgreement.Binders.Decodes.tree dec history slot

def Member : Family.Info → Prop
  | .indInfo .. | .ctorInfo .. => True
  | _ => False

def Seen (env : Env .anon) (key : Key .anon) : Prop :=
  ∃ ci, env.find? key = some ci ∧ Member ci

def Source (p : VerifyParams) (rt : WRoleTable) (st : LoadedEnv)
    (addr : DigestWords) (ci : Family.Info) : Prop :=
  ∃ wc wms raw, FamilyInstallation.Authenticated p addr wc ∧ wc.info = .muts wms ∧
    FamilyInstallation.MemberRead rt st addr wc wms raw ∧ FamilyInstallation.From raw ci

theorem sourceOf (W : Type) [SetTheory W] {k : Key .anon} {ci : Family.Info}
    (valid : PartitionGlue.ParamsByteListOk p) (run : CheckRun p rt st compiled)
    (found : compiled.find? k = some ci) (member : Member ci)
    (ordinary : reservedBasisNames.contains k = false) (named : k.isAux = false) :
    ∃ addr, Source p rt st addr ci := by
  have family : FamilyInstallation.IsFamily ci := by cases ci <;> cases member <;> trivial
  obtain ⟨raw, input, related⟩ := FamilyInstallation.checked W valid run found family ordinary named
  obtain ⟨addr, lc, wms, _, _, _, _, _, _, _, _, _, _, _, auth, info, _, _, _, _, _, origins⟩ := input
  rcases origins with ⟨_, row⟩ | ⟨_, recRead⟩
  · exact ⟨addr, lc.c, wms, raw, auth, info, row, related⟩
  cases recRead
  obtain ⟨_, _, impossible⟩ := related
  cases ci <;> cases member
  all_goals cases impossible

def HeaderIn (env : Env .anon) (k : Key .anon) (ls : List LevelParam) (ty : Family.Term) : Prop :=
  ∃ ci, Member ci ∧ env.find? k = some ci ∧ ci.toConstantVal.levelParams = ls ∧
    AnnotOf ty ci.toConstantVal.type

def Same (hostEnv native compiled : Env .anon) (k : Key .anon) : Prop :=
  ∃ ls ty, HeaderIn hostEnv k ls ty ∧ HeaderIn native k ls ty ∧ HeaderIn compiled k ls ty

private theorem direct {raw ci : Family.Info} (rel : FamilyInstallation.From raw ci)
    (shape : Member ci) :
    AnnotOf raw.toConstantVal.type ci.toConstantVal.type ∨
      FamilyInstallation.Rechecked raw.toConstantVal.type ci.toConstantVal.type := by
  obtain ⟨_, _, data⟩ := rel
  cases ci <;> cases shape <;> cases raw <;> first | exact data | exact .inl data.2.2 | cases data

/-- Both branches retain the concrete stored slot that required
    weak-head reduction of its declared telescope. -/
def Reduced (hostEnv compiled : Env .anon) (k : Key .anon) : Prop :=
  (∃ ci ty, hostEnv.find? k = some ci ∧ Reopened ty ci.toConstantVal.type) ∨
  ∃ ci ty, compiled.find? k = some ci ∧ FamilyInstallation.Rechecked ty ci.toConstantVal.type

private theorem matchedMember {tag : Slot} {c : Family.Info} (h : Slot.Matches tag c) : Member c := by
  cases tag <;> cases c <;> trivial

theorem compare (W : Type) [SetTheory W] {k : Key .anon} {ci : Family.Info}
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok hostEnv)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (hashed : SelfHashed view) (origin : DefinitionSource.ReadsHeaders view t native)
    (valid : PartitionGlue.ParamsByteListOk p) (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (ordinary : reservedBasisNames.contains k = false)
    (atC : compiled.find? k = some ci) (family : Member ci) (atA : Seen native k)
    (source : Source p rt st (digestWordsOfAddress owner) ci)
    (shared : Shared limits records view owner c ms) :
    (∃ image, (owner, image) ∈ records ∧ ConstBytesCollision p image) ∨
      Literal.Clash p view c st.blobs ∨ Reduced hostEnv compiled k ∨
      Same hostEnv native compiled k := by
  obtain ⟨wc, wms, raw, authenticated, shape, member, related⟩ := source
  obtain ⟨bytes, pc, _, _, supplied, hash, parsed, read, exactRecord, projected⟩ := authenticated
  obtain ⟨image, row, decoded⟩ := shared.host.1
  have digest : Address.blake3Pure image = owner := ((checkUniformWith_fidelity W accepted).1.1 _ row).symm
  have width : owner.hash.size = 32 := digest ▸ (Blake3.Pure.hash image).property
  by_cases eq : byteArrayOfByteList bytes = image
  case neg =>
    have same := PartitionGlue.addressBlake3_eq_of_blake3PureWords_eq width hash
    exact .inl ⟨image, row, .inl ⟨bytes, by rw [digest]; exact supplied, eq, same.trans digest.symm⟩⟩
  rw [eq] at exactRecord
  right
  by_cases clash : Literal.Clash p view c st.blobs
  · exact .inl clash
  right
  have canonical := (Ixon.Verify.BoundedConstant.deConstant_spec _ _ _ _
    (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decoded).1).2.2
  cases Except.ok.inj (exactRecord.symm.trans canonical)
  have info := shared.host.2.1
  have actual : wc.info = .muts (ms.toList.map ofIxonMutConst) := by
    rw [← projected]
    simp only [ofIxonConstant, info, ofIxonConstInfo]
  cases WConstInfo.muts.inj (shape.symm.trans actual)
  have wire := projected.trans read.symm
  rw [← projected] at member
  have ok := valid.2.1 _ supplied
  obtain ⟨a, src, tag, key, _, readC, inHost, inView⟩ :=
    input W accepted admitted prepared shared blobCompat width ok parsed wire keys member
  have name : keyOf t a = k := key.symm.trans (related.1.symm.trans (Semantics.Env.find?_name atC))
  subst k
  obtain ⟨ty, readH, bounded, free, hostCI, lookupH, tagH, levelsH, annH⟩ := inHost ordinary
  rcases annH with aligned | ⟨_, reduced⟩
  · rcases direct related family with normal | reduced
    · have wf := (Ixon.Verify.Canonical.deConstant_spec _ _ _ _ decoded).2.1
      have exactType := convert admitted valid hashed auth clash keys width wf info ok parsed wire readH readC
      rw [exactType] at normal
      have isMem := matchedMember tagH
      obtain ⟨decl, readA, cv⟩ := inView ty readH
      obtain ⟨nativeCI, lookupA, isNative⟩ := atA
      have localType := origin _ _ _ ordinary lookupA readA
      rw [cv] at localType
      have ann := Decl.annot_of_annotates localType.2.2 free bounded 0
      exact .inr ⟨_, ty, ⟨hostCI, isMem, lookupH, levelsH, aligned⟩,
        ⟨nativeCI, isNative, lookupA, localType.2.1,
          ann.annotOf bounded (fvarsBelow_zero_of_hasFvar_false free)⟩,
        ⟨ci, family, atC, related.2.1, normal⟩⟩
    · exact .inl (.inr ⟨ci, _, atC, reduced⟩)
  exact .inl (.inl ⟨hostCI, ty, lookupH, reduced⟩)


/-- Each missing opening is attached to a physical owner recovered from
    the compiled checker. The other exits retain the actual collision or
    second telescope check. -/
def Stop (limits : Limits) (records : Records) (view : View)
    (p : VerifyParams) (rt : WRoleTable) (st : LoadedEnv)
    (hostEnv native compiled : Env .anon) (k : Key .anon) : Prop :=
  reservedBasisNames.contains k = true ∨ k.isAux = true ∨
  ¬ Seen native k ∨ ¬ Seen compiled k ∨ Reduced hostEnv compiled k ∨
  ∃ ci addr, compiled.find? k = some ci ∧ Member ci ∧ Source p rt st addr ci ∧
    ((¬ ∃ owner c ms, digestWordsOfAddress owner = addr ∧ Shared limits records view owner c ms) ∨
     ∃ owner c ms, digestWordsOfAddress owner = addr ∧ Shared limits records view owner c ms ∧
       ((∃ image, (owner, image) ∈ records ∧ ConstBytesCollision p image) ∨ Literal.Clash p view c st.blobs))

def Common (limits : Limits) (records : Records) (view : View)
    (p : VerifyParams) (rt : WRoleTable) (st : LoadedEnv)
    (hostEnv native compiled : Env .anon) : Prop :=
  ∀ k, Same hostEnv native compiled k ∨ Stop limits records view p rt st hostEnv native compiled k

theorem common (W : Type) [SetTheory W]
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok hostEnv)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (hashed : SelfHashed view) (origin : DefinitionSource.ReadsHeaders view t native)
    (run : CheckRun p rt st compiled) (valid : PartitionGlue.ParamsByteListOk p)
    (auth : BlobTrieAuthIn p st.blobs)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    Common limits records view p rt st hostEnv native compiled := by
  intro k
  by_cases same : Same hostEnv native compiled k
  · exact .inl same
  right
  unfold Stop
  cases reserved : reservedBasisNames.contains k
  case true => exact .inl rfl
  right
  cases aux : k.isAux
  case true => exact .inl rfl
  right
  by_cases atA : Seen native k
  case neg => exact .inl atA
  right
  by_cases atC : Seen compiled k
  case neg => exact .inl atC
  right
  obtain ⟨ci, found, shape⟩ := atC
  obtain ⟨addr, src⟩ := sourceOf W valid run found shape reserved aux
  by_cases shared : ∃ owner c ms, digestWordsOfAddress owner = addr ∧ Shared limits records view owner c ms
  case neg => exact .inr ⟨ci, addr, found, shape, src, .inl shared⟩
  obtain ⟨owner, c, ms, rfl, block⟩ := shared
  rcases compare W accepted admitted prepared blobCompat hashed origin valid auth keys
      reserved found shape atA src block with record | blob | reduced | eq
  · exact .inr ⟨ci, _, found, shape, src, .inr ⟨owner, c, ms, rfl, block, .inl record⟩⟩
  · exact .inr ⟨ci, _, found, shape, src, .inr ⟨owner, c, ms, rfl, block, .inr blob⟩⟩
  · exact .inl reduced
  exact (same eq).elim

#guard_kernel_axioms common [propext, Classical.choice, Quot.sound]

end Ix.Cert.BackendAgreement.Family
