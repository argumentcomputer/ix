import IxBackendBinders.FamilyHost
import IxBackendBinders
import IxCCAiur.IxVM.FamilyReading

/-! # Matching physical family members to their host projection keys -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace Ix.Cert.BackendAgreement.Family

open Ix.Kernel Ix.Kernel.Reader Ix.Kernel.Admission IxVM.Refinement IxVM.Consistency
open IxCCAiur.IxVM Wire WireLift IxonWire ClaimVerify FamilyInstallation
open Ixon.Verify.Codec Ixon.Verify.Codec.NonrecursiveConstant Ixon.Verify.Codec.ConstantTables
open private IxCCAiur.IxVM.ProjectionIndex.byteCons from IxCCAiur.IxVM.ProjectionIndex

variable {pre : Prelude .anon} {limits : Limits} {records : Records}
    {blobs : Ix.Kernel.Ingress.Blobs} {hint : ConstRef Address → Option ReducibilityHint}
    {env : Env .anon} {t : RoleTable} {owner : Address} {c : Ixon.Constant}
    {ms : Array Ixon.MutConst} {view : View} {b : Binding}
    {rt : WRoleTable} {st : LoadedEnv} {p : VerifyParams}

private theorem parsedCtorsLength {fuel n : Nat} {acc : WConstRefs}
    {s : ByteList} {res : ParseWCtors}
    (read : parseWCtors fuel acc n s = res) (ok : res.ok = true) :
    res.vals.length = n := by
  induction n generalizing acc s res with
  | zero => cases read; rfl
  | succ n ih =>
    rw [parseWCtors] at read
    dsimp only at read
    split at read
    · cases read; cases ok
    split at read
    · cases read; cases ok
    rename_i tail
    cases read
    exact congrArg Nat.succ (ih rfl tail)

private theorem indBound {fuel : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWInd}
    (bytes : ByteListOk s) (read : parseWInd fuel acc s = res) (ok : res.ok = true) :
    res.val.ctors.length < 4^16 := by
  unfold parseWInd at read
  dsimp only at read
  repeat' split at read
  all_goals cases read; try cases ok
  rename_i _ safe _ levels _ params _ indices _ expr _ count _ ctors
  have b := (parseU8_reads bytes rfl (Bool.and_eq_true_iff.mp safe).1).2.1
  have b := (parseTagN0Small_reads b rfl levels).2.1
  have b := (parseTagN0Small_reads b rfl params).2.1
  have b := (parseTagN0Small_reads b rfl indices).2.1
  obtain ⟨_, _, b, _⟩ := parseWExpr_reads b rfl expr
  exact (parsedCtorsLength rfl ctors).symm ▸ (parseTagN0Small_reads b rfl count).1

private theorem membersBound {fuel mode n : Nat} {acc : WConstRefs} {s : ByteList} {res : ParseWMutConsts}
    (bytes : ByteListOk s) (read : parseWMutConstsAux fuel acc mode n s = res) (ok : res.ok = true) :
    ∀ ind, .indc ind ∈ res.vals → ind.ctors.length < 4^16 := by
  induction n generalizing acc mode s res with
  | zero => cases read; exact fun _ h => nomatch h
  | succ n ih =>
    unfold parseWMutConstsAux at read
    dsimp only at read
    split at read
    · cases read; cases ok
    rename_i tag
    have tagRest := (parseU8_reads bytes rfl tag).2.1
    repeat' split at read
    all_goals cases read; try cases ok
    all_goals rename_i _ first _ tail
    · obtain ⟨_, _, b, _⟩ := parseWDef_reads tagRest rfl first
      intro ind member
      rcases List.mem_cons.mp member with bad | later
      · cases bad
      exact ih b rfl tail ind later
    · obtain ⟨_, _, b, _⟩ := parseWInd_reads tagRest rfl first
      intro ind member
      rcases List.mem_cons.mp member with eq | later
      · cases eq
        exact indBound tagRest rfl first
      exact ih b rfl tail ind later
    · obtain ⟨_, _, b, _⟩ := parseWRec_reads tagRest rfl first
      intro ind member
      rcases List.mem_cons.mp member with bad | later
      · cases bad
      exact ih b rfl tail ind later

private theorem infoBound {fuel : Nat} {acc : WConstRefs} {s : ByteList}
    {res : ParseWConstInfo} {members : List WMutConst} {ind : WInd}
    (bytes : ByteListOk s) (read : parseWConstInfo fuel acc s = res)
    (ok : res.ok = true) (info : res.val = .muts members) (member : .indc ind ∈ members) :
    ind.ctors.length < 4^16 := by
  unfold parseWConstInfo at read
  dsimp only at read
  split at read
  · cases read; cases ok
  rename_i valid
  obtain ⟨_, _, _, rest, _⟩ := parseTagN4_reads bytes rfl (Bool.and_eq_true_iff.mp valid).1
  split at read
  · split at read
    · rename_i success
      cases read
      cases info
      exact membersBound (fuel := fuel) (mode := 0) (n := (parseTagN4 s).lo32)
        (acc := acc) rest rfl success ind member
    · cases read; cases ok
  · unfold parseWConstFlag13 at read
    dsimp only at read
    repeat' split at read
    all_goals cases read; first | cases ok; cases info | cases info
  · cases read; cases ok

/-- The wire constructor count bounds every projection index the checker emits. -/
theorem ctorBound {s : ByteList} {pc : ParsedWConst} {members : List WMutConst} {ind : WInd}
    (bytes : ByteListOk s) (parse : parseWConstantWithRefs s = some pc)
    (info : pc.c.info = .muts members) (member : .indc ind ∈ members) :
    ind.ctors.length < 4^16 := by
  unfold parseWConstantWithRefs at parse
  dsimp only at parse
  split at parse
  · cases parse
  rename_i success
  repeat' split at parse
  all_goals cases parse <;> exact infoBound bytes rfl success info member

private theorem ctorAddress (i j : Nat) (smallI : i < 4^16) (smallJ : j < 4^16)
    (width : owner.hash.size = 32) :
    mutCtorProjAddr blake3PureWords (digestWordsOfAddress owner) i j =
      digestWordsOfAddress (ctorAddr owner i j) := by
  let d := digestWordsOfAddress owner
  let tail : ByteList := .cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))
  have idx : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt (by change _ < 18446744073709551616; omega)
  have cidx : j.toUInt64.toNat = j := UInt64.toNat_ofNat_of_lt (by change _ < 18446744073709551616; omega)
  have preJ := ProjectionIndex.prependTagN0_bytes j.toUInt64 (by omega) (prependDigestWords d tail)
  have preI := ProjectionIndex.prependTagN0_bytes i.toUInt64 (by omega)
    (prependTagN0 j (prependDigestWords d tail))
  rw [idx] at preI
  rw [cidx] at preJ
  have split : prependDigestWords d tail = byteListAppend (digestWordsToByteList d) tail := rfl
  have address : byteArrayOfByteList (digestWordsToByteList d) = owner.hash :=
    congrArg _root_.Address.hash (addressOfDigestWords_ofAddress width)
  have ser : serWProjConstant 4 i (some j) d =
      .cons 212 (prependTagN0 i (prependTagN0 j (prependDigestWords d tail))) := rfl
  have wf : NonrecursiveConstantWireWF (constructorProjection owner i j) :=
    ⟨.cPrj width, by change 0 < UInt64.size; decide, by simp [constructorProjection],
      by change 0 < UInt64.size; decide, by simp [constructorProjection],
      by change 0 < UInt64.size; decide, by simp [constructorProjection], Ixon.bindersWireWF_empty⟩
  unfold mutCtorProjAddr ctorAddr
  rw [PartitionGlue.blake3PureWords_eq_digestWordsOfAddress]
  apply congrArg digestWordsOfAddress
  apply congrArg _root_.Address.blake3Pure
  unfold Ixon.serConstant
  rw [ser, IxCCAiur.IxVM.ProjectionIndex.byteCons, preI, preJ, split, byteArrayOfByteList_append,
    address, (putConstant_writes_nonrecursive _ wf).runPut]
  simp only [nonrecursiveConstantBytes, nonrecursiveInfoBytes, constructorProjBytes, bindersBytes,
    constructorProjection, listBytes, ByteArray.append_empty, ByteArray.append_assoc]
  rfl

/-- The records and projections shared by the two host-side readers. -/
structure Shared (limits : Limits) (records : Records) (view : View)
    (owner : Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst) : Prop where
  host : OpenBlock limits records owner c ms
  held : recordOf view.env owner = some c
  logic : InLogic c
  former : ∀ (i : Nat) ind, ms[i]? = some (.indc ind) →
    recordOf view.env (memberAddr owner i (.indc ind)) = some (IxVM.Consistency.memberProjection owner i (.indc ind))
  ctor : ∀ (i j : Nat) ind ct, ms[i]? = some (.indc ind) → ind.ctors[j]? = some ct →
    recordOf view.env (ctorAddr owner i j) = some (constructorProjection owner i j)

abbrev ctx (rt : WRoleTable) (st : LoadedEnv) (owner : Address)
    (c : Ixon.Constant) (ms : Array Ixon.MutConst) : ConvCtx :=
  familyCtx rt st (digestWordsOfAddress owner) (ofIxonConstant c) (ms.toList.map ofIxonMutConst)

def Input (view : View) (t : RoleTable) (owner : Address) (c : Ixon.Constant)
    (ms : Array Ixon.MutConst) (env : Env .anon) (rt : WRoleTable)
    (st : LoadedEnv) (raw : Family.Info) : Prop :=
  ∃ a src slot, raw.name = keyOf t a ∧ Slot.Matches slot raw ∧
    term (ctx rt st owner c ms) (ofIxonConstant c) (ofIxonExpr src) = some raw.toConstantVal.type ∧
    HostInput view t owner c ms env a src raw.toConstantVal.levelParams slot ∧
    ∀ ty, (exprReader t (fun x => view.env.blobs.get? x) c id (blockSelf t owner ms)).read src = .ok ty →
      ∃ decl, Reads t view.env a decl ∧ decl.toConstantVal = ⟨keyOf t a, raw.toConstantVal.levelParams, ty⟩

private theorem physical {i : Nat} {ind : WInd}
    (wire : (ms.toList.map ofIxonMutConst)[i]? = some (.indc ind)) :
    ∃ src, ms[i]? = some (.indc src) ∧ ofIxonInd src = ind := by
  rw [List.getElem?_map, Array.getElem?_toList] at wire
  obtain ⟨m, atI, eq⟩ := Option.map_eq_some_iff.mp wire
  cases m with
  | indc src => exact ⟨src, atI, WMutConst.indc.inj eq⟩
  | defn | recr => cases eq

theorem input (W : Type) [SetTheory W] {raw : Family.Info} {s : ByteList} {pc : ParsedWConst}
    (accepted : checkUniformWith Address.admissionHash b pre limits records blobs hint = .ok env)
    (admitted : admitBinding Address.admissionHash b = .ok t)
    (prepared : preludeFor t = .ok pre)
    (shared : Shared limits records view owner c ms)
    (blobCompat : ∀ x bytes, (streamContext Address.admissionHash t pre [] blobs hint).blob x =
      some bytes → view.env.blobs.get? x = some bytes)
    (width : owner.hash.size = 32) (bytes : ByteListOk s)
    (parse : parseWConstantWithRefs s = some pc) (projected : ofIxonConstant c = pc.c)
    (keys : ∀ x : Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x)
    (member : MemberRead rt st (digestWordsOfAddress owner) (ofIxonConstant c)
      (ms.toList.map ofIxonMutConst) raw) :
    Input view t owner c ms env rt st raw := by
  have shape := shared.host.2.1
  have wire : pc.c.info = .muts (ms.toList.map ofIxonMutConst) := by
    rw [← projected]
    simp only [ofIxonConstant, shape, ofIxonConstInfo]
  cases member with
  | @former i ind ty slot read =>
    obtain ⟨src, atI, rfl⟩ := physical slot
    have small := ProjectionIndex.memberIndex_lt bytes parse wire slot
    let a := memberAddr owner i (.indc src)
    have key : keyOfAddr rt (mutMemberProjAddr blake3PureWords (digestWordsOfAddress owner)
        i (.indc (ofIxonInd src))) = keyOf t a := by
      rw [show WMutConst.indc (ofIxonInd src) = ofIxonMutConst (.indc src) from rfl,
        SelfKeys.member_address _ _ small width]
      exact keys a (Blake3.Pure.hash _).property
    have site := (host W accepted admitted prepared shared.host blobCompat atI).1
    refine ⟨a, src.typ, .former, key, trivial, read, ?_, ?_⟩
    · simp only [Ix.Kernel.ConstantInfo.toConstantVal, ofIxonInd, PrimEqnsBridge.levelParamsRange_eq]
      exact site
    · intro rawTy rawRead
      refine ⟨.indInfo ⟨keyOf t a, singletonLps src.lvls, rawTy⟩ {}, ?_, ?_⟩
      · exact ReadsIn.of_ind (by change i < 18446744073709551616; omega) shared.held shape atI shared.logic
          (shared.former i src atI) ⟨rawTy, {}, rawRead, rfl⟩
      · simp only [Ix.Kernel.ConstantInfo.toConstantVal, ofIxonInd, PrimEqnsBridge.levelParamsRange_eq]
        rfl
  | @ctor i ind ct ty slot pos read =>
    obtain ⟨src, atI, rfl⟩ := physical slot
    have small := ProjectionIndex.memberIndex_lt bytes parse wire slot
    let j := ct.cidx
    change (src.ctors.toList.map ofIxonCtor)[j]? = some ct at pos
    rw [List.getElem?_map, Array.getElem?_toList] at pos
    obtain ⟨srcCt, atJ, rfl⟩ := Option.map_eq_some_iff.mp pos
    have held := shared.ctor i _ src srcCt atI atJ
    have len := ctorBound bytes parse wire (List.mem_of_getElem? slot)
    simp only [ofIxonInd, List.length_map, Array.length_toList] at len
    have bound := Nat.lt_trans (Array.getElem?_eq_some_iff.mp atJ).1 len
    let a := ctorAddr owner i srcCt.cidx.toNat
    have key : keyOfAddr rt (mutCtorProjAddr blake3PureWords (digestWordsOfAddress owner)
        i srcCt.cidx.toNat) = keyOf t a := by
      rw [ctorAddress i srcCt.cidx.toNat small bound width]
      exact keys a (Blake3.Pure.hash _).property
    have site := ((host W accepted admitted prepared shared.host blobCompat atI).2 _ _ atJ).2
    refine ⟨a, srcCt.typ, .ctor srcCt.params.toNat srcCt.fields.toNat, key, ⟨rfl, rfl⟩,
      read, ?_, ?_⟩
    · simp only [Ix.Kernel.ConstantInfo.toConstantVal, ofIxonCtor, PrimEqnsBridge.levelParamsRange_eq]
      exact site
    · intro rawTy rawRead
      refine ⟨.ctorInfo ⟨keyOf t a, singletonLps srcCt.lvls, rawTy⟩ srcCt.params.toNat srcCt.fields.toNat, ?_, ?_⟩
      · exact ReadsIn.of_ctor (by change i < 18446744073709551616; omega) (by change j < 18446744073709551616; omega) shared.held shape atI atJ rfl shared.logic
          held ⟨rawTy, rawRead, rfl⟩
      · simp only [Ix.Kernel.ConstantInfo.toConstantVal, ofIxonCtor, PrimEqnsBridge.levelParamsRange_eq]
        rfl

end Ix.Cert.BackendAgreement.Family
