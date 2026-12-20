import IxVM_A_Refinement.Ordinary.SiblingRows
import IxVM_A_Refinement.Ordinary.DecodedLocator
import IxCK.Ixon.Verify.Framing

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

def HashConflict (calls : List (Call F)) : Prop :=
  ∃ b c, Hashed calls b ∧ Hashed calls c ∧ b ≠ c ∧
    _root_.Address.blake3Pure b = _root_.Address.blake3Pure c

private theorem same_bytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x,y,hx,hy,ne,same⟩

private def projection (b : ByteAddr) (i : Nat) : Ixon.Constant :=
  ⟨.rPrj ⟨i.toUInt64, Core.ixAddr b⟩, #[], #[], #[], #[]⟩

private theorem projection_wf (b : ByteAddr) (i : Nat) : (projection b i).wireWF := by
  exact ⟨b.size_toArray, by change 0 < UInt64.size; decide, by simp [projection], by change 0 < UInt64.size; decide,
    by simp [projection], by change 0 < UInt64.size; decide, by simp [projection], Ixon.bindersWireWF_empty⟩

/-- The recursor projection was read from the same physical slot of the
same family block that the candidate address authenticated. Its full
type and every rule are represented in the heap of the generated check. -/
def CheckedSibling (calls : List (Call F)) (entries : List SV) (endHeap : Heap F) (block locator rc originals flat family np bnl off : SV)
    (b : ByteAddr) (c : Ixon.Constant) (ms : Array Ixon.MutConst)
    (i : Nat) (r : Ixon.Recursor) : Prop :=
  r.isUnsafe = false ∧ r.k = false ∧ r.motives.toNat = ms.size ∧
  np = .field (r.params.toNat : F) ∧
  evalBinOp .add bnl off = .ok (.field (r.lvls.toNat : F)) ∧
  ∃ ptr h m x ci blobs sub,
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub ∧ (∀ cl ∈ sub, cl ∈ calls) ∧
    (Hashed sub (Ixon.serConstant (projection b i)) ∧ Ingress.HashedPairs sub blobs) ∧
    loadValue m x = .ok ci ∧
    Ingress.RawRecrValRep c.refs.toList (Ingress.blockRecurAddrs (Core.ixAddr b) ms.toList)
      c.univs.toList c.sharing.toList blobs m r (Core.ixAddr b) i ci ∧
    Header rc block locator originals family ptr (.field (ms.size : F)) np bnl off (.field (i : F)) ci m ∧
    Position calls entries endHeap rc flat family np off (.field (i : F)) ci m

private theorem flag_false {b : Bool} (eq : Ingress.repBoolField b = .field 0) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd (Aiur.Value.field.inj eq) one_ne_zero

theorem Visit.pinned {calls : List (Call F)} {entries : List SV} {endHeap : Heap F} {block locator rc originals flat family np bnl off : SV}
    {b a : ByteAddr} {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {i : Nat} {r : Ixon.Recursor} (unique : ¬ HashConflict calls)
    (hash : Hashed calls bytes) (owner : _root_.Address.blake3Pure bytes = Core.ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2^32) (atI : ms[i]? = some (.recr r))
    (expected : Hashed calls (Ixon.serConstant (projection b i)))
    (address : Core.ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (projection b i)))
    (visit : Visit calls entries endHeap rc block locator originals flat family (.field (ms.size : F)) np bnl off i a) :
    CheckedSibling calls entries endHeap block locator rc originals flat family np bnl off b c ms i r := by
  obtain ⟨ptr, h, m, x, ci, data, recAddr, blobs, sub, _, read, inside, ⟨hashed, pairs⟩, loc, parse, raw,
    loaded, headerProof, position⟩ := visit
  have same := same_bytes unique (Core.hashed_mono inside hashed) expected (loc.trans address)
  subst data
  have recEq := Except.ok.inj (parse.symm.trans
    (Ixon.Verify.deConstantExact_serConstant _ (projection_wf b i)))
  subst recAddr
  simp only [Ingress.GetCIRawResult, projection] at raw
  obtain ⟨-, payload, c', ms', r', v, inCall, key, decode, _, info, mem, actual, representation⟩ := raw
  have sameBlock := same_bytes unique (Core.hashed_mono inside inCall) hash (key.trans owner.symm)
  subst payload
  have ec := Except.ok.inj (decode.symm.trans decoded)
  subst c'
  have em := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [ix, Array.getElem?_toList, atI] at mem
  have er := Ixon.MutConst.recr.inj (Option.some.inj mem)
  subst r'
  have ev := Except.ok.inj (actual.symm.trans loaded)
  subst v
  rw [ix] at representation
  have chosen := headerProof
  obtain ⟨nl, ty, ni, minors, rules, parent, _, _, _, _, declared, sum, -⟩ := chosen
  have original := representation
  obtain ⟨_, _, _, motLt, _, _, _, _, _, _, _, _, represented, _⟩ := representation
  have fields := (Value.construct.inj (represented.symm.trans declared)).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨lv, _, params, _, mot, _, _, noK, safe, _⟩ := fields
  have count := congrArg ZMod.val (Value.field.inj mot)
  rw [ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega),
      ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)] at count
  exact ⟨flag_false safe, flag_false noK, count, params.symm, by rw [lv]; exact sum,
    ptr, h, m, x, ci, blobs, sub, read, inside, ⟨hashed, pairs⟩, loaded, original, headerProof, position⟩

/-- The family record is nonempty, covers every slot in order and is
checked as one sibling group at a common parameter and level count. -/
def CheckedRecord (calls : List (Call F)) (block locator : SV) (b a : ByteAddr)
    (endHeap : Heap F) : Prop :=
  ∃ (bytes : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst)
      (clean originals flat own family np bnl off : SV) (start : Heap F) (entries : List SV),
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ 1 < ms.size ∧ ms.size < 2 ^ 32 ∧
    (∀ m ∈ ms.toList, ∃ r, m = .recr r) ∧
    entries.length = ms.size ∧ (∀ (i : Nat) (r : Ixon.Recursor), ms[i]? = some (.recr r) →
      CheckedSibling calls entries endHeap block locator clean originals flat family np bnl off b c ms i r) ∧
    (∃ start₀ after₀, Observed "KernelModeled::reconstruct_flat" [block, off] start₀ flat after₀) ∧
    Counts calls a np bnl off ∧
    Slots clean block locator originals flat own family (.field (ms.size : F)) np bnl off
      family (.field 0) (.field 0) start endHeap ∧
    Generated calls a block flat off entries endHeap

theorem SiblingRows.checked {calls : List (Call F)} {block locator : SV} {b a : ByteAddr}
    {endHeap : Heap F} (h : SiblingRows calls block locator b a endHeap) (unique : ¬ HashConflict calls) :
    CheckedRecord calls block locator b a endHeap := by
  obtain ⟨bytes, c, ms, xs, clean, originals, flat, own, family, np, bnl, off, start, entries,
    hash, owner, decoded, shape, large, small, only, projected, _, size, names, sizeEq, checked, slots⟩ := h
  refine ⟨bytes, c, ms, clean, originals, flat, own, family, np, bnl, off, start, entries,
    hash, owner, decoded, shape, large, small, only, sizeEq, ?_, slots⟩
  intro i r atI
  have inside : i < xs.length := by rw [size]; exact (Array.getElem?_eq_some_iff.mp atI).1
  have entry := List.getElem?_eq_getElem inside
  have mapped : (xs.map Core.ixAddr)[i]? =
      some (Core.projAddr (Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i (.recr r))) := by
    rw [names, List.getElem?_mapIdx, Array.getElem?_toList, atI]
    rfl
  rw [List.getElem?_map, entry] at mapped
  have info : (Ixon.Constant.mk (Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i (.recr r))
      #[] #[] #[] #[]) = projection b i := rfl
  have expected := projected i _ atI
  rw [info] at expected
  have target := Option.some.inj mapped
  unfold Core.projAddr at target
  rw [info] at target
  exact Visit.pinned unique hash owner decoded shape small atI expected target (checked i _ entry)

def CheckedRecords (calls : List (Call F)) (d : Digest) : Prop :=
  CheckedLocators calls d ∧
  (HashConflict calls ∨ ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid after b a, Observed "KernelModeled::family_locator" [block] h locator mid ∧
      AddressRef mid b locator ∧ AddressRef h a block ∧ CheckedRecord calls block locator b a after)

theorem checkedRecords_source : SourceSoundBounded CheckedRecords := by
  intro d value heap calls observed bound
  refine ⟨checkedLocators_source d value heap calls observed bound, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro unique rc block h member
  obtain ⟨_, _, _, _, _, hint, ref, base, rows⟩ :=
    (siblings_source d value heap calls observed bound).2 rc block h member
  exact ⟨_, _, _, _, _, hint, ref, base, rows.checked unique⟩

theorem checkedRecords_circuit : CircuitSound CheckedRecords :=
  circuitSound_of_bounded circuitToSource checkedRecords_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.checkedRecords_circuit [propext, Classical.choice, Quot.sound]
