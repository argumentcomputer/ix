import IxVM_A_Refinement.Ordinary.OriginalRows
import IxVM_A_Refinement.Ordinary.OriginalVisits

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 100000

private theorem same_bytes {calls : List (Call F)} (ok : ¬ HashConflict calls)
    {x y : ByteArray} (hx : Hashed calls x) (hy : Hashed calls y)
    (same : _root_.Address.blake3Pure x = _root_.Address.blake3Pure y) : x = y :=
  Classical.byContradiction fun ne => ok ⟨x,y,hx,hy,ne,same⟩

private def member (b : ByteAddr) (i : Nat) : Ixon.Constant :=
  ⟨.iPrj ⟨i.toUInt64, Core.ixAddr b⟩, #[], #[], #[], #[]⟩

private theorem member_wf (b : ByteAddr) (i : Nat) : (member b i).wireWF := by
  exact ⟨b.size_toArray, by change 0 < UInt64.size; decide, by simp [member], by change 0 < UInt64.size; decide,
    by simp [member], by change 0 < UInt64.size; decide, by simp [member], Ixon.bindersWireWF_empty⟩

private theorem flag_false {b : Bool} (eq : Ingress.repBoolField b = .field 0) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd (Aiur.Value.field.inj eq) one_ne_zero

def CheckedOriginal (calls : List (Call F)) (b : ByteAddr) (rc block np nl : SV)
    (c : Ixon.Constant) (ms : Array Ixon.MutConst) (i : Nat) (ind : Ixon.Inductive) : Prop :=
  ind.isUnsafe = false ∧ np = .field (ind.params.toNat : F) ∧ nl = .field (ind.lvls.toNat : F) ∧
  ind.lvls.toNat < 4294967296 ∧ ind.params.toNat < 72057594037927936 ∧
  ind.indices.toNat < 72057594037927936 ∧ ind.ctors.size < 72057594037927936 ∧
  ∃ m ty n teleStart teleEnd blobs start stop output ctors,
    Ingress.HashedPairs calls blobs ∧
    Ingress.RawConvExpr c.refs.toList (Ingress.blockRecurAddrs (Core.ixAddr b) ms.toList)
      c.univs.toList c.sharing.toList blobs m 4294967295 ind.typ ty ∧
    evalBinOp .add np (.field (ind.indices.toNat : F)) = .ok n ∧ Heap.Extends m teleStart ∧
    Observed "KernelCheck::former_is_tele" [ty, n] teleStart (.field 1) teleEnd ∧
    (∃ post out, Observed "KernelCheck::validate_expr_well_scoped" [ty, .field 0, nl] teleEnd out post ∧
      (⟨"KernelCheck::validate_expr_well_scoped", [ty, .field 0, nl], teleEnd⟩ : Call F) ∈ calls) ∧
    AddressRef start b block ∧ (∀ cl ∈ ctors, cl ∈ calls) ∧
    ObsFn Obs.W "KernelCheck::check_modeled_ctors"
      [rc, np, .field (ind.indices.toNat : F), .field (ind.ctors.size : F), nl, block,
        .field (i : F), .field 0, .field 0] start output stop ctors

theorem OriginalVisit.pinned {calls : List (Call F)} {block rc np nl : SV}
    {b a : ByteAddr} {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {i : Nat} {ind : Ixon.Inductive} (unique : ¬ HashConflict calls)
    (hash : Hashed calls bytes) (owner : _root_.Address.blake3Pure bytes = Core.ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2^39) (atI : ms[i]? = some (.indc ind))
    (expected : Hashed calls (Ixon.serConstant (member b i)))
    (address : Core.ixAddr a = _root_.Address.blake3Pure (Ixon.serConstant (member b i)))
    (visit : OriginalVisit calls b rc block np nl i a) :
    CheckedOriginal calls b rc block np nl c ms i ind := by
  obtain ⟨ptr, h, m, x, data, recAddr, blobs, sub, ty, ni, nc, ownerPtr, start, stop, output,
    ctors, n, teleStart, teleEnd, _, read, inside, hashed, loc, parse, blobsHashed, raw, loaded, add, ext, tele,
    validate, base, child, constructors⟩ := visit
  have same := same_bytes unique (Core.hashed_mono inside hashed) expected (loc.trans address)
  subst data
  have recEq := Except.ok.inj (parse.symm.trans
    (Ixon.Verify.deConstantExact_serConstant _ (member_wf b i)))
  subst recAddr
  simp only [Ingress.GetCIRawResult, member] at raw
  obtain ⟨-, payload, c', ms', ind', v, inCall, key, decode, _, info, mem, actual, representation⟩ := raw
  have sameBlock := same_bytes unique (Core.hashed_mono inside inCall) hash (key.trans owner.symm)
  subst payload
  have ec := Except.ok.inj (decode.symm.trans decoded)
  subst c'
  have em := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms'
  have lt := (Array.getElem?_eq_some_iff.mp atI).1
  have ix : i.toUInt64.toNat = i := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [ix, Array.getElem?_toList, atI] at mem
  have er := Ixon.MutConst.indc.inj (Option.some.inj mem)
  subst ind'
  have ev := Except.ok.inj (actual.symm.trans loaded)
  subst v
  rw [ix] at representation
  obtain ⟨hl, hp, hi, hc, _, tyPtr, _, _, _, _, shapeV, term⟩ := representation
  have fields := (Value.construct.inj shapeV).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨lv, sameType, params, sameNi, sameNc, safe, _⟩ := fields
  subst tyPtr ni nc
  exact ⟨flag_false safe.symm, params, lv, hl, hp, hi, hc, _, _, _, _, _, _, _, _, _, _,
    blobsHashed, term, add, ext, tele, validate, base, child, constructors⟩

def CheckedOriginals (calls : List (Call F)) (b : ByteAddr) (block : SV) : Prop :=
  ∃ (bytes : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (clean np nl : SV),
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ 0 < ms.size ∧ ms.size < 2 ^ 39 ∧
    (∀ m ∈ ms.toList, ∃ ind, m = .indc ind) ∧
    ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (.indc ind) →
      CheckedOriginal calls b clean block np nl c ms i ind

theorem OriginalRows.checked {calls : List (Call F)} {block : SV} {b : ByteAddr}
    (bound : Bounded calls) (h : OriginalRows calls b block) (unique : ¬ HashConflict calls) :
    CheckedOriginals calls b block := by
  obtain ⟨bytes, c, ms, xs, clean, originals, np, nl, output, start, stop, cs,
    hash, owner, decoded, shape, nonempty, small, only, projected, base, rep, size, names, inside, run⟩ := h
  have visits := originalVisits bound xs 0 base rep inside (by simpa using run)
  refine ⟨bytes, c, ms, clean, np, nl, hash, owner, decoded, shape, nonempty, small, only, ?_⟩
  intro i ind atI
  have lt : i < xs.length := by rw [size]; exact (Array.getElem?_eq_some_iff.mp atI).1
  have entry := List.getElem?_eq_getElem lt
  have mapped : (xs.map Core.ixAddr)[i]? =
      some (Core.projAddr (Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i (.indc ind))) := by
    rw [names, List.getElem?_mapIdx, Array.getElem?_toList, atI]
    rfl
  rw [List.getElem?_map, entry] at mapped
  have info : (Ixon.Constant.mk (Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i (.indc ind))
      #[] #[] #[] #[]) = member b i := rfl
  have expected := projected i _ atI
  rw [info] at expected
  have target := Option.some.inj mapped
  unfold Core.projAddr at target
  rw [info] at target
  have visit := visits i _ entry
  rw [Nat.zero_add] at visit
  exact OriginalVisit.pinned unique hash owner decoded shape small atI expected target visit

def CheckedBlocks (calls : List (Call F)) (d : Digest) : Prop :=
  CheckedRecords calls d ∧
  (HashConflict calls ∨ ∀ rc block h b, AddressRef h b block →
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    CheckedOriginals calls b block)

theorem checkedBlocks_source : SourceSoundBounded CheckedBlocks := by
  intro d value heap calls observed bound
  refine ⟨checkedRecords_source d value heap calls observed bound, ?_⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro unique rc block h b base memberCall
  obtain ⟨out, after, cs, run, sub⟩ := observed.call_observed memberCall
  change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, block] h out after cs at run
  match Obs.«KernelModeled::check_modeled_block».obs run with
  | .run (ev_wnggyske := hint) (ev55 := check) (hc80 := parts) .. =>
    exact OriginalRows.checked bound (originalRows bound
      (fun cl hc => sub cl (by rw [parts]; simp [hc]))
      (Aiur.Library.Bytes.repAddressRef_heapMono₂ Core.addrTy hint.heap_extends base) check) unique

theorem checkedBlocks_circuit : CircuitSound CheckedBlocks :=
  circuitSound_of_bounded circuitToSource checkedBlocks_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.checkedBlocks_circuit [propext, Classical.choice, Quot.sound]
