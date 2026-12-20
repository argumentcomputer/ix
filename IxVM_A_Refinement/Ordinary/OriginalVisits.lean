import IxVM_A_Refinement.Ordinary.SlotMetadata

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (addrTy addrListEnum)

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 100000

/-- The actual original member and all of its constructors are checked
in the same role context, at the same family key and slot. -/
def OriginalVisit (calls : List (Call F)) (b : ByteAddr) (rc block np nl : SV)
    (i : Nat) (a : ByteAddr) : Prop :=
  ∃ ptr h m x bytes c blobs sub ty ni nc owner start stop output ctors n teleStart teleEnd,
    AddressRef h a ptr ∧
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m sub ∧
    (∀ cl ∈ sub, cl ∈ calls) ∧
    Hashed sub bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr a ∧
    Ixon.deConstantExact bytes = .ok c ∧
    Ingress.HashedPairs calls blobs ∧
    Ingress.GetCIRawResult sub blobs m (Core.ixAddr a) c x ∧
    loadValue m x = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, np, ni, nc, .field 0, owner, .field (i : F)]) ∧
    evalBinOp .add np ni = .ok n ∧ Heap.Extends m teleStart ∧
    Observed "KernelCheck::former_is_tele" [ty, n] teleStart (.field 1) teleEnd ∧
    (∃ post out, Observed "KernelCheck::validate_expr_well_scoped" [ty, .field 0, nl] teleEnd out post ∧
      (⟨"KernelCheck::validate_expr_well_scoped", [ty, .field 0, nl], teleEnd⟩ : Call F) ∈ calls) ∧
    AddressRef start b block ∧ (∀ cl ∈ ctors, cl ∈ calls) ∧
    ObsFn Obs.W "KernelCheck::check_modeled_ctors"
      [rc, np, ni, nc, nl, block, .field (i : F), .field 0, .field 0] start output stop ctors

private theorem extended {h m : Heap F} {x : SV} (eq : m = h ++ [x]) : Heap.Extends h m := by
  rw [eq]
  exact Heap.Extends.snoc _ _

theorem originalVisits {calls : List (Call F)} {b : ByteAddr} {rc block np nl : SV}
    (bound : Bounded calls) :
    ∀ (xs : List ByteAddr) (k : Nat) {todo result : SV} {h h' : Heap F} {cs : List (Call F)},
      AddressRef h b block → RepList addrListEnum AddressRef h xs todo →
      (∀ cl ∈ cs, cl ∈ calls) →
      ObsFn Obs.W "KernelModeled::check_originals"
        [rc, block, todo, np, nl, .field (k : F)] h result h' cs →
      ∀ i a, xs[i]? = some a → OriginalVisit calls b rc block np nl (k + i) a := by
  intro xs
  induction xs with
  | nil =>
    intro k _ _ _ _ _ _ _ _ _ i a hi
    cases hi
  | cons a rest ih =>
    intro k todo result h h' cs base represented inside seen
    match Obs.«KernelModeled::check_originals».obs seen with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load represented nil
    | .Cons (cs_dhuytgng := loads) (m_dbsvohic := pre) (m_apwxjsvh := post)
        (ld_bolbylmd := cons) (ev_fnvkiccg := load) (ld_gyhswifc := held)
        (heq_pdkjesxg := safe) (ev_rvcqomfz := owner) (heq_cqbgafzc := slot)
        (heq_rgvolmzh := levels) (heq_tlokrjpg := params) (op_njpnhfii := add)
        (ev_fbxzdwvt := former) (heq_crulmnjb := good)
        (ev_kzyivdxy := scopeCheck) (ev_jcxcojvb := safety) (hm_qxedgbhr := nil)
        (ev_asbdmulf := typed) (hm_iqzrxzhm := push) (hm_swlyrxuf := empty)
        (ev_qmjzqkug := avoids) (ev_ysquujws := ctors) (sg_vbxpmimf := branch)
        (op_htzqleeg := increment) (ev_faltyxdt := later) (hc_gtnunfxa := children) .. =>
      obtain ⟨_, _, same, addr, tail⟩ := Lib.rep_cons_of_load represented cons
      injection same with he ht
      subst he ht
      have ext := load.heap_extends.trans <| owner.heap_extends.trans <| former.heap_extends.trans <|
        scopeCheck.heap_extends.trans <| safety.heap_extends.trans <| (extended nil).trans <|
        typed.heap_extends.trans <| (extended empty).trans <| (extended push).trans avoids.heap_extends
      intro i v atI
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
        subst v
        have sub : ∀ cl ∈ loads, cl ∈ calls :=
          fun cl hm => inside cl (by rw [children]; simp [hm])
        obtain ⟨_, _, _, _, hash, eq, decode, _, _, hashed, raw⟩ :=
          Ingress.get_ci_spec (RomBound.bounded_mono bound sub) addr load
        rw [Nat.add_zero]
        rw [levels, params, safe, slot] at held
        rw [good] at former
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, addr, load, sub,
          hash, eq, decode, Ingress.HashedPairs.sub sub hashed, raw, held, add, owner.heap_extends, ⟨_, former⟩,
          ⟨_, _, ⟨_, scopeCheck⟩, inside _ (by rw [children]; simp)⟩,
          Bytes.repAddressRef_heapMono₂ addrTy ext base,
          fun cl hm => inside cl (by rw [children]; simp [hm]), ctors⟩
      | succ i =>
        have extra : Heap.Extends pre post := by
          match branch with
          | .n0 (ev_ygsjtnpe := eligible) (he_qllqglyh := eq) .. =>
            rw [eq]
            exact eligible.heap_extends
          | .other (ev_ygsjtnpe := eligible) (ev_pqtrfmfj := ctor) (hm_tddqkgta := nil)
              (ev_mvvqyiar := peel) (hm_egumkyxv := store) (ev_liybnola := lvls)
              (ev_iltcicfd := app) (ev_araovobk := lift) (hm_mpxjauon := cons)
              (ev_usrarglk := fields) .. =>
            exact eligible.heap_extends.trans <| ctor.heap_extends.trans <| (extended nil).trans <|
              peel.heap_extends.trans <| lvls.heap_extends.trans <| (extended store).trans <|
              app.heap_extends.trans <| lift.heap_extends.trans <| (extended cons).trans fields.heap_extends
        have next := ext.trans (ctors.heap_extends.trans extra)
        simp only [evalBinOp, Except.ok.injEq] at increment
        rw [← increment, ← Nat.cast_one (R := F), ← Nat.cast_add] at later
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ih (k + 1) (Bytes.repAddressRef_heapMono₂ addrTy next base)
          (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) next tail)
          (fun cl hm => inside cl (by rw [children]; simp [hm])) later i v (by simpa using atI)

end IxVM_A.Ordinary
