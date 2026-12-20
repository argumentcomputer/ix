import IxVM_A_Refinement.Ordinary.BlockAddress
import IxVM_A_Refinement.Ordinary.SlotMetadata
import IxVM_A_Refinement.Claim.Walk

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def Inside (calls : List (Call F)) (name : String) (args : List SV) (h : Heap F)
    (r : SV) (m : Heap F) : Prop :=
  ∃ cs, ObsFn Obs.W name args h r m cs ∧ ∀ c ∈ cs, c ∈ calls

def LocalKind (record : SV) : Prop :=
  ∃ p sharing refs us binders,
    record = .construct "Ixon::Constant" "Mk"
      [.construct "Ixon::ConstantInfo" "IPrj" [p], sharing, refs, us, binders] ∨
    record = .construct "Ixon::Constant" "Mk"
      [.construct "Ixon::ConstantInfo" "CPrj" [p], sharing, refs, us, binders]

inductive RefAction (calls : List (Call F)) (rc block a record : SV) (h : Heap F) : Prop where
  | current {owner m n ptr last} (kind : LocalKind record)
      (projection : Observed "KernelModeled::projection_block" [record] h owner m)
      (same : Observed "Bytes::address_eq" [owner, block] m (.field 1) n)
      (loaded : Observed "Ingress::get_ci" [a] n ptr last) :
      RefAction calls rc block a record h
  | earlier {m value n}
      (ext : Heap.Extends h m)
      (covered : Observed "KernelRoles::walk_covered" [rc, a] m value n)
      (yes : value ≠ .field 0) : RefAction calls rc block a record h
  | checked {m n next q r last}
      (ext : Heap.Extends h m)
      (uncovered : Observed "KernelRoles::walk_covered" [rc, a] m (.field 0) n)
      (ctx : Observed "KernelRoles::walk_ctx" [rc, a] n next q)
      (recurse : Inside calls "KernelClaim::run_check_transitive" [next, a] q r last) :
      RefAction calls rc block a record h

def Child (calls : List (Call F)) (rc block a : SV) (h : Heap F) : Prop :=
  ∃ v m record n,
    Inside calls "KernelRoles::assert_ref_allowed" [rc, a] h v m ∧
    Inside calls "Ingress::load_verified_constant" [a] m record n ∧
    RefAction calls rc block a record n

private theorem segment {calls cs : List (Call F)}
    {hit pending a rest rc block refs used i r : SV} {h m : Heap F}
    (sub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : Obs.«KernelModeled::check_family_refs_from».Seg_fokxpuhl
      hit pending a rest rc block refs used i h r m cs) :
    Heap.Extends h m ∧ (hit = .field 1 → Child calls rc block a h) := by
  match ev with
  | .n1_IPrj_n1 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_jekfurcv := proj)
      (ev_evdntviv := eq) (ev_pdwwvmqu := get) (he_tdidpmgr := endHeap)
      (hc_vbttvlrf := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| get.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .current ⟨_, _, _, _, _, .inl rfl⟩ ⟨_, proj⟩ ⟨_, eq⟩ ⟨_, get⟩
  | .n1_IPrj_other_n0 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_jekfurcv := proj)
      (ev_evdntviv := eq) (ev_asuqxcfl := cov) (ev_niyocvrr := ctx)
      (ev_rvyzaitg := recursed) (hc_lzfhsbsa := parts) .. =>
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends.trans <| ctx.heap_extends.trans <| recursed.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .checked (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ ⟨_, ctx⟩
        ⟨_, recursed, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_IPrj_other_other (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_jekfurcv := proj)
      (ev_evdntviv := eq) (ev_asuqxcfl := cov) (hne_isbppksl := nonzero)
      (he_wgnnyyvb := endHeap) (hc_tlpjpvdk := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .earlier (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ nonzero
  | .n1_CPrj_n1 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_ogqbglyq := proj)
      (ev_mlkabjcr := eq) (ev_wrapoprg := get) (he_hysqhcqs := endHeap)
      (hc_tolrqqxc := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| get.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .current ⟨_, _, _, _, _, .inr rfl⟩ ⟨_, proj⟩ ⟨_, eq⟩ ⟨_, get⟩
  | .n1_CPrj_other_n0 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_ogqbglyq := proj)
      (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (ev_qhivnsqn := ctx)
      (ev_bayujvru := recursed) (hc_mdogjxmx := parts) .. =>
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends.trans <| ctx.heap_extends.trans <| recursed.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .checked (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ ⟨_, ctx⟩
        ⟨_, recursed, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_CPrj_other_other (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_ogqbglyq := proj)
      (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (hne_ifuijhli := nonzero)
      (he_qqsilipx := endHeap) (hc_xfveckxt := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      proj.heap_extends.trans <| eq.heap_extends.trans <| cov.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .earlier (proj.heap_extends.trans eq.heap_extends) ⟨_, cov⟩ nonzero
  | .n1_other_other_n0 (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
      (ev_lgopuymf := ctx) (ev_eefiocap := recursed) (hc_ukzoqrpk := parts) .. =>
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      cov.heap_extends.trans <| ctx.heap_extends.trans <| recursed.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .checked (Heap.Extends.refl _) ⟨_, cov⟩ ⟨_, ctx⟩
        ⟨_, recursed, fun cl mem => sub cl (by rw [parts]; simp [mem])⟩
  | .n1_other_other_other (ev_icqlvczq := allowed) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
      (hne_icgudccs := nonzero) (he_rykqoiox := endHeap) (hc_saacnrrk := parts) .. =>
    rw [endHeap]
    have ext := allowed.heap_extends.trans <| load.heap_extends.trans <|
      cov.heap_extends
    refine ⟨ext, fun _ => ⟨_, _, _, _, ⟨_, allowed, ?_⟩, ⟨_, load, ?_⟩, ?_⟩⟩
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact fun cl mem => sub cl (by rw [parts]; simp [mem])
    · exact .earlier (Heap.Extends.refl _) ⟨_, cov⟩ nonzero
  | .other (hne_yeueqpng := miss) (he_eemargwo := endHeap) .. =>
    rw [endHeap]
    exact ⟨Heap.Extends.refl _, fun h => (miss h).elim⟩

open IxVM.Refinement.Core

def Visited (calls : List (Call F)) (rc block : SV) (start : Heap F) (a : _root_.Address) : Prop :=
  ∃ (h : Heap F) (ptr : SV), Heap.Extends start h ∧ BaseSeams.addr h ptr a ∧
    Child calls rc block ptr h

theorem usedRefs {calls : List (Call F)} {rc block : SV} (refs : List _root_.Address) :
    ∀ (i : Nat) {idxs : List Nat} {rp used r : SV} {h m : Heap F} {cs : List (Call F)},
      i + refs.length < 8589934592 →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs rp →
      Claim.RepSortedIdxFrom h idxs i used →
      ObsFn Obs.W "KernelModeled::check_family_refs_from" [rc, block, rp, used, .field (i : F)] h r m cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j, (hj : j < refs.length) → i + j ∈ idxs → Visited calls rc block h refs[j] := by
  induction refs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj; cases hj
  | cons a rest ih =>
    intro i idxs rp used r h m cs size hrefs hused ev sub
    match Obs.«KernelModeled::check_family_refs_from».obs ev with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load hrefs nil
    | .Cons (ld_bolbylmd := cons) (ev_wwwxraaz := pop)
        (sg_opqpxwys := seg) (op_sfthdhtg := inc) (ev_auidqgnf := later) (hc_gtnunfxa := parts) .. =>
      obtain ⟨_, _, he, ha, tail⟩ := Lib.rep_cons_of_load hrefs cons
      injection he with first last
      subst first last
      obtain ⟨rfl, hit, pending⟩ := Claim.sorted_pop_spec idxs (by simp at size; omega) hused pop
      obtain ⟨ext, checked⟩ := segment (calls := calls)
        (fun cl mem => sub cl (by rw [parts]; simp [mem])) seg
      intro j hj usedJ
      cases j with
      | zero => exact ⟨_, _, Heap.Extends.refl _, ha, checked (hit.mpr usedJ)⟩
      | succ j =>
        simp only [evalBinOp, Except.ok.injEq] at inc
        subst inc
        have plus : (i : F) + 1 = ((i + 1 : Nat) : F) := by push_cast; rfl
        rw [plus] at later
        have mem : i + 1 + j ∈ idxs := by rw [show i + 1 + j = i + (j + 1) by omega]; exact usedJ
        obtain ⟨_, _, lifted, rep, path⟩ := ih (i + 1) (by simp at size; omega)
          (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext tail) (pending.mono ext) later
          (fun cl mem => sub cl (by rw [parts]; simp [mem])) j (by simpa using hj) mem
        exact ⟨_, _, ext.trans lifted, rep, path⟩

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.usedRefs [propext, Classical.choice, Quot.sound]
