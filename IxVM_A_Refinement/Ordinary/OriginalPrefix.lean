import IxVM_A_Refinement.Ordinary.Growth
import IxVM_A_Refinement.Ordinary.RecordPins

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W ixAddr kexprListEnum addrTy)

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000

/-- A non-auxiliary class, with the ordinary inductive projection
for exactly the slot in the primary block. -/
def OriginalAt (calls : List (Call F)) (b : ByteAddr) (h : Heap F) (i : Nat) (entry : SV) : Prop :=
  ∃ p params us a,
    entry = .tuple [p, .field 0, params, us] ∧ AddressRef h a p ∧
    ixAddr a = Core.iprjAddr (ixAddr b) i ∧
    Hashed calls (Ixon.serConstant ⟨.iPrj ⟨i.toUInt64, ixAddr b⟩, #[], #[], #[], #[]⟩)

theorem OriginalAt.mono {calls : List (Call F)} {b : ByteAddr} {h h' : Heap F} {i : Nat} {entry : SV}
    (ext : Heap.Extends h h') (original : OriginalAt calls b h i entry) :
    OriginalAt calls b h' i entry := by
  obtain ⟨p, params, us, a, shape, rep, digest, hash⟩ := original
  exact ⟨p, params, us, a, shape, Bytes.repAddressRef_heapMono₂ addrTy ext rep, digest, hash⟩

private theorem originalsWalk {calls : List (Call F)} {b : ByteAddr} {ms : Array Ixon.MutConst}
    (small : ms.size < 2 ^ 39) (only : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind) :
    ∀ (cur : List Ixon.MutConst) (pos : Nat)
      {all members block off result : SV} {h h' : Heap F} {cs : List (Call F)},
      (∀ cl ∈ cs, cl ∈ calls) → pos + cur.length = ms.size →
      (∀ i m, cur[i]? = some m → ms[pos + i]? = some m) →
      Core.Specs.Callees.MembersRep h ms.toList all →
      Core.Specs.Callees.MembersRep h cur members →
      AddressRef h b block →
      ObsFn W "KernelCheck::flat_originals_walk" [all, members, block, off, .field (pos : F)] h result h' cs →
      ∃ xs : List SV, FlatValues h' xs result ∧ xs.length = cur.length ∧
        ∀ i entry, xs[i]? = some entry → OriginalAt calls b h' (pos + i) entry := by
  intro cur
  induction cur with
  | nil =>
    intro pos all members block off result h h' cs _ _ _ _ represented _ ev
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil (he24 := hr) (hm23 := hm) .. =>
      cases hr
      cases hm
      exact ⟨[], Lib.rep_store_nil h, rfl, by simp⟩
    | .Cons_Indc (ld12 := ld) .. | .Cons_other (ld12 := ld) .. =>
      obtain ⟨_, _, bad, _⟩ := Lib.rep_cons_of_load represented ld
      cases bad
  | cons m rest ih =>
    intro pos all members block off result h h' cs sub size put whole represented base ev
    have slot : ms[pos]? = some m := by simpa using put 0 m rfl
    obtain ⟨ind, rfl⟩ := only m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot))
    have next : ∀ i v, rest[i]? = some v → ms[(pos + 1) + i]? = some v := by
      intro i v atI
      have mem := put (i + 1) v (by simpa using atI)
      rwa [show pos + (i + 1) = (pos + 1) + i by omega] at mem
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases Lib.rep_nil_of_load represented ld
    | .Cons_other (ld12 := ld) (hne375 := ne) .. =>
      obtain ⟨_, _, eq, head, _⟩ := Lib.rep_cons_of_load represented ld
      injection eq with front _
      subst front
      obtain ⟨_, shape⟩ := head
      exact (ne _ rfl shape).elim
    | .Cons_Indc (v68 := ptr) (m107 := m2) (m214 := m3) (v222 := us) (m223 := m4) (m315 := m6)
        (ld12 := cell) (ev81 := project) (ev122 := lookup) (sg221 := branch)
        (ev235 := levels) (he263 := output) (hm262 := last) (hm303 := empty)
        (op372 := inc) (ev325 := recurse) (hc374 := children) .. =>
      cases output
      cases last
      cases empty
      obtain ⟨_, _, eq, _, repTail⟩ := Lib.rep_cons_of_load represented cell
      injection eq with _ back
      subst back
      obtain ⟨ext, _, _, mc, a, mem, repA, address, hashed⟩ :=
        Ingress.projection_addr_hashed_spec whole base project
      have lt := (Array.getElem?_eq_some_iff.mp slot).1
      have val := Ingress.val_cast_u56_ing (by omega : pos < 72057594037927936)
      rw [val] at mem address hashed
      rw [Array.getElem?_toList, slot] at mem
      have same := Option.some.inj mem
      subst mc
      have sameHeap : m3 = m2 := by
        cases branch with
        | Induct _ _ _ _ _ _ _ _ _ _ hh _ | other _ _ hh _ => exact hh
      subst m3
      have nilExt : Heap.Extends m4 (m4 ++ [.construct kexprListEnum "Nil" []]) :=
        Heap.Extends.snoc _ _
      have forward := lookup.heap_extends.trans (levels.heap_extends.trans nilExt)
      have beginNext := ext.trans forward
      obtain rfl := binop_add_one_nat inc
      obtain ⟨xs, rep, len, each⟩ := ih (pos + 1)
        (fun cl hit => sub cl (by rw [children]; simp [hit])) (by simp at size; omega) next
        (repList_heapMono₂ _ (fun _ _ _ _ _ hp => hp) beginNext whole)
        (repList_heapMono₂ _ (fun _ _ _ _ _ hp => hp) beginNext repTail)
        (Bytes.repAddressRef_heapMono₂ addrTy beginNext base) recurse
      let item : SV := .tuple [ptr, .field 0, .ptr (.enum kexprListEnum) m4.length, us]
      refine ⟨item :: xs, Lib.rep_store_cons exactValueMono rfl rep, by simp [len], ?_⟩
      intro i entry atI
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at atI
        subst entry
        rw [Nat.add_zero]
        exact ⟨_, _, _, a, rfl, Bytes.repAddressRef_heapMono₂ addrTy
          (forward.trans (recurse.heap_extends.trans (Heap.Extends.snoc _ _))) repA,
          address, Core.hashed_mono (fun cl hit => sub cl (by rw [children]; simp [hit])) hashed⟩
      | succ i =>
        rw [show pos + (i + 1) = pos + 1 + i by omega]
        exact OriginalAt.mono (Heap.Extends.snoc _ _) (each i entry (by simpa using atI))

private theorem loadedMembers {calls cs : List (Call F)} {b : ByteAddr} {block val : SV}
    {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {h h' : Heap F}
    (unique : ¬ HashConflict calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (inside : ∀ cl ∈ cs, cl ∈ calls) (base : AddressRef h b block)
    (load : ObsFn W "Ingress::load_verified_constant" [block] h val h' cs) :
    ∃ members w1 w2 w3 w4,
      val = .construct "Ixon::Constant" "Mk"
        [.construct "Ixon::ConstantInfo" "Muts" [members], w1, w2, w3, w4] ∧
      Core.Specs.Callees.MembersRep h' ms.toList members := by
  obtain ⟨_, bs, actual, hash, loc, decode, _, _, _, _, _, _, rep⟩ :=
    Ingress.load_verified_constant_decode base load
  have eq : (⟨bs.toArray⟩ : ByteArray) = bytes := Classical.byContradiction fun ne =>
    unique ⟨_, _, Core.hashed_mono inside hash, hashed, ne, loc.trans key.symm⟩
  rw [eq] at decode
  have ec := Except.ok.inj (decode.symm.trans read)
  subst actual
  obtain ⟨iv, sh, rf, un, bd, rfl, hinfo⟩ := rep.toConstShapeRep
  rw [shape] at hinfo
  obtain ⟨xm, rfl, hms⟩ := hinfo
  exact ⟨xm, sh, rf, un, bd, rfl, hms⟩

private theorem buildOriginals {calls cs : List (Call F)} {b : ByteAddr} {block off output : SV}
    {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {h h' : Heap F}
    (unique : ¬ HashConflict calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2 ^ 39) (only : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (inside : ∀ cl ∈ cs, cl ∈ calls) (base : AddressRef h b block)
    (build : ObsFn W "KernelCheck::build_flat_originals" [block, off] h output h' cs) :
    ∃ xs : List SV, FlatValues h' xs output ∧ xs.length = ms.size ∧
      ∀ (i : Nat) (entry : SV), xs[i]? = some entry → OriginalAt calls b h' i entry := by
  match Obs.«KernelCheck::build_flat_originals».obs build with
  | .Muts (cs92 := seen) (ev14 := load) (ev94 := walk) (hc134 := children) .. =>
    obtain ⟨_, _, _, _, _, same, represented⟩ := loadedMembers unique hashed key read shape
      (fun cl hit => inside cl (by rw [children]; simp [hit])) base load
    injection same with _ _ fields
    injection fields with head _
    injection head with _ _ first
    injection first with eq
    subst eq
    obtain ⟨xs, rep, len, each⟩ := originalsWalk small only ms.toList 0
      (fun cl (hit : cl ∈ seen) => inside cl (by rw [children]; simp [hit])) (by simp)
      (fun i m hit => by simpa using hit) represented represented
      (Bytes.repAddressRef_heapMono₂ addrTy load.heap_extends base) (by simpa using walk)
    exact ⟨xs, rep, len.trans Array.length_toList, by simpa only [Nat.zero_add] using each⟩
  | .other_Induct (ev14 := load) (hne135 := ne) (hc332 := children) ..
  | .other_other (ev14 := load) (hne135 := ne) (hc345 := children) .. =>
    obtain ⟨members, _, _, _, _, same, _⟩ := loadedMembers unique hashed key read shape
      (fun cl hit => inside cl (by rw [children]; simp [hit])) base load
    injection same with _ _ fields
    injection fields with head _
    exact (ne [members] rfl head).elim

def OriginalPrefix (calls : List (Call F)) (b : ByteAddr) (h : Heap F) (size : Nat)
    (entries : List SV) : Prop :=
  ∃ originals auxiliaries, entries = originals ++ auxiliaries ∧ originals.length = size ∧
    (∀ (i : Nat) (entry : SV), originals[i]? = some entry → OriginalAt calls b h i entry) ∧
    ∀ y ∈ auxiliaries, Auxiliary y

theorem generatedPrefix {calls cs : List (Call F)} {b : ByteAddr} {block off output : SV}
    {bytes : ByteArray} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {h h' : Heap F}
    (unique : ¬ HashConflict calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2 ^ 39) (only : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (inside : ∀ cl ∈ cs, cl ∈ calls) (base : AddressRef h b block)
    (build : ObsFn W "KernelModeled::reconstruct_flat" [block, off] h output h' cs) :
    ∃ entries, FlatValues h' entries output ∧ OriginalPrefix calls b h' ms.size entries := by
  match Obs.«KernelModeled::reconstruct_flat».obs build with
  | .run (ev_nqkjgfrd := seed) (ev_spcuvnac := walk) (hc_sgljalbe := children) .. =>
    obtain ⟨xs, rep, len, each⟩ := buildOriginals unique hashed key read shape small only
      (fun cl hit => inside cl (by rw [children]; simp [hit])) base seed
    obtain ⟨aux, later, terms⟩ := nestedGrowth walk xs rep
    exact ⟨_, terms, xs, aux, rfl, len,
      fun i entry atI => OriginalAt.mono walk.heap_extends (each i entry atI), later⟩

end IxVM_A.Ordinary
