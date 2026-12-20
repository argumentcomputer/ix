import IxVM_A_Refinement.Ordinary.Pointer
import IxVM_A_Refinement.Ingress.Ingress
import IxVM_A_Refinement.Core.RomBound
import IxVM_A_Refinement.Lib.Lists

namespace IxVM_A.Ordinary
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (addrTy addrListEnum)
abbrev ByteAddr := Aiur.Library.Bytes.Address
abbrev AddressRef := Aiur.Library.Bytes.RepAddressRef (F := F) addrTy

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 200000
/-- A member represented in full is represented by kind. -/
theorem mutShape_of_repMutConst {h : Heap F} {m : Ixon.MutConst} {v : SourceValue F}
    (hr : Ingress.RepMutConst h m v) : Core.Specs.Callees.MutShape h m v := by
  cases m with
  | defn d => obtain ⟨dv, hv, _⟩ := hr; exact ⟨dv, hv⟩
  | indc i => obtain ⟨iv, hv, _⟩ := hr; exact ⟨iv, hv⟩
  | recr r => obtain ⟨rv, hv, _⟩ := hr; exact ⟨rv, hv⟩

/-- A block's members represented in full are represented by kind. -/
theorem membersRep_of_repMutConstList {h : Heap F} {xs : List Ixon.MutConst} {p : SourceValue F}
    (hrep : RepList Obs.Names.«Lists::Node<Ixon::MutConst>» Ingress.RepMutConst h xs p) :
    Core.Specs.Callees.MembersRep h xs p := by
  induction hrep with
  | nil cell => exact .nil cell
  | cons cell rh _ ih => exact .cons cell (mutShape_of_repMutConst rh) ih
/-- The number of recursors among a block's members. -/
private def recrCount : List Ixon.MutConst → Nat
  | [] => 0
  | .recr _ :: rest => recrCount rest + 1
  | .defn _ :: rest => recrCount rest
  | .indc _ :: rest => recrCount rest

private theorem recrCount_le : ∀ l : List Ixon.MutConst, recrCount l ≤ l.length
  | [] => Nat.le_refl 0
  | .recr _ :: rest => by
    have := recrCount_le rest
    simp only [recrCount, List.length_cons]
    omega
  | .defn _ :: rest => by
    have := recrCount_le rest
    simp only [recrCount, List.length_cons]
    omega
  | .indc _ :: rest => by
    have := recrCount_le rest
    simp only [recrCount, List.length_cons]
    omega

/-- A member list whose recursor count is its length holds only recursors. -/
private theorem all_recr_of_count :
    ∀ l : List Ixon.MutConst, recrCount l = l.length → ∀ m ∈ l, ∃ r, m = .recr r
  | [], _, m, hm => by cases hm
  | .recr r :: rest, h, m, hm => by
    simp only [recrCount, List.length_cons, Nat.add_right_cancel_iff] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨r, rfl⟩
    · exact all_recr_of_count rest h m hm'
  | .defn _ :: rest, h, m, hm => by
    have := recrCount_le rest
    simp only [recrCount, List.length_cons] at h
    exfalso
    omega
  | .indc _ :: rest, h, m, hm => by
    have := recrCount_le rest
    simp only [recrCount, List.length_cons] at h
    exfalso
    omega

/-- **`KernelModeled::muts_recr_count`** counts the recursors among the members; no
allocation. -/
private theorem muts_recr_count_spec :
    ∀ {ms : List Ixon.MutConst} {x_members r : SourceValue F} {h h' : Heap F}
      {calls : List (Call F)},
      Core.Specs.Callees.MembersRep h ms x_members →
      ObsFn Obs.W "KernelModeled::muts_recr_count" [x_members] h r h' calls →
      r = .field ((recrCount ms : Nat) : F) ∧ h' = h := by
  intro ms
  induction ms with
  | nil =>
    intro x_members r h h' calls hms ev
    cases Obs.«KernelModeled::muts_recr_count».obs ev with
    | Nil _ hr hh _ =>
      subst hr hh
      simp [recrCount]
    | Cons_Recr _ _ _ _ _ ld12 _ _ _ _ | Cons_other _ _ _ ld12 _ _ _ =>
      obtain ⟨_, _, he, -, -⟩ := Lib.rep_cons_of_load hms ld12
      cases he
  | cons m rest ih =>
    intro x_members r h h' calls hms ev
    cases Obs.«KernelModeled::muts_recr_count».obs ev with
    | Nil ld12 _ _ _ =>
      cases Lib.rep_nil_of_load hms ld12
    | Cons_Recr x_rest w56 x62 m64 cs73 ld12 ev75 hm64 op69 _ =>
      subst hm64
      obtain ⟨z, zs, he, ⟨x, hmc⟩, hzs⟩ := Lib.rep_cons_of_load hms ld12
      injection he with he1 he2
      subst he1 he2
      obtain ⟨rfl, rfl⟩ := ih hzs ev75
      have hr : r = .field (((recrCount rest : Nat) : F) + 1) := by
        simp only [evalBinOp, Except.ok.injEq] at op69
        exact op69.symm
      subst hr
      cases m with
      | recr _ =>
        refine ⟨?_, rfl⟩
        show _ = (.field (((recrCount rest + 1 : Nat) : F)) : SourceValue F)
        rw [Nat.cast_add, Nat.cast_one]
      | defn _ | indc _ =>
        rw [Core.Specs.Callees.mutCtor] at hmc
        injection hmc with _ hc _
        exact absurd hc (by decide)
    | Cons_other x_m x_rest cs93 ld12 hne86 ev95 _ =>
      obtain ⟨z, zs, he, ⟨x, hmc⟩, hzs⟩ := Lib.rep_cons_of_load hms ld12
      injection he with he1 he2
      subst he1 he2
      obtain ⟨rfl, rfl⟩ := ih hzs ev95
      cases m with
      | recr _ => exact (hne86 [x] rfl hmc).elim
      | defn _ => exact ⟨rfl, rfl⟩
      | indc _ => exact ⟨rfl, rfl⟩

/-- A field cast of a number at most `2^56` reads back. -/
private theorem val_cast_le_u56 {n : Nat} (h : n ≤ 72057594037927936) : ZMod.val (n : F) = n :=
  ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)

/-- MembersRep is read off the shapes of the members, which no heap change affects. -/
private theorem mutShape_mono : HeapMono₂ Core.Specs.Callees.MutShape :=
  fun _ _ _ _ _ rep => rep

/-- **`Ingress::build_recur_addrs_walk` hashes the projection record of every member it
walks.** -/
private theorem build_recur_addrs_walk_hashed {ms : List Ixon.MutConst} {b : Bytes.Address} :
    ∀ (cur : List Ixon.MutConst) {k : Nat} {x_all x_blk x_cur r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      k ≤ 72057594037927936 →
      Core.Specs.Callees.MembersRep h ms x_all →
      Bytes.RepAddressRef Core.addrTy h b x_blk →
      Core.Specs.Callees.MembersRep h cur x_cur →
      (∀ j m', cur[j]? = some m' → ms[k + j]? = some m') →
      ObsFn Obs.W "Ingress::build_recur_addrs_walk" [x_all, x_blk, x_cur, .field (k : F)]
        h r h' cs →
      ∀ j m', cur[j]? = some m' → Hashed cs (Ixon.serConstant
        ⟨Core.Specs.Callees.memberProjInfo (Core.ixAddr b) (k + j) m', #[], #[], #[], #[]⟩) := by
  intro cur
  induction cur with
  | nil =>
    intro k x_all x_blk x_cur r h h' cs _ _ _ _ _ _ j m' hj
    simp at hj
  | cons m rest ih =>
    intro k x_all x_blk x_cur r h h' cs hk hms hb hcur hsuf ev
    rcases Obs.«Ingress::build_recur_addrs_walk».obs ev with
      ⟨ld12, _, _, _⟩ |
      ⟨w36, x_rest, v55, v56, m58, cs66, m94, cs102, v108,
        ld12, he51, hm50, ev68, op143, ev104, hc145⟩
    · cases Lib.rep_nil_of_load hcur ld12
    · obtain ⟨m', rest', he, _, hrest⟩ := Lib.rep_cons_of_load hcur ld12
      injection he with hm_eq hrest_eq
      subst m' rest'
      obtain ⟨ext1, hk_lt, _, mc, a₀, hget_mc, -, -, hhash⟩ :=
        Ingress.projection_addr_hashed_spec hms hb ev68
      rw [val_cast_le_u56 hk] at hk_lt hget_mc hhash
      have hmc_eq : mc = m := by
        have h0 := hsuf 0 m rfl
        rw [Nat.add_zero, hget_mc] at h0
        exact Option.some.inj h0
      subst mc
      simp only [evalBinOp, Except.ok.injEq] at op143
      have hv108 : v108 = .field (((k + 1 : Nat) : F)) := by
        rw [← op143]; push_cast; rfl
      rw [hv108] at ev104
      have htl := ih (by omega) (hms.mono mutShape_mono ext1)
        (Bytes.repAddressRef_heapMono₂ Core.addrTy ext1 hb)
        (hrest.mono mutShape_mono ext1)
        (fun j m' hj => by
          have hstep := hsuf (j + 1) m' hj
          have hadd : k + 1 + j = k + (j + 1) := by omega
          rwa [hadd])
        ev104
      intro j m' hj
      cases j with
      | zero =>
        obtain rfl : m = m' := by simpa using hj
        exact Core.hashed_mono (fun cl hcl => by rw [hc145]; simp [hcl]) hhash
      | succ j =>
        have h1 := htl j m' (by simpa using hj)
        rw [show k + 1 + j = k + (j + 1) by omega] at h1
        exact Core.hashed_mono (fun cl hcl => by rw [hc145]; simp [hcl]) h1

/-- **`Ingress::build_recur_addrs` hashes the projection record of every member of the
block.** -/
theorem build_recur_addrs_hashed {ms : List Ixon.MutConst} {b : Bytes.Address}
    {x_members x_block r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hms : Core.Specs.Callees.MembersRep h ms x_members)
    (hb : Bytes.RepAddressRef Core.addrTy h b x_block)
    (ev : ObsFn Obs.W "Ingress::build_recur_addrs" [x_members, x_block] h r h' cs) :
    ∀ i m, ms[i]? = some m → Hashed cs (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i m, #[], #[], #[], #[]⟩) := by
  obtain ⟨cs4, ev6, hc38⟩ := Obs.«Ingress::build_recur_addrs».obs ev
  have ev6' : ObsFn Obs.W "Ingress::build_recur_addrs_walk"
      [x_members, x_block, x_members, .field ((0 : Nat) : F)] h r h' cs4 := by
    simpa using ev6
  intro i m hm
  have h1 := build_recur_addrs_walk_hashed ms (k := 0) (Nat.zero_le _) hms hb hms
    (fun j m' hj => by simpa using hj) ev6' i m hm
  rw [Nat.zero_add] at h1
  exact Core.hashed_mono (fun cl hcl => by rw [hc38]; simp [hcl]) h1

/-- The actual ordinary record selected by the address-only reverse
lookup. Every address is the authenticated projection of the member
at that ordinal in the physically decoded array. -/
def Rows (calls : List (Call F)) (b : ByteAddr) (after : Heap F) (value : SV) : Prop :=
  (RepList addrListEnum AddressRef after [b] value) ∨
  ∃ (bytes : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (xs : List ByteAddr),
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ ms.size < 2 ^ 39 ∧
    (∀ m ∈ ms.toList, ∃ r, m = .recr r) ∧
    (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i m, #[], #[], #[], #[]⟩)) ∧
    RepList addrListEnum AddressRef after xs value ∧ xs.length = ms.size ∧
    xs.map Core.ixAddr = ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i m)

theorem checkedRows {calls cs : List (Call F)} {b : ByteAddr} {addr value : SV} {h h' : Heap F}
    (bound : Bounded calls) (inside : ∀ cl ∈ cs, cl ∈ calls) (represented : AddressRef h b addr)
    (run : ObsFn Obs.W "KernelModeled::family_recs" [addr] h value h' cs) :
    Rows calls b h' value := by
  match Obs.«KernelModeled::family_recs».obs run with
  | .Recr (m2 := m2) (ev14 := load) (he183 := ptr) (hm182 := store) (hm205 := nil) .. =>
    subst store ptr nil
    left
    have ext := load.heap_extends.trans (Heap.Extends.snoc m2
      (.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Nil" []))
    exact Lib.rep_store_cons (Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy)
      (Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy ext represented) (Lib.rep_store_nil m2)
  | .Muts (m2 := m2) (cs12 := cs12) (x_members := members) (v101 := size)
      (m103 := m103) (m123 := m123) (cs131 := cs131) (ev14 := load)
      (ev113 := count) (ev133 := len) (heq142 := equal) (ev148 := build) (hc165 := children) .. =>
    obtain ⟨-, bytes, c, _, hashed, hash, read, -, -, -, -, -, -, rep⟩ :=
      Ingress.load_verified_constant_decode_bounded represented load
    obtain ⟨_, _, _, _, _, ci, info, -⟩ := rep
    have head := (List.cons.inj (Value.construct.inj ci).2.2).1
    rw [← head] at info
    obtain ⟨ms, shape, rows⟩ := Ingress.repConstantInfo_muts_inv info
    have hmem := membersRep_of_repMutConstList rows
    have small : ms.toList.length < 2 ^ 39 :=
      RomBound.bounded_length_lt bound
        (c := ⟨"KernelModeled::muts_recr_count", [members], m2⟩)
        (inside _ (by rw [children]; simp)) (List.Mem.head _) rows
    obtain ⟨cnt, same⟩ := muts_recr_count_spec hmem count
    subst m103
    have len' : ObsFn Obs.W (Instance.mk "Lists::length" [.named "Ixon::MutConst" []]).symbol
        [members] m2 size m123 cs131 := by
      rw [Obs.Names.«Lists::length<Ixon::MutConst>».symbol]
      exact len
    have rows' : RepList (Instance.mk "Lists::Node" [.named "Ixon::MutConst" []]).symbol
        Ingress.RepMutConst m2 ms.toList members := by
      rw [Obs.Names.«Lists::Node<Ixon::MutConst>».symbol]
      exact rows
    obtain ⟨length, _⟩ := Lib.Lists.length_spec len' rows'
    subst m123
    have eq := congrArg ZMod.val (Value.field.inj (cnt.symm.trans (equal.trans length)))
    have lo : recrCount ms.toList < 18446744069414584321 := by
      have := recrCount_le ms.toList
      omega
    rw [ZMod.val_natCast_of_lt lo, ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)] at eq
    have projections := build_recur_addrs_hashed hmem
      (Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy load.heap_extends represented) build
    obtain ⟨_, xs, xsRep, names⟩ := Ingress.build_recur_addrs_spec hmem
      (Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy load.heap_extends represented) build
    obtain ⟨cl, hit, key, input, arity, stream⟩ := hashed
    exact .inr ⟨_, _, _, _, ⟨_, inside cl (by rw [children]; simp [hit]), key, input, arity, stream⟩,
      hash, read, shape, by simpa using small, all_recr_of_count _ eq,
      fun i m hm => Core.hashed_mono (fun x hx => inside x (by rw [children]; simp [hx]))
        (projections i m (by rwa [Array.getElem?_toList])), xsRep,
      by simpa using congrArg List.length names, names⟩

end IxVM_A.Ordinary
