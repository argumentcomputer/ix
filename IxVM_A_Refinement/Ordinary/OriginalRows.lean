import IxVM_A_Refinement.Ordinary.SlotMetadata
namespace IxVM_A.Ordinary
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (addrTy addrListEnum)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 200000
/-- The number of inductives among a block's members. -/
private def indCount : List Ixon.MutConst → Nat
  | [] => 0
  | .indc _ :: rest => indCount rest + 1
  | .defn _ :: rest => indCount rest
  | .recr _ :: rest => indCount rest

private theorem indCount_le : ∀ l : List Ixon.MutConst, indCount l ≤ l.length
  | [] => Nat.le_refl 0
  | .indc _ :: rest => by
    have := indCount_le rest
    simp only [indCount, List.length_cons]
    omega
  | .defn _ :: rest => by
    have := indCount_le rest
    simp only [indCount, List.length_cons]
    omega
  | .recr _ :: rest => by
    have := indCount_le rest
    simp only [indCount, List.length_cons]
    omega

/-- A member list whose inductive count is its length holds only inductives. -/
private theorem all_ind_of_count :
    ∀ l : List Ixon.MutConst, indCount l = l.length → ∀ m ∈ l, ∃ r, m = .indc r
  | [], _, m, hm => by cases hm
  | .indc r :: rest, h, m, hm => by
    simp only [indCount, List.length_cons, Nat.add_right_cancel_iff] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨r, rfl⟩
    · exact all_ind_of_count rest h m hm'
  | .defn _ :: rest, h, m, hm => by
    have := indCount_le rest
    simp only [indCount, List.length_cons] at h
    exfalso
    omega
  | .recr _ :: rest, h, m, hm => by
    have := indCount_le rest
    simp only [indCount, List.length_cons] at h
    exfalso
    omega

/-- **`KernelModeled::muts_indc_count`** counts the inductives among the members; no
allocation. -/
private theorem muts_indc_count_spec :
    ∀ {ms : List Ixon.MutConst} {x_members r : SourceValue F} {h h' : Heap F}
      {calls : List (Call F)},
      Core.Specs.Callees.MembersRep h ms x_members →
      ObsFn Obs.W "KernelModeled::muts_indc_count" [x_members] h r h' calls →
      r = .field ((indCount ms : Nat) : F) ∧ h' = h := by
  intro ms
  induction ms with
  | nil =>
    intro x_members r h h' calls hms ev
    cases Obs.«KernelModeled::muts_indc_count».obs ev with
    | Nil _ hr hh _ =>
      subst hr hh
      simp [indCount]
    | Cons_Indc _ _ _ _ _ ld12 _ _ _ _ | Cons_other _ _ _ ld12 _ _ _ =>
      obtain ⟨_, _, he, -, -⟩ := Lib.rep_cons_of_load hms ld12
      cases he
  | cons m rest ih =>
    intro x_members r h h' calls hms ev
    cases Obs.«KernelModeled::muts_indc_count».obs ev with
    | Nil ld12 _ _ _ =>
      cases Lib.rep_nil_of_load hms ld12
    | Cons_Indc x_rest w56 x62 m64 cs73 ld12 ev75 hm64 op69 _ =>
      subst hm64
      obtain ⟨z, zs, he, ⟨x, hmc⟩, hzs⟩ := Lib.rep_cons_of_load hms ld12
      injection he with he1 he2
      subst he1 he2
      obtain ⟨rfl, rfl⟩ := ih hzs ev75
      have hr : r = .field (((indCount rest : Nat) : F) + 1) := by
        simp only [evalBinOp, Except.ok.injEq] at op69
        exact op69.symm
      subst hr
      cases m with
      | indc _ =>
        refine ⟨?_, rfl⟩
        show _ = (.field (((indCount rest + 1 : Nat) : F)) : SourceValue F)
        rw [Nat.cast_add, Nat.cast_one]
      | defn _ | recr _ =>
        rw [Core.Specs.Callees.mutCtor] at hmc
        injection hmc with _ hc _
        exact absurd hc (by decide)
    | Cons_other x_m x_rest cs93 ld12 hne86 ev95 _ =>
      obtain ⟨z, zs, he, ⟨x, hmc⟩, hzs⟩ := Lib.rep_cons_of_load hms ld12
      injection he with he1 he2
      subst he1 he2
      obtain ⟨rfl, rfl⟩ := ih hzs ev95
      cases m with
      | indc _ => exact (hne86 [x] rfl hmc).elim
      | defn _ => exact ⟨rfl, rfl⟩
      | recr _ => exact ⟨rfl, rfl⟩

/-- Exact original members and the constructor pass over the addresses
generated from their positions in the authenticated block. -/
def OriginalRows (calls : List (Call F)) (b : ByteAddr) (block : SV) : Prop :=
  ∃ (bytes : ByteArray) (c : Ixon.Constant) (ms : Array Ixon.MutConst) (xs : List ByteAddr)
      (clean originals np bnl output : SV) (start stop : Heap F) (cs : List (Call F)),
    Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = Core.ixAddr b ∧
    Ixon.deConstantExact bytes = .ok c ∧ c.info = .muts ms ∧ 0 < ms.size ∧ ms.size < 2 ^ 39 ∧
    (∀ m ∈ ms.toList, ∃ ind, m = .indc ind) ∧
    (∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i m, #[], #[], #[], #[]⟩)) ∧
    AddressRef start b block ∧
    RepList addrListEnum AddressRef start xs originals ∧ xs.length = ms.size ∧
    xs.map Core.ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (Core.ixAddr b) i m)) ∧
    (∀ cl ∈ cs, cl ∈ calls) ∧
    ObsFn Obs.W "KernelModeled::check_originals" [clean, block, originals, np, bnl, .field 0]
      start output stop cs

theorem originalRows {calls cs : List (Call F)} {block locator rc result : SV}
    {b : ByteAddr} {h h' : Heap F}
    (bound : Bounded calls) (inside : ∀ cl ∈ cs, cl ∈ calls) (represented : AddressRef h b block)
    (run : ObsFn Obs.W "KernelModeled::check_family" [rc, block, locator] h result h' cs) :
    OriginalRows calls b block := by
  match Obs.«KernelModeled::check_family».obs run with
  | .run (m_kfeauwei := m0) (m589 := m1) (m624 := m2) (x_members := members)
      (v588 := size) (cs599 := sizes)
      (ev_spdgszmw := clean) (ev_yqjbwijz := order) (ev_tffdhkaf := load)
      (ev601 := len) (ev634 := count) (heq650 := equal) (ev664 := params)
      (ev_fhwfbkbu := build) (ev_srfmazjk := roles) (ev_khhwlndz := elim)
      (ev_gewhgzoi := first) (hc1474 := children) .. =>
    have addr := Bytes.repAddressRef_heapMono₂ addrTy
      (clean.heap_extends.trans order.heap_extends) represented
    obtain ⟨-, bytes, c, _, hashed, hash, read, -, -, -, -, -, -, rep⟩ :=
      Ingress.load_verified_constant_decode_bounded addr load
    obtain ⟨_, _, _, _, _, ci, info, -⟩ := rep
    have head := (List.cons.inj (Value.construct.inj ci).2.2).1
    rw [← head] at info
    obtain ⟨ms, shape, rows⟩ := Ingress.repConstantInfo_muts_inv info
    have hmem := membersRep_of_repMutConstList rows
    have small : ms.toList.length < 2 ^ 39 :=
      RomBound.bounded_length_lt bound
        (c := ⟨Obs.Names.«Lists::length<Ixon::MutConst>», [members], m0⟩)
        (inside _ (by rw [children]; simp)) (List.Mem.head _) rows
    have len' : ObsFn Obs.W (Instance.mk "Lists::length" [.named "Ixon::MutConst" []]).symbol
        [members] m0 size m1 sizes := by
      rw [Obs.Names.«Lists::length<Ixon::MutConst>».symbol]
      exact len
    have rows' : RepList (Instance.mk "Lists::Node" [.named "Ixon::MutConst" []]).symbol
        Ingress.RepMutConst m0 ms.toList members := by
      rw [Obs.Names.«Lists::Node<Ixon::MutConst>».symbol]
      exact rows
    obtain ⟨length, eq1⟩ := Lib.Lists.length_spec len' rows'
    subst m1
    obtain ⟨cnt, eq2⟩ := muts_indc_count_spec hmem count
    subst m2
    have eq := congrArg ZMod.val (Value.field.inj (cnt.symm.trans (equal.trans length)))
    have lo : indCount ms.toList < 18446744069414584321 := by
      have := indCount_le ms.toList
      omega
    rw [ZMod.val_natCast_of_lt lo, ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)] at eq
    have nonempty : 0 < ms.size := by
      match Obs.«KernelModeled::block_nparams».obs params with
      | .run (ld12 := cell) .. =>
        obtain ⟨_, rest, eq, -, -⟩ := Lib.rep_cons_of_load rows cell
        rw [← Array.length_toList, eq]
        exact Nat.succ_pos _
    have moved := Bytes.repAddressRef_heapMono₂ addrTy (load.heap_extends.trans params.heap_extends) addr
    have later := roles.heap_extends.trans elim.heap_extends
    have facts := repList_heapMono₂ _ (show HeapMono₂ Core.Specs.Callees.MutShape from
      fun _ _ _ _ _ proof => proof) params.heap_extends hmem
    have projected := build_recur_addrs_hashed facts moved build
    obtain ⟨_, xs, xsRep, names⟩ := Ingress.build_recur_addrs_spec facts moved build
    refine ⟨⟨bytes.toArray⟩, c, ms, xs, _, _, _, _, _, _, _, _, Core.hashed_mono ?_ hashed,
      hash, read, shape, nonempty, by simpa using small, all_ind_of_count _ eq,
      fun i m hm => Core.hashed_mono (fun x hx => inside x (by rw [children]; simp [hx]))
        (projected i m (by rwa [Array.getElem?_toList])),
      Bytes.repAddressRef_heapMono₂ addrTy (build.heap_extends.trans later) moved,
      repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) later xsRep,
      by simpa using congrArg List.length names, names, ?_, first⟩
    all_goals exact fun cl hc => inside cl (by rw [children]; simp [hc])

end IxVM_A.Ordinary
