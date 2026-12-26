import IxVM_A_Refinement.Binding.FamilyReconCanon
import IxVM_A_Refinement.Binding.StoreLevelsBasis
import IxVM_A_Refinement.Binding.ObservedRun
import IxVM_A_Refinement.Assembly.ProjSafe
import IxVM_A.Obs.KernelCheck
import IxVM_A.Obs.KernelModeled

/-! # Level-parameter well-scopedness and inductive parameter coherence over checked units

This module discharges `UnitLevelsAndParamsOk` (and hence `StoreLevelsOk` and `StoreIndParamsOk`)
for every safe record checked by `CheckedLimAt`, `MemberCheckedLimAt`, `UnitCheckedAt`, or
`KernelModeled::check_family` (`check_recs` / `check_rules` / `check_iota_rule`), via
`Assembly.validate_expr_well_scoped_spec` and inductive parameter coherence from
`check_inductive_shape_ctors`, `check_modeled_ctors`, `check_block_peer_param_agreement`, and
`block_nparams`. -/

namespace IxVM.Refinement.Binding.FamilyRecon

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement.Core (W KExpr KLevel KKey kciEnum krrEnum krrListEnum addrTy addrListEnum
  ixAddr)
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat
open IxVM_A (F)

set_option maxHeartbeats 2400000
set_option maxRecDepth 200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem mem_of_eq {α : Type*} {x : α} {l₁ l₂ : List α} (heq : l₁ = l₂) (h : x ∈ l₂) :
    x ∈ l₁ :=
  heq ▸ h

local syntax "call_mem" : tactic
local macro_rules
  | `(tactic| call_mem) =>
    `(tactic| repeat first
      | assumption
      | exact List.mem_cons_self
      | exact List.mem_append_left _ (by assumption)
      | exact List.mem_append_left _ List.mem_cons_self
      | apply List.mem_cons_of_mem
      | apply List.mem_append_right)

/-! ## Part 2: Discharging `UnitLevelsAndParamsOk` from circuit observations -/

private theorem record_eq_of_hashed_l {calls cs : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hsub : ∀ cl ∈ cs, cl ∈ calls)
    {a : _root_.Address} {c c' : Ixon.Constant} {bytes : ByteArray}
    (hrec : recordOf E₀ a = some c) (hh : Hashed cs bytes)
    (ha : IxVM.V05.blake3 bytes = a) (hde : IxVM.V05.Ixon.deConstantExact bytes = .ok c') :
    c' = c := by
  rw [hS.recordOf_eq_recordAt] at hrec
  exact hS.record_eq hrec (Core.hashed_mono hsub hh) ha hde

private theorem validate_reader_levels {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E_b : Ixon.Env} {src : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
    {recurAddrs : List _root_.Address} {blobs : List (_root_.Address × ByteArray)}
    {nlvls : Nat} {e : Ixon.Expr} {kp r : SourceValue F} {h₀ h h' : Heap F}
    {cs : List (Call F)}
    (hbd : Bounded calls) (hnl : nlvls < 4294967296)
    (raw : Ingress.RawConvExpr src.refs.toList recurAddrs src.univs.toList src.sharing.toList blobs
      h₀ 4294967295 e kp)
    (hext : Heap.Extends h₀ h)
    (ev : ObsFn W "KernelCheck::validate_expr_well_scoped"
      [kp, .field 0, .field (nlvls : F)] h r h' cs)
    (hcall : (⟨"KernelCheck::validate_expr_well_scoped",
      [kp, .field 0, .field (nlvls : F)], h⟩ : Call F) ∈ calls) :
    ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) src id self).read e = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range nlvls) = true := by
  intro E_rd hread
  exact (Assembly.validate_expr_well_scoped_spec hbd hnl raw hext hread ev hcall).2.2

/-- **`CheckedLimAt` on a standalone `.defn` with `d.kind = .defn`** validates `d.value` (at any
blob store `E_b`). -/
theorem checkedLimAt_defnVal_levelsOk_blob {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {a : _root_.Address} {lim : Option Nat}
    {c : Ixon.Constant} {d : Ixon.Definition}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hrec : recordOf E₀ a = some c) (hci : c.info = .defn d) (hdk : d.kind = .defn)
    (hchk : Claim.CheckedLimAt calls bAddr t a lim) :
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) c id (soloSelf t a)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
  obtain ⟨h_pre, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk,
    -, -, ⟨ab, rab, hab⟩, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hchk
  subst hab
  obtain ⟨-, rawBytes, c', blobs, hh, ha, hde, -, -, -, hrawRes⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd hsub_ld) rab ev_ld
  have hc_eq : c' = c := record_eq_of_hashed_l hS hsub_ld hrec hh ha hde
  subst hc_eq
  simp only [Ingress.GetCIRawResult, hci] at hrawRes
  obtain ⟨v', hld', hnl, tyPtr, valPtr, hint, rfl, -, raw_val⟩ := hrawRes
  rw [hld'] at hld; injection hld with hv; subst hv
  simp only [Ingress.defnValShape, hdk] at ev_chk
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Defn (ev14 := ev14) (ev311 := ev311) (ev348 := ev348) (hv269 := hv) (hc520 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with _ hl; injection hl with h3 _
    subst h1 h3
    exact ⟨hnl, validate_reader_levels hbd hnl raw_val
      (ev14.heap_extends.trans ev311.heap_extends) ev348 (hsub_chk _ (by rw [hc]; simp))⟩
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [kciEnum] at hv
  | .Thm (hne521 := hne) .. | .Opaque (hne521 := hne) .. | .Quot (hne521 := hne) ..
  | .Induct_n0 (hne521 := hne) .. | .Induct_other_n0 (hne521 := hne) ..
  | .Induct_other_other (hne521 := hne) ..
  | .Ctor_n0_n0 (hne521 := hne) .. | .Ctor_n0_other (hne521 := hne) ..
  | .Ctor_other_n0 (hne521 := hne) .. | .Ctor_other_other (hne521 := hne) ..
  | .Rec_n0 (hne521 := hne) .. | .Rec_other (hne521 := hne) .. =>
    exact (hne _ rfl rfl).elim

/-- **`CheckedLimAt` on a standalone `.defn` with `d.kind = .defn`** validates `d.value`. -/
theorem checkedLimAt_defnVal_levelsOk {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {a : _root_.Address} {lim : Option Nat}
    {c : Ixon.Constant} {d : Ixon.Definition}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hrec : recordOf E₀ a = some c) (hci : c.info = .defn d) (hdk : d.kind = .defn)
    (hchk : Claim.CheckedLimAt calls bAddr t a lim) :
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true :=
  checkedLimAt_defnVal_levelsOk_blob hS hbd hrec hci hdk hchk

/-- Unpacks `MemberCheckedLimAt` on member `k` of a block `b` into the raw loaded constant of its
projection record together with the observed `KernelCheck::check_const` call. -/
private theorem memberChecked_unpack {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {m : Ixon.MutConst} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some m)
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    k < 72057594037927936 ∧
    ∃ (m_chk h'_chk : Heap F) (rc ap ptr v r_chk : SourceValue F)
      (cs_load cs_chk : List (Call F)) (ba : Bytes.Address)
      (blobs : List (_root_.Address × ByteArray)),
      ixAddr ba = Core.projAddr (Core.Specs.Callees.memberProjInfo b k m) ∧
      Hashed calls (Ixon.serConstant
        ⟨Core.Specs.Callees.memberProjInfo b k m, #[], #[], #[], #[]⟩) ∧
      Bytes.RepAddressRef addrTy m_chk ba ap ∧
      loadValue m_chk ptr = .ok v ∧
      Ingress.GetCIRawResult cs_load blobs m_chk (ixAddr ba)
        ⟨Core.Specs.Callees.memberProjInfo b k m, #[], #[], #[], #[]⟩ ptr ∧
      (∀ cl ∈ cs_load, cl ∈ calls) ∧
      ObsFn W "KernelCheck::check_const" [rc, v, ap] m_chk r_chk h'_chk cs_chk ∧
      (∀ cl ∈ cs_chk, cl ∈ calls) := by
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_rep, ⟨bb, rbb, hbb⟩, ev_pa, -, hsub_pa,
    -, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hmc
  subst hbb
  obtain ⟨-, -, -, mc', ba, hget', rba, hba_eq, hh_proj⟩ :=
    Ingress.projection_addr_hashed_spec hmem_rep rbb ev_pa
  obtain ⟨iv, hiv⟩ : ∃ iv, ((k : F)).val = iv := ⟨_, rfl⟩
  rw [hiv] at hget' hba_eq hh_proj
  obtain ⟨raw, cp, hsz, hh_h, hba_h, hx_h, -, hhead⟩ := Claim.get_ci_head rba ev_ld
  have hX : IxVM.V05.blake3 (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) iv mc', #[], #[], #[], #[]⟩) =
      ixAddr ba := hba_eq.symm
  have hraw : raw = Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) iv mc', #[], #[], #[], #[]⟩ :=
    hS.hashed_inj (Core.hashed_mono hsub_ld hh_h) (Core.hashed_mono hsub_pa hh_proj)
      (hba_h.trans hX.symm)
  have hwf : IxVM.V05.Ixon.Constant.wireWF (⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) iv mc', #[], #[], #[], #[]⟩ :
      Ixon.Constant) := by
    cases mc' with
    | defn _ => exact Ingress.projConstant_wireWF_dPrj iv.toUInt64 bb
    | indc _ => exact Ingress.projConstant_wireWF_iPrj iv.toUInt64 bb
    | recr _ => exact Ingress.projConstant_wireWF_rPrj iv.toUInt64 bb
  rw [hraw, IxVM.V05.Ixon.deConstantExact_serConstant _ hwf] at hx_h
  injection hx_h with hcp; subst hcp
  have hblock : ∃ cb' ms', Claim.BlockLoad cs_load (ixAddr bb) cb' ms' := by
    cases mc' with
    | defn _ => obtain ⟨cb', ms', _, hbl, _⟩ := hhead.dPrj _ _ rfl; exact ⟨cb', ms', hbl⟩
    | indc _ => obtain ⟨cb', ms', _, hbl, _⟩ := hhead.iPrj _ _ rfl; exact ⟨cb', ms', hbl⟩
    | recr _ => obtain ⟨cb', ms', _, hbl, _⟩ := hhead.rPrj _ _ rfl; exact ⟨cb', ms', hbl⟩
  obtain ⟨cb', ms', hbl⟩ := hblock
  have hres := ((hbl.mono hsub_ld).record hS hcb).2
  have hsize := Claim.muts_size_le hms
  have hk_lt : k < ms.size := (Array.getElem?_eq_some_iff.mp hk).1
  have hk56 : k < 72057594037927936 := by omega
  have hiv' : iv = k := hiv.symm.trans (Ingress.val_cast_u56_ing hk56)
  subst hiv'
  have hmc_eq : mc' = m := by
    rw [Array.getElem?_toList] at hget'
    exact Option.some.inj (hget'.symm.trans hk)
  subst hmc_eq
  obtain ⟨ext_ld, rawBytes, c_ld, blobs, hh_ld, ha_ld, hde_ld, -, -, -, hrawRes⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd hsub_ld) rba ev_ld
  have hbytes_eq : rawBytes = raw :=
    hS.hashed_inj (Core.hashed_mono hsub_ld hh_ld) (Core.hashed_mono hsub_ld hh_h)
      (ha_ld.trans hba_h.symm)
  rw [hbytes_eq, hraw, IxVM.V05.Ixon.deConstantExact_serConstant _ hwf] at hde_ld
  injection hde_ld with hc_ld; subst hc_ld
  exact ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba, blobs,
    hba_eq, Core.hashed_mono hsub_pa hh_proj,
    Bytes.repAddressRef_heapMono₂ addrTy ext_ld rba, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩

/-- **`MemberCheckedLimAt` on a definition member `ms[k] = .defn d` with `d.kind = .defn`**
validates `d.value`. -/
theorem memberCheckedLimAt_defnVal_levelsOk_blob {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {d : Ixon.Definition} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.defn d)) (hdk : d.kind = .defn)
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
  obtain ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba, blobs,
    -, -, -, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩ :=
    memberChecked_unpack hS hbd hcb hms hk hmc
  simp only [Ingress.GetCIRawResult, Core.Specs.Callees.memberProjInfo] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', d', v', hhB, haB, hdeB, -, hms', hd', hld', hnl, tyPtr, valPtr,
    hint, hv', -, raw_val⟩ := hrawRes
  have hcb_eq : cb' = cb := record_eq_of_hashed_l hS hsub_ld hcb hhB haB hdeB
  subst hcb_eq
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst hms_eq
  have hidx_eq : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hidx_eq, Array.getElem?_toList, hk] at hd'
  injection hd' with hd_mc; injection hd_mc with hd_eq; subst hd_eq
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq; subst hv'
  simp only [Ingress.defnValShape, hdk] at ev_chk
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Defn (ev14 := ev14) (ev311 := ev311) (ev348 := ev348) (hv269 := hv) (hc520 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with _ hl; injection hl with h3 _
    subst h1 h3
    exact ⟨hnl, validate_reader_levels hbd hnl raw_val
      (ev14.heap_extends.trans ev311.heap_extends) ev348 (hsub_chk _ (by rw [hc]; simp))⟩
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [kciEnum] at hv
  | .Thm (hne521 := hne) .. | .Opaque (hne521 := hne) .. | .Quot (hne521 := hne) ..
  | .Induct_n0 (hne521 := hne) .. | .Induct_other_n0 (hne521 := hne) ..
  | .Induct_other_other (hne521 := hne) ..
  | .Ctor_n0_n0 (hne521 := hne) .. | .Ctor_n0_other (hne521 := hne) ..
  | .Ctor_other_n0 (hne521 := hne) .. | .Ctor_other_other (hne521 := hne) ..
  | .Rec_n0 (hne521 := hne) .. | .Rec_other (hne521 := hne) .. =>
    exact (hne _ rfl rfl).elim

theorem memberCheckedLimAt_defnVal_levelsOk {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {d : Ixon.Definition} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.defn d)) (hdk : d.kind = .defn)
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t b ms)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true :=
  memberCheckedLimAt_defnVal_levelsOk_blob hS hbd hcb hms hk hdk hmc

/-! ### Constructor loops (`check_inductive_shape_ctors`, `check_modeled_ctors`) -/

private theorem check_inductive_shape_ctors_levelsOk {calls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {ba : Bytes.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xty xni xlv xuns xblk : SourceValue F}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ (ixAddr ba) = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (hnp56 : ind.params.toNat < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        Bytes.RepAddressRef addrTy h ba xblk →
        ObsFn W "KernelCheck::check_inductive_shape_ctors"
          [xrc, xty, .field (ind.params.toNat : F), xni, .field (ind.ctors.size : F),
            .field (ind.lvls.toNat : F), xblk, .field (k : F), xlv, xuns, .field (c : F)]
          h r h' cs →
        ∀ j ct, c ≤ j → ind.ctors[j]? = some ct →
          ct.lvls.toNat < 4294967296 ∧
          (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
              (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
          ct.params = ind.params := by
  intro rem
  induction rem with
  | zero =>
    intro c hc _ _ _ _ _ _ _ j ct hcj hj
    have := (Array.getElem?_eq_some_iff.mp hj).1; omega
  | succ rem ih =>
    intro c hc r h h' cs hsub rba ev
    match Obs.«KernelCheck::check_inductive_shape_ctors».obs ev with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (m34 := m1) (p41 := p1) (cs47 := cs1) (x_c_nlvls := xcnl) (x_cty := xcty)
        (x_c_np := xcnp) (m144 := m2) (cs152 := cs2) (m319 := m3) (cs329 := cs3)
        (m387 := m3a) (m356 := m4) (m400 := m4a) (m430 := m4b) (m476 := m5)
        (m546 := m5a) (m592 := m5b) (m716 := m6) (m725 := m7) (cs765 := cs_rec) (v778 := vc1)
        (ev49 := evc) (ld43 := ldc) (ev154 := evaeq) (heq261 := hnl_eq) (heq289 := hnp_eq)
        (ev331 := evval) (hm395 := hm3a) (ev368 := evs) (ev412 := evsaf) (ev442 := evpa)
        (ev488 := evret) (ev558 := evfu) (ev604 := evpf) (sg723 := sg1) (ev737 := evprj)
        (op862 := op1) (ev767 := evrec) (hc864 := hcs) .. =>
      have sub1 : ∀ cl ∈ cs1, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem))
      obtain ⟨ext1, -, -, blkBytes, cb', ms', ind', ct', blobs, v', hhB, haB, hdeB, -, hms',
        hind', hct', -, hld', hraw_ct⟩ :=
        Ingress.get_ci_cprj_spec (RomBound.bounded_mono hbd sub1) rba evc
      have hcb_eq : cb' = cb := record_eq_of_hashed_l hS sub1 hcb hhB haB hdeB
      subst cb'
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst ms'
      rw [Ingress.val_cast_u56_ing hk56, Array.getElem?_toList, hk] at hind'
      injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
      rw [Ingress.val_cast_u56_ing (by omega : c < 72057594037927936), Array.getElem?_toList] at hct'
      rw [hld'] at ldc; injection ldc with hv_eq
      obtain ⟨hcnl32, -, hcnp56, -, -, ctyPtr, _, _, -, -, hshape, raw_cty⟩ := hraw_ct
      rw [hshape] at hv_eq
      injection hv_eq with _ _ hl
      injection hl with h1 hl; injection hl with h2 hl; injection hl with _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with h6 _
      subst h1 h2 h6
      have hnl_nat : ct'.lvls.toNat = ind.lvls.toNat :=
        Ingress.natCast_inj_56 (by omega) (by omega) (Value.field.inj hnl_eq)
      have hnp_nat : ct'.params.toNat = ind.params.toNat :=
        Ingress.natCast_inj_56 hcnp56 hnp56 (Value.field.inj hnp_eq)
      have hnp_u64 : ct'.params = ind.params := by
        calc ct'.params = ct'.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
          _ = ind.params.toNat.toUInt64 := by rw [hnp_nat]
          _ = ind.params := UInt64.ofNat_toNat
      have hval_c : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
          (blockSelf t (ixAddr ba) ms)).read ct'.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct'.lvls.toNat) = true := by
        rw [hnl_nat]
        exact validate_reader_levels hbd hnl32 raw_cty evaeq.heap_extends evval
          (hsub _ (mem_of_eq hcs (by call_mem)))
      obtain rfl := binop_add_one_nat op1
      have ext_sg : Heap.Extends m5b m6 := by
        cases sg1 with
        | n0 _ _ evp _ => exact evp.heap_extends
        | other _ _ hh _ => rw [hh]
      have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
      have ext07 : Heap.Extends h m7 :=
        ext1.trans (evaeq.heap_extends.trans (evval.heap_extends.trans (ext3a.trans
          (evs.heap_extends.trans (evsaf.heap_extends.trans (evpa.heap_extends.trans
            (evret.heap_extends.trans (evfu.heap_extends.trans (evpf.heap_extends.trans
              (ext_sg.trans evprj.heap_extends))))))))))
      intro j ct hcj hj
      by_cases hjc : j = c
      · subst hjc
        have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hj)
        subst hct_eq
        exact ⟨hcnl32, hval_c, hnp_u64⟩
      · exact ih (c + 1) (by omega) (fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem)))
          (Bytes.repAddressRef_heapMono₂ addrTy ext07 rba) evrec j ct (by omega) hj

private theorem check_modeled_ctors_levelsOk {calls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {ba : Bytes.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xni xuns xblk : SourceValue F}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ (ixAddr ba) = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (hnp56 : ind.params.toNat < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        Bytes.RepAddressRef addrTy h ba xblk →
        ObsFn W "KernelCheck::check_modeled_ctors"
          [xrc, .field (ind.params.toNat : F), xni, .field (ind.ctors.size : F),
            .field (ind.lvls.toNat : F), xblk, .field (k : F), xuns, .field (c : F)]
          h r h' cs →
        ∀ j ct, c ≤ j → ind.ctors[j]? = some ct →
          ct.lvls.toNat < 4294967296 ∧
          (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
              (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
          ct.params = ind.params := by
  intro rem
  induction rem with
  | zero =>
    intro c hc _ _ _ _ _ _ _ j ct hcj hj
    have := (Array.getElem?_eq_some_iff.mp hj).1; omega
  | succ rem ih =>
    intro c hc r h h' cs hsub rba ev
    match Obs.«KernelCheck::check_modeled_ctors».obs ev with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (m34 := m1) (p41 := p1) (cs47 := cs1) (x_c_nlvls := xcnl) (x_cty := xcty)
        (x_c_np := xcnp) (m144 := m2) (m319 := m3) (m387 := m3a) (m356 := m4) (m400 := m4a)
        (m430 := m4b) (m500 := m5) (m551 := m6) (v599 := vc1)
        (ev49 := evc) (ld43 := ldc) (ev154 := evaeq) (heq261 := hnl_eq) (heq289 := hnp_eq)
        (ev331 := evval) (hm395 := hm3a) (ev368 := evs) (ev412 := evsaf) (ev442 := evret)
        (ev512 := evprj) (ev561 := evri) (op669 := op1) (ev590 := evrec) (hc671 := hcs) .. =>
      have sub1 : ∀ cl ∈ cs1, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem))
      obtain ⟨ext1, -, -, blkBytes, cb', ms', ind', ct', blobs, v', hhB, haB, hdeB, -, hms',
        hind', hct', -, hld', hraw_ct⟩ :=
        Ingress.get_ci_cprj_spec (RomBound.bounded_mono hbd sub1) rba evc
      have hcb_eq : cb' = cb := record_eq_of_hashed_l hS sub1 hcb hhB haB hdeB
      subst cb'
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst ms'
      rw [Ingress.val_cast_u56_ing hk56, Array.getElem?_toList, hk] at hind'
      injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
      rw [Ingress.val_cast_u56_ing (by omega : c < 72057594037927936), Array.getElem?_toList] at hct'
      rw [hld'] at ldc; injection ldc with hv_eq
      obtain ⟨hcnl32, -, hcnp56, -, -, ctyPtr, _, _, -, -, hshape, raw_cty⟩ := hraw_ct
      rw [hshape] at hv_eq
      injection hv_eq with _ _ hl
      injection hl with h1 hl; injection hl with h2 hl; injection hl with _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with h6 _
      subst h1 h2 h6
      have hnl_nat : ct'.lvls.toNat = ind.lvls.toNat :=
        Ingress.natCast_inj_56 (by omega) (by omega) (Value.field.inj hnl_eq)
      have hnp_nat : ct'.params.toNat = ind.params.toNat :=
        Ingress.natCast_inj_56 hcnp56 hnp56 (Value.field.inj hnp_eq)
      have hnp_u64 : ct'.params = ind.params := by
        calc ct'.params = ct'.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
          _ = ind.params.toNat.toUInt64 := by rw [hnp_nat]
          _ = ind.params := UInt64.ofNat_toNat
      have hval_c : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
          (blockSelf t (ixAddr ba) ms)).read ct'.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct'.lvls.toNat) = true := by
        rw [hnl_nat]
        exact validate_reader_levels hbd hnl32 raw_cty evaeq.heap_extends evval
          (hsub _ (mem_of_eq hcs (by call_mem)))
      obtain rfl := binop_add_one_nat op1
      have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
      have ext06 : Heap.Extends h m6 :=
        ext1.trans (evaeq.heap_extends.trans (evval.heap_extends.trans (ext3a.trans
          (evs.heap_extends.trans (evsaf.heap_extends.trans (evret.heap_extends.trans
            (evprj.heap_extends.trans evri.heap_extends)))))))
      intro j ct hcj hj
      by_cases hjc : j = c
      · subst hjc
        have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hj)
        subst hct_eq
        exact ⟨hcnl32, hval_c, hnp_u64⟩
      · exact ih (c + 1) (by omega) (fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem)))
          (Bytes.repAddressRef_heapMono₂ addrTy ext06 rba) evrec j ct (by omega) hj

/-! ### Mutual block peer parameter agreement (`block_nparams`, `check_block_peer_param_agreement`) -/

private theorem nparams_agree_spec {np : Nat} (hnp56 : np < 72057594037927936) :
    ∀ (rest : List Ixon.MutConst) {xm : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      RepList Ingress.mutConstListEnum Ingress.RepMutConst h rest xm →
      ObsFn W "KernelModeled::nparams_agree" [xm, .field (np : F)] h (.field 1) h' cs →
      ∀ ind, .indc ind ∈ rest → ind.params.toNat = np := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ hm; cases hm
  | cons m rest ih =>
    intro xm h h' cs hrep ev
    match Obs.«KernelModeled::nparams_agree».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hrep ld
    | .Cons_Indc_other (he175 := hr) .. | .Cons_other (he183 := hr) .. =>
      exact absurd (Value.field.inj hr) (by decide)
    | .Cons_Indc_n0 (x_rest := xrest) (x_params := xp) (x121 := xf) (m123 := m1)
        (ld12 := ld) (ev134 := evu) (op128 := opsub) (ev153 := evrec) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      cases m with
      | indc ind0 =>
        obtain ⟨iv, hmv, typPtr, ctorsPtr, hiv, -, -⟩ := hm'
        injection hmv with _ _ hml; injection hml with hmv'; subst hmv'
        injection hiv with _ _ hil
        injection hil with _ hil; injection hil with _ hil; injection hil with hxp _
        subst hxp
        obtain ⟨hnp0_56, rfl, hm1⟩ := Ingress.u64ToField_refines ind0.params.toNat_lt evu.erase
        subst hm1
        have hEq0 : ind0.params.toNat = np := binop_sub_eq_zero_nat (by omega) (by omega) opsub
        have htail := ih hrest evrec
        intro ind hmem
        rcases List.mem_cons.mp hmem with hhead | hmem
        · injection hhead with hi; subst hi; exact hEq0
        · exact htail ind hmem
      | defn d => obtain ⟨_, hmv, -⟩ := hm'; simp at hmv
      | recr r => obtain ⟨_, hmv, -⟩ := hm'; simp at hmv

/-- **`KernelModeled::block_nparams`** proves all inductive members of the block share their
parameter count (and returns it). -/
theorem block_nparams_spec {ms : List Ixon.MutConst} {xm r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hrep : RepList Ingress.mutConstListEnum Ingress.RepMutConst h ms xm)
    (ev : ObsFn W "KernelModeled::block_nparams" [xm] h r h' cs) :
    ∃ np : Nat, np < 72057594037927936 ∧ r = .field (np : F) ∧
      ∀ ind, .indc ind ∈ ms → ind.params.toNat = np := by
  match Obs.«KernelModeled::block_nparams».obs ev with
  | .run (x_rest := xrest) (x_params := xp) (v102 := xf) (m103 := m1)
      (ld12 := ld) (ev115 := evu) (ev148 := evag) (heq171 := heq1) (he173 := hr) .. =>
    subst hr heq1
    obtain ⟨m0, rest, rfl, hm0, hrest⟩ := Core.RepList.cons_of_load hrep ld
    cases m0 with
    | indc ind0 =>
      obtain ⟨iv, hmv, typPtr, ctorsPtr, hiv, -, -⟩ := hm0
      injection hmv with _ _ hml; injection hml with hmv'; subst hmv'
      injection hiv with _ _ hil
      injection hil with _ hil; injection hil with _ hil; injection hil with hxp _
      subst hxp
      obtain ⟨hnp0_56, rfl, hm1⟩ := Ingress.u64ToField_refines ind0.params.toNat_lt evu.erase
      subst hm1
      have htail := nparams_agree_spec hnp0_56 rest hrest evag
      refine ⟨ind0.params.toNat, hnp0_56, rfl, fun ind hmem => ?_⟩
      rcases List.mem_cons.mp hmem with hhead | hmem
      · injection hhead with hi; subst hi; rfl
      · exact htail ind hmem
    | defn d => obtain ⟨_, hmv, -⟩ := hm0; simp at hmv
    | recr r => obtain ⟨_, hmv, -⟩ := hm0; simp at hmv

private theorem peer_agree_walk_spec {calls : List (Call F)} {E₀ : Ixon.Env}
    {ba : Bytes.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {selfIdx selfNp : Nat} {xrc xsty xsni xblk : SourceValue F}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ (ixAddr ba) = some cb) (hms : cb.info = .muts ms)
    (hselfIdx56 : selfIdx < 72057594037927936) (hselfNp56 : selfNp < 72057594037927936)
    (hselfAt : ∀ ind, ms[selfIdx]? = some (.indc ind) → ind.params.toNat = selfNp)
    (hms56 : ms.size < 72057594037927936) :
    ∀ (rest : List Ixon.MutConst) (pos : Nat),
      pos + rest.length = ms.size →
      (∀ i m, rest[i]? = some m → ms[pos + i]? = some m) →
      ∀ {xm r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        RepList Ingress.mutConstListEnum Ingress.RepMutConst h rest xm →
        Bytes.RepAddressRef addrTy h ba xblk →
        ObsFn W "KernelCheck::peer_agree_walk"
          [xrc, xm, xsty, .field (selfNp : F), xsni, .field (selfIdx : F), .field (pos : F), xblk]
          h r h' cs →
        ∀ (i : Nat) (ind : Ixon.Inductive), rest[i]? = some (.indc ind) → ind.params.toNat = selfNp := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ i ind hi; simp at hi
  | cons m rest ih =>
    intro pos hlen hidx xm r h h' cs hsub hrep rba ev
    have hpos_at : ms[pos]? = some m := by simpa using hidx 0 m rfl
    have hpos56 : pos < 72057594037927936 := by simp only [List.length_cons] at hlen; omega
    have hidx' : ∀ i m', rest[i]? = some m' → ms[(pos + 1) + i]? = some m' := fun i m' hi => by
      have h1 := hidx (i + 1) m' (by simpa using hi)
      rwa [show pos + (i + 1) = (pos + 1) + i by omega] at h1
    match Obs.«KernelCheck::peer_agree_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hrep ld
    | .Cons_other (x_m := xm0) (x_rest := xrest) (v708 := vp1)
        (ld12 := ld) (hne692 := hne) (op765 := op1) (ev701 := evrec) (hc774 := hcs) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      obtain rfl := binop_add_one_nat op1
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hidx'
        (fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem))) hrest rba evrec
      intro i ind hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        obtain ⟨iv, hmv, -⟩ := hm'
        exact (hne [iv] rfl hmv).elim
      | succ i' => exact htail i' ind (by simpa using hi)
    | .Cons_Indc_n1 (x_rest := xrest) (m65 := m1) (v78 := vdiff) (v121 := vp1)
        (ld12 := ld) (op92 := opsub) (ev77 := evz) (op178 := op1) (ev114 := evrec)
        (hc187 := hcs) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      obtain rfl := binop_add_one_nat op1
      have hv0 : vdiff = .field 0 := by
        obtain ⟨hz, -⟩ := Lib.is_zero_spec evz
        by_cases hfv : vdiff = .field 0
        · exact hfv
        · rw [ite_eq_right hfv] at hz
          exact absurd (Value.field.inj hz) (by decide)
      subst hv0
      have hpos_eq : pos = selfIdx := binop_sub_eq_zero_nat (by omega) (by omega) opsub
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hidx'
        (fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem)))
        (RepLinkedList.mono Ingress.repMutConst_heapMono₂ evz.heap_extends hrest)
        (Bytes.repAddressRef_heapMono₂ addrTy evz.heap_extends rba) evrec
      intro i ind hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        rw [hpos_eq] at hpos_at
        exact hselfAt ind hpos_at
      | succ i' => exact htail i' ind (by simpa using hi)
    | .Cons_Indc_other_Induct (x_rest := xrest) (m65 := m1) (m193 := m2) (p200 := p2)
        (cs206 := cs2) (x_peer_np := xpnp) (m315 := m3) (m409 := m3a) (m361 := m4) (m470 := m4a)
        (m422 := m5) (m496 := m6) (v542 := vp1)
        (ld12 := ld) (ev77 := evz) (ev208 := evip) (ld202 := ldip) (heq313 := hnp_eq)
        (ev327 := evpa) (hm417 := hm3a) (ev373 := evrs1) (hm478 := hm4a) (ev434 := evrs2)
        (ev506 := evle) (op599 := op1) (ev535 := evrec) (hc608 := hcs) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      have sub2 : ∀ cl ∈ cs2, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      obtain ⟨ext2, -, blkBytes, cb', ms', ind', blobs, v', hhB, haB, hdeB, -, hms', hind', -,
        hld', hraw_i⟩ :=
        Ingress.get_ci_iprj_spec (RomBound.bounded_mono hbd sub2)
          (Bytes.repAddressRef_heapMono₂ addrTy evz.heap_extends rba) evip
      have hcb_eq : cb' = cb := record_eq_of_hashed_l hS sub2 hcb hhB haB hdeB
      subst hcb_eq
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst hms_eq
      rw [Ingress.val_cast_u56_ing hpos56, Array.getElem?_toList, hpos_at] at hind'
      rw [hld'] at ldip; injection ldip with hv_eq
      obtain ⟨-, hnp'_56, -, -, -, _, _, _, -, -, hshape, -⟩ := hraw_i
      rw [hshape] at hv_eq
      injection hv_eq with _ _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with h3 _
      subst h3
      have hnp_nat : ind'.params.toNat = selfNp :=
        Ingress.natCast_inj_56 hnp'_56 hselfNp56 (Value.field.inj hnp_eq)
      obtain rfl := binop_add_one_nat op1
      have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
      have ext4a : Heap.Extends m4 m4a := by rw [hm4a]; exact Heap.Extends.snoc _ _
      have ext06 : Heap.Extends h m6 :=
        evz.heap_extends.trans (ext2.trans (evpa.heap_extends.trans (ext3a.trans
          (evrs1.heap_extends.trans (ext4a.trans (evrs2.heap_extends.trans evle.heap_extends))))))
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hidx'
        (fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem)))
        (RepLinkedList.mono Ingress.repMutConst_heapMono₂ ext06 hrest)
        (Bytes.repAddressRef_heapMono₂ addrTy ext06 rba) evrec
      intro i ind hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
        exact hnp_nat
      | succ i' => exact htail i' ind (by simpa using hi)
    | .Cons_Indc_other_other (m65 := m1) (m193 := m2) (p200 := p2) (cs206 := cs2)
        (ld12 := ld) (ev77 := evz) (ev208 := evip) (ld202 := ldip) (hne609 := hneI)
        (hc691 := hcs) .. =>
      have sub2 : ∀ cl ∈ cs2, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem))
      obtain ⟨-, -, _, _, _, _, _, v', -, -, -, -, -, -, -, hld', hraw_i⟩ :=
        Ingress.get_ci_iprj_spec (RomBound.bounded_mono hbd sub2)
          (Bytes.repAddressRef_heapMono₂ addrTy evz.heap_extends rba) evip
      rw [hld'] at ldip; injection ldip with hv_eq; subst hv_eq
      obtain ⟨-, -, -, -, -, _, _, _, -, -, hshape, -⟩ := hraw_i
      exact (hneI _ rfl hshape).elim

/-- **`MemberCheckedLimAt` on an inductive member `ms[k] = .indc ind` of a safe block**
validates `ind.typ`, every constructor `ct.typ`, constructor parameter equality `ct.params = ind.params`,
and mutual block peer parameter equality `ind.params = ind₂.params`. -/
theorem memberCheckedLimAt_ind_levelsOk_blob {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hlogic : InLogic cb) (hk : ms[k]? = some (.indc ind))
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    (ind.lvls.toNat < 4294967296 ∧
      ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
      ct.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read ct.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
      ct.params = ind.params) ∧
    (∀ (i₂ : Nat) (ind₂ : Ixon.Inductive), ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params) := by
  have hsafe : ind.isUnsafe = false := by
    unfold InLogic at hlogic
    rw [hms] at hlogic
    exact (hlogic (.indc ind) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk))).1
  obtain ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba_p, blobs,
    hba_p_eq, hh_proj, rba_p, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩ :=
    memberChecked_unpack hS hbd hcb hms hk hmc
  simp only [Ingress.GetCIRawResult, Core.Specs.Callees.memberProjInfo] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', ind', v', hhB, haB, hdeB, -, hms', hind', hld',
    hnl32, hnp56, hni56, hnc56, hidx56, tyPtr, blkPtr, ba_b, hba_b_eq, rba_b, hv', raw_ty⟩ := hrawRes
  have hcb_eq : cb' = cb := record_eq_of_hashed_l hS hsub_ld hcb hhB haB hdeB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst ms'
  have hidx_eq : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hidx_eq, Array.getElem?_toList, hk] at hind'
  injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
  rw [hidx_eq] at hv' hidx56
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq; subst hv'
  rw [hsafe] at ev_chk
  have hne_bp : ba_b ≠ ba_p := by
    intro heq
    have hha : IxVM.V05.blake3 blkBytes =
        IxVM.V05.blake3 (Ixon.serConstant
          ⟨Core.Specs.Callees.memberProjInfo b k (.indc ind), #[], #[], #[], #[]⟩) := by
      calc IxVM.V05.blake3 blkBytes = b := haB
        _ = ixAddr ba_b := hba_b_eq.symm
        _ = ixAddr ba_p := congrArg ixAddr heq
        _ = Core.projAddr (Core.Specs.Callees.memberProjInfo b k (.indc ind)) := hba_p_eq
        _ = _ := rfl
    have hraw := hS.hashed_inj (Core.hashed_mono hsub_ld hhB) hh_proj hha
    have hwf : IxVM.V05.Ixon.Constant.wireWF (⟨Core.Specs.Callees.memberProjInfo b k (.indc ind), #[], #[], #[], #[]⟩ :
        Ixon.Constant) := by
      rw [← hba_b_eq]
      exact Ingress.projConstant_wireWF_iPrj k.toUInt64 ba_b
    rw [hraw, IxVM.V05.Ixon.deConstantExact_serConstant _ hwf] at hdeB
    injection hdeB with hce; rw [← hce] at hms; cases hms
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [kciEnum] at hv
  | .Defn (hv269 := hv) .. => simp [kciEnum] at hv
  | .Thm (hv526 := hv) .. => simp [kciEnum] at hv
  | .Opaque (hv825 := hv) .. => simp [kciEnum] at hv
  | .Quot (hv1076 := hv) .. => simp [kciEnum] at hv
  | .Ctor_n0_n0 (hne1984 := hne) .. | .Ctor_n0_other (hne1984 := hne) ..
  | .Ctor_other_n0 (hne1984 := hne) .. | .Ctor_other_other (hne1984 := hne) ..
  | .Rec_n0 (hne1984 := hne) .. | .Rec_other (hne1984 := hne) .. =>
    exact (hne _ rfl rfl).elim
  | .Induct_other_other (hv1240 := hv) (hne1975 := hne) .. =>
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with h6 _
    exact (hne h6.symm).elim
  | .Induct_n0 (m2 := m1) (m1283 := m2) (m1354 := m2b) (m1376 := m2a) (m1333 := m3)
      (m1427 := m3a) (m1396 := m4) (m1440 := m5) (m1470 := m6) (m1492 := m7) (m1519 := m8)
      (cs1529 := cs_sh) (cs1607 := cs_pa)
      (ev14 := ev14) (hv1240 := hv) (ev1295 := evval) (hm1362 := hm2b) (hm1384 := hm2a)
      (ev1343 := evmb) (hm1435 := hm3a) (ev1408 := evs) (ev1452 := evsaf) (ev1482 := evmk)
      (ev1505 := evbm) (ev1531 := evsh) (ev1609 := evpa) (hc1634 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 hl; injection hl with h3 hl
    injection hl with h4 hl; injection hl with h5 hl; injection hl with h6 hl
    injection hl with h7 hl; injection hl with h8 _
    subst h1 h2 h3 h4 h5 h6 h7 h8
    have hty_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
        (blockSelf t b ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true :=
      validate_reader_levels hbd hnl32 raw_ty ev14.heap_extends evval
        (hsub_chk _ (mem_of_eq hc (by call_mem)))
    have ext2a : Heap.Extends m2 m2a := by rw [hm2a]; exact Heap.Extends.snoc _ _
    have ext2b : Heap.Extends m2a m2b := by rw [hm2b]; exact Heap.Extends.snoc _ _
    have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
    have ext07 : Heap.Extends m_chk m7 :=
      ev14.heap_extends.trans (evval.heap_extends.trans (ext2a.trans (ext2b.trans
        (evmb.heap_extends.trans (ext3a.trans (evs.heap_extends.trans (evsaf.heap_extends.trans
          (evmk.heap_extends.trans evbm.heap_extends))))))))
    have hctors_ok : ∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
        ct.lvls.toNat < 4294967296 ∧
        (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
            (blockSelf t b ms)).read ct.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
        ct.params = ind.params := by
      match Obs.«KernelCheck::check_inductive_shape».obs evsh with
      | .run (m50 := ms0) (m2 := ms1) (m63 := ms2) (m133 := ms3) (cs198 := cs_ct)
          (hm58 := hms0) (ev14 := evr) (ev75 := evf) (ev145 := evt) (ev200 := evct)
          (hc288 := hc_sh) .. =>
        have ext_s0 : Heap.Extends m7 ms0 := by rw [hms0]; exact Heap.Extends.snoc _ _
        have ext7_s3 := ext_s0.trans (evr.heap_extends.trans (evf.heap_extends.trans evt.heap_extends))
        have hres := check_inductive_shape_ctors_levelsOk (t := t) (E_b := E_b) hS hbd
          (by rwa [hba_b_eq]) hms hk hk56 hnc56 hnl32 hnp56
          ind.ctors.size 0 (by omega)
          (fun cl (hcl : cl ∈ cs_ct) => by
            have h1 : cl ∈ cs_sh := mem_of_eq hc_sh (by call_mem)
            exact hsub_chk cl (mem_of_eq hc (by call_mem)))
          (Bytes.repAddressRef_heapMono₂ addrTy (ext07.trans ext7_s3) rba_b)
          (by simpa using evct)
        intro j ct hj
        simpa [hba_b_eq] using hres j ct (Nat.zero_le j) hj
    have hpeers_ok : ∀ (i₂ : Nat) (ind₂ : Ixon.Inductive),
        ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params := by
      have ext08 := ext07.trans evsh.heap_extends
      match Obs.«KernelCheck::check_block_peer_param_agreement».obs evpa with
      | .other (hne272 := hne) .. => exact (hne _ rfl rfl).elim
      | .Induct_n1 (hv15 := hv2) (ev74 := evaeq) .. =>
        injection hv2 with _ _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with h7' _; subst h7'
        obtain ⟨hveq, -⟩ := Lib.address_eq_spec evaeq
          (Bytes.repAddressRef_heapMono₂ addrTy ext08 rba_b)
          (Bytes.repAddressRef_heapMono₂ addrTy ext08 rba_p)
        rw [ite_eq_right hne_bp] at hveq
        exact absurd (Value.field.inj hveq) (by decide)
      | .Induct_other_other (hv15 := hv2) (cs115 := cs_lvc)
          (ev74 := evaeq) (ev117 := evlvc) (hne262 := hneM) (hc270 := hc_pa) .. =>
        injection hv2 with _ _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with h7' _; subst h7'
        have sub_lvc : ∀ cl ∈ cs_lvc, cl ∈ calls :=
          fun cl hcl => by
            have h1 : cl ∈ cs_pa := mem_of_eq hc_pa (by call_mem)
            exact hsub_chk cl (mem_of_eq hc (by call_mem))
        obtain ⟨-, bytes', c'', -, hh', ha', hde', -, -, -, -, -, -, cRep⟩ :=
          Ingress.load_verified_constant_decode_bounded
            (Bytes.repAddressRef_heapMono₂ addrTy (ext08.trans evaeq.heap_extends) rba_b) evlvc
        have hc'' : c'' = cb := record_eq_of_hashed_l hS sub_lvc
          (show recordOf E₀ (Ingress.ixAddr ba_b) = some cb from by
            change recordOf E₀ (ixAddr ba_b) = some cb; rwa [hba_b_eq])
          hh' ha' hde'
        subst hc''
        obtain ⟨infoVal, _, _, _, _, hceq, hinfoRep, -, -, -, -⟩ := cRep
        injection hceq with _ _ hcl; injection hcl with hinfo_eq _
        rw [hms] at hinfoRep
        obtain ⟨mp, hmp, -⟩ := hinfoRep
        exact (hneM [mp] rfl (hinfo_eq.trans hmp)).elim
      | .Induct_other_Muts (m61 := mp1) (m105 := mp2) (cs115 := cs_lvc) (x_members := xmems)
          (cs195 := cs_w) (hv15 := hv2) (ev74 := evaeq) (ev117 := evlvc) (ev197 := evw)
          (hc261 := hc_pa) .. =>
        injection hv2 with _ _ hl2
        injection hl2 with _ hl2; injection hl2 with h2' hl2; injection hl2 with h3' hl2
        injection hl2 with h4' hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with h7' hl2; injection hl2 with h8' _
        subst h2' h3' h4' h7' h8'
        have sub_lvc : ∀ cl ∈ cs_lvc, cl ∈ calls :=
          fun cl hcl => by
            have h1 : cl ∈ cs_pa := mem_of_eq hc_pa (by call_mem)
            exact hsub_chk cl (mem_of_eq hc (by call_mem))
        obtain ⟨cb'', ms'', hbl, hrepM⟩ := Claim.load_block_head
          (Bytes.repAddressRef_heapMono₂ addrTy (ext08.trans evaeq.heap_extends) rba_b) evlvc
        have hrec_eq := (hbl.mono sub_lvc).record hS (by rw [hba_b_eq]; exact hcb)
        obtain ⟨rfl, hres_lt⟩ := hrec_eq
        obtain ⟨-, -, -, -, -, hbl_muts⟩ := hbl
        have hms_eq2 : ms'' = ms := Ixon.ConstantInfo.muts.inj (hbl_muts.symm.trans hms)
        subst ms''
        have hms_lt56 : ms.size < 72057594037927936 := by
          have := Claim.muts_size_le hms; omega
        have hwalk := peer_agree_walk_spec hS hbd (by rw [hba_b_eq]; exact hcb) hms hk56 hnp56
          (fun ind' h' => by rw [hk] at h'; injection h' with hm; injection hm with hi; subst hi; rfl)
          hms_lt56 ms.toList 0 (by simp) (fun i m hi => by simpa [Array.getElem?_toList] using hi)
          (fun cl (hcl : cl ∈ cs_w) => by
            have h1 : cl ∈ cs_pa := mem_of_eq hc_pa (by call_mem)
            exact hsub_chk cl (mem_of_eq hc (by call_mem))) hrepM
          (Bytes.repAddressRef_heapMono₂ addrTy
            (ext08.trans (evaeq.heap_extends.trans evlvc.heap_extends)) rba_b)
          (by simpa using evw)
        intro i₂ ind₂ hi₂
        have hnat := hwalk i₂ ind₂ (by rwa [Array.getElem?_toList])
        calc ind.params = ind.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
          _ = ind₂.params.toNat.toUInt64 := by rw [hnat]
          _ = ind₂.params := UInt64.ofNat_toNat
    exact ⟨⟨hnl32, hty_ok⟩, hctors_ok, hpeers_ok⟩
  | .Induct_other_n0 (m2 := m1) (m1283 := m2) (m1354 := m2b) (m1376 := m2a) (m1333 := m3)
      (m1427 := m3a) (m1396 := m4) (m1440 := m5) (m1470 := m6) (m1492 := m7) (m1653 := m8)
      (m1701 := m9) (m1749 := m10) (m1841 := m10a) (m1793 := m11) (m1854 := m12)
      (cs1864 := cs_mc) (cs1955 := cs_mb)
      (ev14 := ev14) (hv1240 := hv) (ev1295 := evval) (hm1362 := hm2b) (hm1384 := hm2a)
      (ev1343 := evmb) (hm1435 := hm3a) (ev1408 := evs) (ev1452 := evsaf) (ev1482 := evmk)
      (ev1505 := evbm) (ev1663 := evri) (ev1711 := evhl) (ev1759 := evft)
      (hm1849 := hm10a) (ev1805 := evrs) (ev1866 := evct) (ev1957 := evcmb) (hc1974 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 hl; injection hl with h3 hl
    injection hl with h4 hl; injection hl with h5 hl; injection hl with _ hl
    injection hl with h7 hl; injection hl with h8 _
    subst h1 h2 h3 h4 h5 h7 h8
    have hty_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
        (blockSelf t b ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true :=
      validate_reader_levels hbd hnl32 raw_ty ev14.heap_extends evval
        (hsub_chk _ (mem_of_eq hc (by call_mem)))
    have ext2a : Heap.Extends m2 m2a := by rw [hm2a]; exact Heap.Extends.snoc _ _
    have ext2b : Heap.Extends m2a m2b := by rw [hm2b]; exact Heap.Extends.snoc _ _
    have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
    have ext10a : Heap.Extends m10 m10a := by rw [hm10a]; exact Heap.Extends.snoc _ _
    have ext0_11 : Heap.Extends m_chk m11 :=
      ev14.heap_extends.trans (evval.heap_extends.trans (ext2a.trans (ext2b.trans
        (evmb.heap_extends.trans (ext3a.trans (evs.heap_extends.trans (evsaf.heap_extends.trans
          (evmk.heap_extends.trans (evbm.heap_extends.trans (evri.heap_extends.trans
            (evhl.heap_extends.trans (evft.heap_extends.trans
              (ext10a.trans evrs.heap_extends)))))))))))))
    have hctors_ok : ∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
        ct.lvls.toNat < 4294967296 ∧
        (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
            (blockSelf t b ms)).read ct.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
        ct.params = ind.params := by
      have hres := check_modeled_ctors_levelsOk (t := t) (E_b := E_b) hS hbd
        (by rwa [hba_b_eq]) hms hk hk56 hnc56 hnl32 hnp56
        ind.ctors.size 0 (by omega)
        (fun cl (hcl : cl ∈ cs_mc) => hsub_chk cl (mem_of_eq hc (by call_mem)))
        (Bytes.repAddressRef_heapMono₂ addrTy ext0_11 rba_b) (by simpa using evct)
      intro j ct hj
      simpa [hba_b_eq] using hres j ct (Nat.zero_le j) hj
    have hpeers_ok : ∀ (i₂ : Nat) (ind₂ : Ixon.Inductive),
        ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params := by
      have ext0_12 := ext0_11.trans evct.heap_extends
      cases Obs.«KernelModeled::check_modeled_block».obs evcmb with
      | run _ cs_info _ _ _ _ ev_info _ _ hc_mb =>
        cases Obs.«KernelModeled::check_modeled_block_info».obs ev_info with
        | run _ _ _ _ cs_lvc _ _ _ _ xmems _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _
            _ _ _
            ev_rc evlvc evlen evmic _ evsf _ evbnp _ _ _
            _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ _ _ hc_info =>
          have ext_to_lvc : Heap.Extends m_chk _ := ext0_12.trans ev_rc.heap_extends
          have sub_lvc : ∀ cl ∈ cs_lvc, cl ∈ calls :=
            fun cl hcl => by
              have h1 : cl ∈ cs_info := mem_of_eq hc_info (by call_mem)
              have h2 : cl ∈ cs_mb := mem_of_eq hc_mb (by call_mem)
              exact hsub_chk cl (mem_of_eq hc (by call_mem))
          obtain ⟨cb'', ms'', hbl, hrepM⟩ := Claim.load_block_head
            (Bytes.repAddressRef_heapMono₂ addrTy ext_to_lvc rba_b) evlvc
          obtain ⟨rfl, -⟩ := (hbl.mono sub_lvc).record hS (by rwa [hba_b_eq])
          obtain ⟨-, -, -, -, -, hbl_muts⟩ := hbl
          have hms_eq2 : ms'' = ms := Ixon.ConstantInfo.muts.inj (hbl_muts.symm.trans hms)
          subst ms''
          have ext_m := evlen.heap_extends.trans (evmic.heap_extends.trans evsf.heap_extends)
          obtain ⟨np, -, -, hall_np⟩ := block_nparams_spec
            (hrepM.mono Ingress.repMutConst_heapMono₂ ext_m) evbnp
          intro i₂ ind₂ hi₂
          have h1 := hall_np ind (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk))
          have h2 := hall_np ind₂ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi₂))
          calc ind.params = ind.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
            _ = ind₂.params.toNat.toUInt64 := by rw [h1, h2]
            _ = ind₂.params := UInt64.ofNat_toNat
    exact ⟨⟨hnl32, hty_ok⟩, hctors_ok, hpeers_ok⟩

theorem memberCheckedLimAt_ind_levelsOk {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hlogic : InLogic cb) (hk : ms[k]? = some (.indc ind))
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    (ind.lvls.toNat < 4294967296 ∧
      ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t b ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
      ct.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t b ms)).read ct.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
      ct.params = ind.params) ∧
    (∀ (i₂ : Nat) (ind₂ : Ixon.Inductive), ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params) :=
  memberCheckedLimAt_ind_levelsOk_blob hS hbd hcb hms hlogic hk hmc

/-! ### Recursor blocks (`check_family` → `check_recs`, and `MemberCheckedLimAt` → `Rec_n0` / `Rec_other`) -/

private theorem check_rec_rules_wellscoped_levelsOk {calls : List (Call F)}
    {t : Ix.Kernel.RoleTable} {E_b : Ixon.Env} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {nl : Nat} {blobs : List (_root_.Address × ByteArray)}
    {xod : SourceValue F}
    (hbd : Bounded calls) (hnl32 : nl < 4294967296) :
    ∀ (rus : List Ixon.RecursorRule) (j : Nat) {xrules r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      (∀ cl ∈ cs, cl ∈ calls) →
      Ingress.RawRulesRep crb.refs.toList (Ingress.blockRecurAddrs rb rs.toList) crb.univs.toList
        crb.sharing.toList blobs h j rus xrules →
      ObsFn W "KernelCheck::check_rec_rules_wellscoped" [xrules, xod, .field (nl : F)] h r h' cs →
      ∀ ru ∈ rus, ∀ E_rd,
        (exprReader t (fun x => E_b.blobs.get? x) crb id (blockSelf t rb rs)).read ru.rhs = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range nl) = true := by
  intro rus
  induction rus with
  | nil => intro _ _ _ _ _ _ _ _ _ _ hm; cases hm
  | cons ru rest ih =>
    intro j xrules r h h' cs hsub hraw ev
    rcases hraw with _ | ⟨cell, hru, hrest⟩
    match Obs.«KernelCheck::check_rec_rules_wellscoped».obs ev with
    | .Nil (ld12 := ld) .. =>
      rw [Core.loadValue_enum_cell cell] at ld
      injection ld with hv; injection hv with _ hc _; simp at hc
    | .Cons (x_rest := xrest) (x_rhs := xrhs) (ld12 := ld) (ev87 := evval) (ev116 := evrec)
        (hc141 := hc) .. =>
      rw [Core.loadValue_enum_cell cell] at ld
      injection ld with hv; injection hv with _ _ hl
      injection hl with h1 hl; injection hl with h2 _; subst h2
      obtain ⟨-, rhsPtr, hv_ru, raw_rhs⟩ := hru
      rw [hv_ru] at h1
      injection h1 with _ _ hrl; injection hrl with _ hrl
      injection hrl with _ hrl; injection hrl with hrhs _; subst hrhs
      have hru_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) crb id
          (blockSelf t rb rs)).read ru.rhs = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range nl) = true :=
        validate_reader_levels hbd hnl32 raw_rhs (Heap.Extends.refl _) evval
          (hsub _ (mem_of_eq hc (by call_mem)))
      have htail := ih (j + 1) (fun cl hcl => hsub cl (mem_of_eq hc (by call_mem)))
        (hrest.mono evval.heap_extends (fun _ hm => hm)) evrec
      intro ru' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hru_ok
      · exact htail ru' hmem

private theorem build_recur_addrs_walk_hashed_spec {ms : List Ixon.MutConst} {b : Bytes.Address}
    {cur : List Ixon.MutConst} :
    ∀ {k : Nat} {x_all_members x_block_addr x_cur r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      k ≤ 72057594037927936 →
      Core.Specs.Callees.MembersRep h ms x_all_members →
      Bytes.RepAddressRef addrTy h b x_block_addr →
      Core.Specs.Callees.MembersRep h cur x_cur →
      (∀ j m', cur[j]? = some m' → ms[k + j]? = some m') →
      ObsFn W "Ingress::build_recur_addrs_walk"
        [x_all_members, x_block_addr, x_cur, .field (k : F)] h r h' cs →
      Heap.Extends h h' ∧
        ∃ as : List Bytes.Address,
          RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as r ∧
          as.length = cur.length ∧
          ∀ i a, as[i]? = some a →
            ∃ m, cur[i]? = some m ∧
              k + i < 72057594037927936 ∧
              ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) (k + i) m) ∧
              Hashed cs (Ixon.serConstant
                ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) (k + i) m, #[], #[], #[], #[]⟩) := by
  induction cur with
  | nil =>
    intro k x_all_members x_block_addr x_cur r h h' cs _ _ _ hcur _ ev
    match Obs.«Ingress::build_recur_addrs_walk».obs ev with
    | .Nil (he24 := he24) (hm23 := hm23) .. =>
      rw [he24, hm23]
      exact ⟨Heap.Extends.snoc h _, [], Lib.rep_store_nil h, rfl, fun _ _ hi => by simp at hi⟩
    | .Cons (ld12 := ld12) .. =>
      obtain ⟨_, _, he, _, _⟩ := Lib.rep_cons_of_load hcur ld12; cases he
  | cons m rest ih =>
    intro k x_all_members x_block_addr x_cur r h h' cs hk hms hb hcur hsuf ev
    match Obs.«Ingress::build_recur_addrs_walk».obs ev with
    | .Nil (ld12 := ld12) .. => cases Lib.rep_nil_of_load hcur ld12
    | .Cons (x_rest := x_rest) (v55 := v55) (v56 := v56) (m58 := m58) (cs66 := cs66)
        (m94 := m94) (cs102 := cs102) (v108 := v108)
        (ld12 := ld12) (he51 := he51) (hm50 := hm50) (ev68 := ev68) (op143 := op143)
        (ev104 := ev104) (hc145 := hc145) .. =>
      obtain ⟨m', rest', he, _, hrest⟩ := Lib.rep_cons_of_load hcur ld12
      injection he with hm_eq hrest_eq; subst hm_eq hrest_eq
      obtain ⟨ext1, hk_lt, -, mc, a₀, hget_mc, ha₀, ha₀_eq, hh₀⟩ :=
        Ingress.projection_addr_hashed_spec hms hb ev68
      have hk_val : ((k : F)).val = k :=
        ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt hk (by decide))
      rw [hk_val] at hk_lt hget_mc ha₀_eq hh₀
      have hmc_eq : mc = m := by
        have h0 := hsuf 0 m rfl
        rw [Nat.add_zero, hget_mc] at h0
        exact Option.some.inj h0
      rcases hmc_eq with rfl
      obtain rfl := binop_add_one_nat op143
      obtain ⟨ext2, as_tl, has_tl, hlen_tl, htl⟩ :=
        ih (by omega) (hms.mono (fun _ _ _ _ _ h => h) ext1)
          (Bytes.repAddressRef_heapMono₂ addrTy ext1 hb)
          (hrest.mono (fun _ _ _ _ _ h => h) ext1)
          (fun j m' hj => by
            have hstep := hsuf (j + 1) m' hj
            rwa [show k + 1 + j = k + (j + 1) by omega])
          ev104
      rw [he51, hm50]
      have ext_fin : Heap.Extends m94
          (m94 ++ [.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Cons" [v55, v56]]) :=
        Heap.Extends.snoc m94 _
      have hcons : RepList addrListEnum (Bytes.RepAddressRef addrTy)
          (m94 ++ [.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Cons" [v55, v56]])
          (a₀ :: as_tl) (.ptr (.enum Obs.Names.«Lists::Node<&[Field; 32]>») m94.length) :=
        Lib.rep_store_cons (Bytes.repAddressRef_heapMono₂ addrTy)
          (Bytes.repAddressRef_heapMono₂ addrTy ext2 ha₀) has_tl
      refine ⟨(ext1.trans ext2).trans ext_fin, a₀ :: as_tl, hcons, by simp [hlen_tl], ?_⟩
      intro i a hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        refine ⟨mc, rfl, by omega, by simpa using ha₀_eq, ?_⟩
        rw [hc145]
        exact Core.hashed_mono (fun cl hcl => by simp [hcl]) hh₀
      | succ i' =>
        obtain ⟨m', hm', hk', ha', hh'⟩ := htl i' a (by simpa using hi)
        rw [show k + 1 + i' = k + (i' + 1) by omega] at hk' ha' hh'
        exact ⟨m', by simpa using hm', hk', ha',
          Core.hashed_mono (fun cl hcl => mem_of_eq hc145 (by call_mem)) hh'⟩

theorem build_recur_addrs_hashed_spec {ms : List Ixon.MutConst} {b : Bytes.Address}
    {x_members x_block_addr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hms : Core.Specs.Callees.MembersRep h ms x_members)
    (hb : Bytes.RepAddressRef addrTy h b x_block_addr)
    (ev : ObsFn W "Ingress::build_recur_addrs" [x_members, x_block_addr] h r h' cs) :
    Heap.Extends h h' ∧
      ∃ as : List Bytes.Address,
        RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as r ∧
        as.length = ms.length ∧
        ∀ i a, as[i]? = some a →
          ∃ m, ms[i]? = some m ∧
            i < 72057594037927936 ∧
            ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m) ∧
            Hashed cs (Ixon.serConstant
              ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩) := by
  match Obs.«Ingress::build_recur_addrs».obs ev with
  | .run (cs4 := cs4) (ev6 := ev6) (hc38 := hc38) =>
    have ev6' : ObsFn W "Ingress::build_recur_addrs_walk"
        [x_members, x_block_addr, x_members, .field ((0 : Nat) : F)] h r h' cs4 := by
      simpa using ev6
    obtain ⟨ext, as, has, hlen, hmem⟩ :=
      build_recur_addrs_walk_hashed_spec (Nat.zero_le _) hms hb hms
        (fun j m' hj => by simpa using hj) ev6'
    refine ⟨ext, as, has, hlen, fun i a hi => ?_⟩
    obtain ⟨m, hm, hi56, ha, hh⟩ := hmem i a hi
    simp only [Nat.zero_add] at hi56 ha hh
    exact ⟨m, hm, hi56, ha, Core.hashed_mono (fun cl hcl => mem_of_eq hc38 (by call_mem)) hh⟩

theorem family_recs_muts_list {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) {b : Bytes.Address} {x_rb v : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hb : Bytes.RepAddressRef addrTy h b x_rb)
    (ev : ObsFn W "KernelModeled::family_recs" [x_rb] h v h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (hrec : recordOf E₀ (ixAddr b) = some crb) (hrs : crb.info = .muts rs) :
    ∃ as : List Bytes.Address, RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as v ∧
      as.length = rs.size ∧
      ∀ i a, as[i]? = some a →
        ∃ m, rs[i]? = some m ∧
          i < 72057594037927936 ∧
          ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m) ∧
          Hashed calls (Ixon.serConstant
            ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩) := by
  match Obs.«KernelModeled::family_recs».obs ev with
  | .Muts (m2 := m2) (m123 := m123) (cs12 := cs12) (cs146 := cs146) (ev14 := ev14)
      (ev113 := ev113) (ev133 := ev133) (ev148 := ev148) (hc165 := hc) .. =>
    have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by call_mem))
    have hsub146 : ∀ cl ∈ cs146, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by call_mem))
    obtain ⟨cb, ms, hbl, hrep⟩ := Claim.load_block_head hb ev14
    obtain ⟨rfl, -⟩ := (hbl.mono hsub12).record hS hrec
    obtain ⟨-, -, -, -, -, hbl_muts⟩ := hbl
    have e2 : ms = rs := Ixon.ConstantInfo.muts.inj (hbl_muts.symm.trans hrs)
    subst ms
    have ext : Heap.Extends m2 m123 := ev113.heap_extends.trans ev133.heap_extends
    have hmems :=
      Route.membersRep_of_repMutConstList (RepLinkedList.mono Ingress.repMutConst_heapMono₂ ext hrep)
    have hb2 : Bytes.RepAddressRef addrTy m123 b x_rb :=
      Bytes.repAddressRef_heapMono₂ addrTy (ev14.heap_extends.trans ext) hb
    obtain ⟨-, as, has, hlen, hmem⟩ := build_recur_addrs_hashed_spec hmems hb2 ev148
    refine ⟨as, has, by simpa using hlen, fun i a hi => ?_⟩
    obtain ⟨m, hm, hi56, ha, hh⟩ := hmem i a hi
    exact ⟨m, by rwa [Array.getElem?_toList] at hm, hi56, ha, Core.hashed_mono hsub146 hh⟩
  | .Recr (cs12 := cs12) (ev14 := ev14) (hc209 := hc) .. =>
    have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hc (by call_mem))
    obtain ⟨-, bytes, c, -, hh, ha, hexact, -, -, -, -, -, -, cRep⟩ :=
      Ingress.load_verified_constant_decode_bounded hb ev14
    have hc_eq : c = crb := record_eq_of_hashed_l hS hsub12 hrec hh ha hexact
    subst c
    obtain ⟨infoVal, _, _, _, _, hceq, hinfoRep, -, -, -, -⟩ := cRep
    injection hceq with _ _ hcl; injection hcl with hi _
    rw [hrs] at hinfoRep
    obtain ⟨mp, hmp, -⟩ := hinfoRep
    rw [← hi] at hmp; simp at hmp

private theorem check_recs_levelsOk {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ E_b : Ixon.Env} {rb_b : Bytes.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {xrc xta xblk xnrecs xnp xuo xbnl xfam : SourceValue F}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcrb : recordOf E₀ (ixAddr rb_b) = some crb) (hrs : crb.info = .muts rs) :
    ∀ (as : List Bytes.Address) (pos : Nat),
      pos + as.length = rs.size →
      (∀ i a, as[i]? = some a →
        ∃ m, rs[pos + i]? = some m ∧
          pos + i < 72057594037927936 ∧
          ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr rb_b) (pos + i) m) ∧
          Hashed calls (Ixon.serConstant
            ⟨Core.Specs.Callees.memberProjInfo (ixAddr rb_b) (pos + i) m, #[], #[], #[], #[]⟩)) →
      ∀ {xrecs xk xform r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        RepList addrListEnum (Bytes.RepAddressRef addrTy) h as xrecs →
        ObsFn W "KernelModeled::check_recs"
          [xrc, xta, xblk, xrecs, xnrecs, xk, xnp, xuo, xbnl, xfam, xform]
          h r h' cs →
        ∀ (i : Nat) (rc : Ixon.Recursor), rs[pos + i]? = some (.recr rc) → i < as.length →
          rc.lvls.toNat < 4294967296 ∧
          (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) crb id
              (blockSelf t (ixAddr rb_b) rs)).read rc.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) ∧
          (∀ (j : Nat) (ru : Ixon.RecursorRule) E_rd, rc.rules[j]? = some ru →
            (exprReader t (fun x => E_b.blobs.get? x) crb id
                (blockSelf t (ixAddr rb_b) rs)).read ru.rhs = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) := by
  intro as
  induction as with
  | nil => intro pos hlen hat xrecs xk xform r h h' cs hsub hrep ev i rc hrec hlt; exact absurd hlt (Nat.not_lt_zero _)
  | cons a rest ih =>
    intro pos hlen hat xrecs xk xform r h h' cs hsub hrep ev
    match Obs.«KernelModeled::check_recs».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hrep ld
    | .Cons (x_r := xr) (x_rest := xrest) (m67 := m_ci) (p74 := p1) (cs80 := cs1)
        (x_nl := xnl) (x_ty := xty) (x_rules := xrules)
        (m288 := m288) (m335 := m335) (m349 := m349) (m391 := m391) (m473 := m473)
        (m511 := m511) (m561 := m561) (m_oajaqiwd := m_oa) (m_obmhbjvc := m_ob)
        (m_mikvzltr := m_mk) (m_hpdecwvj := m_hp) (m_johtagmj := m_jt) (m627 := m627)
        (ld12 := ld) (ev82 := evci) (ld76 := ldci)
        (ev298 := ev298) (ev359 := ev359) (ev345 := ev345) (ev403 := ev_mot)
        (ev485 := ev_car) (ev523 := ev_ws) (ev_zqwtniwv := ev_rws)
        (ev571 := ev571) (hm_odcsfbbr := hm_oa) (ev_uprevpxl := ev_pc)
        (hm_exrhfszm := hm_exrhfszm) (hm_wdtsgliw := hm_wdtsgliw) (ev_sfakrgkh := ev_mb)
        (ev_xvmydjee := ev_mp) (ev_akrqpecc := ev_lp) (ev_bgsurhuf := ev_pci)
        (ev_ajwnqivv := ev_rlen) (hm635 := hm635) (ev608 := ev_sort)
        (ev652 := ev_sf) (ev681 := ev_sfr) (ev_tjosvhyt := ev_can)
        (ev850 := ev_hl) (ev1016 := evrec) (hc1137 := hcs) .. =>
      obtain ⟨a', rest', hcons, ra, hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      have sub1 : ∀ cl ∈ cs1, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem))
      obtain ⟨ext1, rawBytes, cp, blobs, hh_p, ha_p, hde_p, -, -, -, hrawRes⟩ :=
        Ingress.get_ci_spec (RomBound.bounded_mono hbd sub1) ra evci
      obtain ⟨m0, hm0, hpos56, ha0, hh0⟩ := hat 0 a rfl
      simp only [Nat.add_zero] at hm0 hpos56 ha0 hh0
      have ext_ci_ws : Heap.Extends m_ci m473 :=
        ev298.heap_extends.trans <| ev359.heap_extends.trans <| ev345.heap_extends.trans <|
          ev_mot.heap_extends.trans ev_car.heap_extends
      have ext_ci_rws : Heap.Extends m_ci m511 := ext_ci_ws.trans ev_ws.heap_extends
      have ext_oa : Heap.Extends m561 m_oa := by rw [hm_oa]; exact Heap.Extends.snoc _ _
      have ext_mk : Heap.Extends m_ob m_mk := by rw [hm_wdtsgliw]; exact Heap.Extends.snoc _ _
      have ext_hp : Heap.Extends m_mk m_hp := by rw [hm_exrhfszm]; exact Heap.Extends.snoc _ _
      have ext_627 : Heap.Extends m_jt m627 := by rw [hm635]; exact Heap.Extends.snoc _ _
      have hsub_all : Heap.Extends h _ :=
        ext1.trans <| ext_ci_rws.trans <| ev_rws.heap_extends.trans <|
        ev571.heap_extends.trans <| ext_oa.trans <| ev_pc.heap_extends.trans <|
        ext_mk.trans <| ext_hp.trans <| ev_mb.heap_extends.trans <|
        ev_mp.heap_extends.trans <| ev_lp.heap_extends.trans <| ev_pci.heap_extends.trans <|
        ev_rlen.heap_extends.trans <| ext_627.trans <| ev_sort.heap_extends.trans <|
        ev_sf.heap_extends.trans <| ev_sfr.heap_extends.trans <|
        ev_can.heap_extends.trans ev_hl.heap_extends
      have hhat' : ∀ i a', rest[i]? = some a' →
          ∃ m, rs[(pos + 1) + i]? = some m ∧
            (pos + 1) + i < 72057594037927936 ∧
            ixAddr a' = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr rb_b) ((pos + 1) + i) m) ∧
            Hashed calls (Ixon.serConstant
              ⟨Core.Specs.Callees.memberProjInfo (ixAddr rb_b) ((pos + 1) + i) m, #[], #[], #[], #[]⟩) := by
        intro i a' hi
        have h1 := hat (i + 1) a' (by simpa using hi)
        rwa [show pos + (i + 1) = (pos + 1) + i by omega] at h1
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hhat'
        (fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem)))
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) hsub_all hrest) evrec
      intro i rc hrc hi_lt
      cases i with
      | succ i' =>
        rw [show pos + (i' + 1) = (pos + 1) + i' by omega] at hrc
        exact htail i' rc hrc (by simp only [List.length_cons] at hi_lt; omega)
      | zero =>
        simp only [Nat.add_zero] at hrc
        have hm0_eq : m0 = .recr rc := Option.some.inj (hm0.symm.trans hrc)
        subst hm0_eq
        have hraw_eq : rawBytes = Ixon.serConstant
            ⟨.rPrj ⟨pos.toUInt64, ixAddr rb_b⟩, #[], #[], #[], #[]⟩ :=
          hS.hashed_inj (Core.hashed_mono sub1 hh_p) hh0 (ha_p.trans ha0)
        rw [hraw_eq, IxVM.V05.Ixon.deConstantExact_serConstant _
          (Ingress.projConstant_wireWF_rPrj pos.toUInt64 rb_b)] at hde_p
        injection hde_p with hcp_eq; subst hcp_eq
        simp only [Ingress.GetCIRawResult] at hrawRes
        obtain ⟨-, blkBytes, crb', rs', rc', v', hhB, haB, hdeB, -, hrs', hrc', hld', hrawR⟩ := hrawRes
        have hcrb_eq : crb' = crb := record_eq_of_hashed_l hS sub1 hcrb hhB haB hdeB
        subst crb'
        have hrs_eq : rs' = rs := Ixon.ConstantInfo.muts.inj (hrs'.symm.trans hrs)
        subst rs'
        have hpos_eq : pos.toUInt64.toNat = pos := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [hpos_eq, Array.getElem?_toList, hrc] at hrc'
        injection hrc' with hrm; injection hrm with hrc_eq; subst rc'
        rw [hld'] at ldci; injection ldci with hv_eq
        obtain ⟨hnl32, -, -, -, -, -, tyPtr, rulesPtr, blkPtr, _, -, -, hv', raw_ty, raw_rules⟩ := hrawR
        rw [hv'] at hv_eq
        injection hv_eq with _ _ hl
        injection hl with h1 hl; injection hl with h2 hl; injection hl with _ hl
        injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
        injection hl with h6 _
        subst h1 h2 h6
        have hty_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) crb id
            (blockSelf t (ixAddr rb_b) rs)).read rc.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true :=
          validate_reader_levels hbd hnl32 raw_ty ext_ci_ws ev_ws
            (hsub _ (mem_of_eq hcs (by call_mem)))
        have hrules_ok : ∀ (j : Nat) (ru : Ixon.RecursorRule) (E_rd : KExpr),
            rc.rules[j]? = some ru →
            (exprReader t (fun x => E_b.blobs.get? x) crb id
                (blockSelf t (ixAddr rb_b) rs)).read ru.rhs = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true := by
          have hws := check_rec_rules_wellscoped_levelsOk (t := t) (E_b := E_b) hbd hnl32
            rc.rules.toList 0 (fun cl hcl => hsub cl (mem_of_eq hcs (by call_mem)))
            (raw_rules.mono ext_ci_rws (fun _ hm => hm)) ev_rws
          intro j ru E_rd hj hread
          exact hws ru (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj)) E_rd hread
        exact ⟨hnl32, hty_ok, hrules_ok⟩

/-- **`KernelModeled::check_family` validates every recursor member of its recursor block**
(both `rc.typ` and every `ru.rhs`, at any blob store `E_b`). -/
theorem check_family_recr_levelsOk_blob {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ E_b : Ixon.Env} {rb_b : Bytes.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {xrc xb xrb r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcrb : recordOf E₀ (ixAddr rb_b) = some crb) (hrs : crb.info = .muts rs)
    (hrb : Bytes.RepAddressRef addrTy h rb_b xrb)
    (ev : ObsFn W "KernelModeled::check_family" [xrc, xb, xrb] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
      rc.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) crb id
          (blockSelf t (ixAddr rb_b) rs)).read rc.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) ∧
      (∀ (j : Nat) (ru : Ixon.RecursorRule) E_rd, rc.rules[j]? = some ru →
        (exprReader t (fun x => E_b.blobs.get? x) crb id
            (blockSelf t (ixAddr rb_b) rs)).read ru.rhs = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) := by
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (m_vcemfqfp := m_rc) (m_judpcwze := m_ord) (m_rqxrpcko := m_cbi)
      (m840 := m_recs) (m_abyiehlh := m_flen)
      (ev_wsivmatu := ev_rc) (ev_yqjbwijz := ev_ord) (ev_jslsehjn := ev_cbi)
      (ev852 := evfr) (ev_ursqbimm := ev_nr) (ev874 := ev_rlen)
      (ev_cwwgzxtj := ev_bfb) (ev1246 := ev_cna) (ev_hxcntopo := ev_flen)
      (ev_fstnpxip := evcr) (hc1474 := hc) .. =>
    have ext_to_fr : Heap.Extends h m_cbi :=
      ev_rc.heap_extends.trans (ev_ord.heap_extends.trans ev_cbi.heap_extends)
    have ext_fr_to_cr : Heap.Extends m_recs m_flen :=
      ev_nr.heap_extends.trans <| ev_rlen.heap_extends.trans <|
        ev_bfb.heap_extends.trans <| ev_cna.heap_extends.trans ev_flen.heap_extends
    obtain ⟨as, has, hlen, hmem⟩ := family_recs_muts_list hS
      (Bytes.repAddressRef_heapMono₂ addrTy ext_to_fr hrb) evfr
      (fun cl hcl => hsub cl (mem_of_eq hc (by call_mem))) hcrb hrs
    have hcr := check_recs_levelsOk (t := t) (E_b := E_b) hS hbd hcrb hrs as 0 (by omega)
      (fun i a hi => by simpa using hmem i a hi)
      (fun cl hcl => hsub cl (mem_of_eq hc (by call_mem)))
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext_fr_to_cr has) evcr
    intro k rc hk
    have hk_lt : k < as.length := by
      have := (Array.getElem?_eq_some_iff.mp hk).1; omega
    exact hcr k rc (by simpa using hk) hk_lt

/-- **`KernelModeled::check_family` validates every recursor member of its recursor block**
(both `rc.typ` and every `ru.rhs`). -/
theorem check_family_recr_levelsOk {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ : Ixon.Env} {rb_b : Bytes.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {xrc xb xrb r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcrb : recordOf E₀ (ixAddr rb_b) = some crb) (hrs : crb.info = .muts rs)
    (hrb : Bytes.RepAddressRef addrTy h rb_b xrb)
    (ev : ObsFn W "KernelModeled::check_family" [xrc, xb, xrb] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
      rc.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) crb id
          (blockSelf t (ixAddr rb_b) rs)).read rc.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) ∧
      (∀ (j : Nat) (ru : Ixon.RecursorRule) E_rd, rc.rules[j]? = some ru →
        (exprReader t (fun x => E₀.blobs.get? x) crb id
            (blockSelf t (ixAddr rb_b) rs)).read ru.rhs = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) :=
  check_family_recr_levelsOk_blob hS hbd hcrb hrs hrb ev hsub

/-- **`MemberCheckedLimAt` on a recursor member `ms[k] = .recr rc`** validates `rc.typ` and
every `ru.rhs` (both non-modeled via `check_recursor_member` and modeled via `check_family`, at
any blob store `E_b`). -/
theorem memberCheckedLimAt_recr_levelsOk_blob {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {rc_m : Ixon.Recursor} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.recr rc_m))
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    rc_m.lvls.toNat < 4294967296 ∧
    (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read rc_m.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range rc_m.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ru : Ixon.RecursorRule) E_rd, rc_m.rules[j]? = some ru →
      (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read ru.rhs = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range rc_m.lvls.toNat) = true) := by
  obtain ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba_p, blobs,
    -, -, -, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩ :=
    memberChecked_unpack hS hbd hcb hms hk hmc
  simp only [Ingress.GetCIRawResult, Core.Specs.Callees.memberProjInfo] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', rc', v', hhB, haB, hdeB, -, hms', hrc', hld', hrawR⟩ := hrawRes
  have hcb_eq : cb' = cb := record_eq_of_hashed_l hS hsub_ld hcb hhB haB hdeB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst ms'
  have hidx_eq : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hidx_eq, Array.getElem?_toList, hk] at hrc'
  injection hrc' with hr_mc; injection hr_mc with hr_eq; subst rc'
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq
  obtain ⟨hnl32, -, -, -, -, -, tyPtr, rulesPtr, blkPtr, ba_b, hba_b_eq, rba_b, hv',
    raw_ty, raw_rules⟩ := hrawR
  subst hv'
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [kciEnum] at hv
  | .Defn (hv269 := hv) .. => simp [kciEnum] at hv
  | .Thm (hv526 := hv) .. => simp [kciEnum] at hv
  | .Opaque (hv825 := hv) .. => simp [kciEnum] at hv
  | .Quot (hv1076 := hv) .. => simp [kciEnum] at hv
  | .Induct_n0 (hv1240 := hv) .. | .Induct_other_n0 (hv1240 := hv) ..
  | .Induct_other_other (hv1240 := hv) .. => simp [kciEnum] at hv
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. => simp [kciEnum] at hv
  | .Rec_n0 (m2789 := m_val) (m2857 := m_nil) (m2974 := m_crm) (cs3066 := cs_crm)
      (ev14 := e1) (hv2727 := hv) (ev2801 := evval) (hm2865 := hmnil)
      (ev2838 := e3) (ev2882 := e4) (ev2912 := e5) (ev2942 := e6)
      (ev2964 := e7) (ev2986 := e8) (ev3068 := evcrm) (hc3093 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with h6 _
    subst h1 h2 h6
    have hty_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
        (blockSelf t b ms)).read rc_m.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range rc_m.lvls.toNat) = true :=
      validate_reader_levels hbd hnl32 raw_ty e1.heap_extends evval
        (hsub_chk _ (mem_of_eq hc (by call_mem)))
    have ext_nil : Heap.Extends m_val m_nil := by rw [hmnil]; exact Heap.Extends.snoc _ _
    have ext0_crm : Heap.Extends m_chk m_crm :=
      e1.heap_extends.trans (evval.heap_extends.trans (ext_nil.trans (e3.heap_extends.trans
        (e4.heap_extends.trans (e5.heap_extends.trans (e6.heap_extends.trans
          (e7.heap_extends.trans e8.heap_extends)))))))
    match Obs.«KernelCheck::check_recursor_member».obs evcrm with
    | .run (hv15 := hv2) (ev85 := f1) (ev142 := f2) (ev233 := f3) (ev278 := f4)
        (ev292 := f5) (ev314 := f6) (ev382 := f7) (ev412 := f8) (ev477 := evws)
        (hc898 := hc_crm) .. =>
      injection hv2 with _ _ hl2
      injection hl2 with h1' hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
      injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
      injection hl2 with h6' _
      subst h1' h6'
      have ext_ws : Heap.Extends m_chk _ :=
        ext0_crm.trans (f1.heap_extends.trans (f2.heap_extends.trans (f3.heap_extends.trans
          (f4.heap_extends.trans (f5.heap_extends.trans (f6.heap_extends.trans
            (f7.heap_extends.trans f8.heap_extends)))))))
      have hws := check_rec_rules_wellscoped_levelsOk (t := t) (E_b := E_b) hbd hnl32 rc_m.rules.toList 0
        (fun cl hcl => by
          have h1 : cl ∈ cs_crm := mem_of_eq hc_crm (by call_mem)
          exact hsub_chk cl (mem_of_eq hc (by call_mem)))
        (raw_rules.mono ext_ws (fun _ hm => hm)) evws
      exact ⟨hnl32, hty_ok, fun j ru E_rd hj hread =>
        hws ru (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hj)) E_rd hread⟩
  | .Rec_other (m2789 := m_val) (m2857 := m_nil) (m2974 := m_cf)
      (ev14 := e1) (hv2727 := hv) (ev2801 := evval) (hm2865 := hmnil)
      (ev2838 := e3) (ev2882 := e4) (ev2912 := e5) (ev2942 := e6)
      (ev2964 := e7) (ev2986 := e8) (ev3157 := evcf) (hc3182 := hc) .. =>
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with h9 _
    subst h9
    have ext_nil : Heap.Extends m_val m_nil := by rw [hmnil]; exact Heap.Extends.snoc _ _
    have ext0_cf : Heap.Extends m_chk m_cf :=
      e1.heap_extends.trans (evval.heap_extends.trans (ext_nil.trans (e3.heap_extends.trans
        (e4.heap_extends.trans (e5.heap_extends.trans (e6.heap_extends.trans
          (e7.heap_extends.trans e8.heap_extends)))))))
    have hcf := check_family_recr_levelsOk_blob (t := t) (E_b := E_b) hS hbd (by rwa [hba_b_eq]) hms
      (Bytes.repAddressRef_heapMono₂ addrTy ext0_cf rba_b) evcf
      (fun cl hcl => hsub_chk cl (mem_of_eq hc (by call_mem))) k rc_m hk
    simpa [hba_b_eq] using hcf

theorem memberCheckedLimAt_recr_levelsOk {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {rc_m : Ixon.Recursor} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.recr rc_m))
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    rc_m.lvls.toNat < 4294967296 ∧
    (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t b ms)).read rc_m.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range rc_m.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ru : Ixon.RecursorRule) E_rd, rc_m.rules[j]? = some ru →
      (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t b ms)).read ru.rhs = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range rc_m.lvls.toNat) = true) :=
  memberCheckedLimAt_recr_levelsOk_blob hS hbd hcb hms hk hmc

private theorem repKLevel_to_rawKLevel {h : Heap F} {l : Core.KLevel} {p : SourceValue F}
    (rep : KernelLevels.RepKLevel h l p) : Ingress.RawKLevel h l p := by
  induction rep with
  | zero cell => exact .zero cell
  | succ cell _ ih => exact .succ cell ih
  | max cell _ _ ihl ihr => exact .max cell ihl ihr
  | imax cell _ _ ihl ihr => exact .imax cell ihl ihr
  | param hn cell => exact .param (by omega) cell

private theorem validate_plan_levels {nl : Nat} (hnl : nl < 4294967296) :
    ∀ {h₀ : Heap F} {kp : SourceValue F} {plan : List KLevel},
      Ingress.HeapBinderLevels h₀ kp plan →
      ∀ {h h' : Heap F} {pdepth r : SourceValue F} {cs : List (Call F)},
        Heap.Extends h₀ h →
        ObsFn W "KernelCheck::validate_expr_well_scoped" [kp, pdepth, .field (nl : F)] h r h' cs →
        ∀ ℓ ∈ plan, ℓ.allParamsDefined (List.range nl) = true := by
  intro h₀ kp plan hbl
  induction hbl with
  | bvar _ | sort _ | const _ | lit _ =>
    intro _ _ _ _ _ _ _ _ hmem; cases hmem
  | app cell hf ha ihf iha =>
    intro h h' pdepth r cs ext ev
    have cell' := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld, _, _, _, _, _⟩ | ⟨_, _, ld, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _, _, _⟩ |
      ⟨xf, xa, _, _, _, _, ld, evf, eva, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, ld, _, _, _⟩ | ⟨_, _, _, _, ld, _, _⟩
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · have hxs := (Core.load_cell cell' ld).2
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl⟩ := hxs
      intro ℓ hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact ihf ext evf ℓ h1
      · exact iha (ext.trans evf.heap_extends) eva ℓ h2
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
  | lam cell hl hd hb ihd ihb =>
    intro h h' pdepth r cs ext ev
    have cell' := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld, _, _, _, _, _⟩ | ⟨_, _, ld, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld, _, _, _⟩ |
      ⟨xt, xb, xl, _, _, _, _, _, _, _, _, ld, evl, evt, _, evb, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, ld, _, _, _⟩ | ⟨_, _, _, _, ld, _, _⟩
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · have hxs := (Core.load_cell cell' ld).2
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      obtain ⟨hh1, hu_def⟩ := Assembly.validate_univ_params_seen_spec hnl
        (repKLevel_to_rawKLevel (hl.mono ext)) evl
      subst hh1
      intro ℓ hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hu_def
      · rcases List.mem_append.mp hrest with h1 | h2
        · exact ihd ext evt ℓ h1
        · exact ihb (ext.trans evt.heap_extends) evb ℓ h2
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
  | forallE cell hl hd hb ihd ihb =>
    intro h h' pdepth r cs ext ev
    have cell' := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld, _, _, _, _, _⟩ | ⟨_, _, ld, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨xt, xb, xl, _, _, _, _, _, _, _, _, ld, evl, evt, _, evb, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, ld, _, _, _⟩ | ⟨_, _, _, _, ld, _, _⟩
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · have hxs := (Core.load_cell cell' ld).2
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      obtain ⟨hh1, hu_def⟩ := Assembly.validate_univ_params_seen_spec hnl
        (repKLevel_to_rawKLevel (hl.mono ext)) evl
      subst hh1
      intro ℓ hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact hu_def
      · rcases List.mem_append.mp hrest with h1 | h2
        · exact ihd ext evt ℓ h1
        · exact ihb (ext.trans evt.heap_extends) evb ℓ h2
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
  | letE cell ht hv hb iht ihv ihb =>
    intro h h' pdepth r cs ext ev
    have cell' := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld, _, _, _, _, _⟩ | ⟨_, _, ld, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨xt, xv, xb, _, _, _, _, _, _, _, _, ld, evt, evv, _, evb, _⟩ |
      ⟨_, ld, _, _, _⟩ | ⟨_, _, _, _, ld, _, _⟩
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · have hxs := (Core.load_cell cell' ld).2
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨rfl, rfl, rfl⟩ := hxs
      intro ℓ hmem
      rcases List.mem_append.mp hmem with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact iht ext evt ℓ h1
        · exact ihv (ext.trans evt.heap_extends) evv ℓ h2
      · exact ihb (ext.trans (evt.heap_extends.trans evv.heap_extends)) evb ℓ h3
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
  | proj cell hi ihi =>
    intro h h' pdepth r cs ext ev
    have cell' := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld, _, _, _, _, _⟩ | ⟨_, _, ld, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld, _, _, _, _, _⟩ |
      ⟨_, ld, _, _, _⟩ | ⟨_, _, xe, _, ld, eve, _⟩
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · exact (Core.load_cell_ne cell' ld (by decide)).elim
    · have hxs := (Core.load_cell cell' ld).2
      simp only [List.cons.injEq, and_true] at hxs
      obtain ⟨-, -, rfl⟩ := hxs
      exact ihi ext eve

private theorem applyBinderTrace_allLevelParamsDefined {nl : Nat} :
    ∀ (E_rd : KExpr) (plan : List KLevel) {w : KExpr} {rem : List KLevel},
      E_rd.allLevelParamsDefined (List.range nl) = true →
      (∀ ℓ ∈ plan, ℓ.allParamsDefined (List.range nl) = true) →
      Ingress.applyBinderTrace (fun l => Core.bmeta (Ingress.invPosLevel (List.range nl) l))
        E_rd plan = some (w, rem) →
      w.allLevelParamsDefined (List.range nl) = true ∧
        ∀ ℓ ∈ rem, ℓ.allParamsDefined (List.range nl) = true := by
  intro E_rd
  induction E_rd with
  | bvar _ | sort _ | const _ _ | lit _ =>
    intro plan w rem hE hplan htr
    simp only [Ingress.applyBinderTrace, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨rfl, rfl⟩ := htr
    exact ⟨hE, hplan⟩
  | fvar _ _ ih =>
    intro plan w rem hE hplan htr
    simp only [Ingress.applyBinderTrace, bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨t', r1⟩, h1, rfl, rfl⟩ := htr
    simpa [Ix.Kernel.Expr.allLevelParamsDefined] using ih plan hE hplan h1
  | app f a ihf iha =>
    intro plan w rem hE hplan htr
    simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at hE
    simp only [Ingress.applyBinderTrace, bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨f', r1⟩, h1, ⟨a', r2⟩, h2, rfl, rfl⟩ := htr
    obtain ⟨hf', hr1⟩ := ihf plan hE.1 hplan h1
    obtain ⟨ha', hr2⟩ := iha r1 hE.2 hr1 h2
    exact ⟨by simp [Ix.Kernel.Expr.allLevelParamsDefined, hf', ha'], hr2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro plan w rem hE hplan htr
    simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at hE
    cases plan with
    | nil => cases htr
    | cons u rest =>
      simp only [Ingress.applyBinderTrace, bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at htr
      obtain ⟨⟨t', r1⟩, h1, ⟨b', r2⟩, h2, rfl, rfl⟩ := htr
      have hu : u.allParamsDefined (List.range nl) = true := hplan u (List.mem_cons_self ..)
      have hrest : ∀ ℓ ∈ rest, ℓ.allParamsDefined (List.range nl) = true :=
        fun ℓ hℓ => hplan ℓ (List.mem_cons_of_mem _ hℓ)
      obtain ⟨ht', hr1⟩ := iht rest hE.1.1 hrest h1
      obtain ⟨hb', hr2⟩ := ihb r1 hE.1.2 hr1 h2
      have hpw : (Core.bmeta (Ingress.invPosLevel (List.range nl) u)).pw.paramsDefined
          (List.range nl) = true := by
        rw [invPosLevel_range nl u]
        exact Ix.Kernel.Level.zeronessOf_paramsDefined hu
      exact ⟨by simp [Ix.Kernel.Expr.allLevelParamsDefined, ht', hb', hpw], hr2⟩
  | letE t v b _ iht ihv ihb =>
    intro plan w rem hE hplan htr
    simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at hE
    simp only [Ingress.applyBinderTrace, bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨t', r1⟩, h1, ⟨v', r2⟩, h2, ⟨b', r3⟩, h3, rfl, rfl⟩ := htr
    obtain ⟨ht', hr1⟩ := iht plan hE.1.1 hplan h1
    obtain ⟨hv', hr2⟩ := ihv r1 hE.1.2 hr1 h2
    obtain ⟨hb', hr3⟩ := ihb r2 hE.2 hr2 h3
    exact ⟨by
      have h1' : (b'.instantiate1Lift v' 0).allLevelParamsDefined (List.range nl) = true := by
        have hlift : ∀ (s : Nat) (e : KExpr) (c : Nat),
            e.allLevelParamsDefined (List.range nl) = true →
            (e.liftLooseBVars s c).allLevelParamsDefined (List.range nl) = true := by
          intro s e
          induction e with
          | bvar _ => intro c _; simp only [Ix.Kernel.Expr.liftLooseBVars]; split <;> rfl
          | fvar _ _ _ => intro _ h; exact h
          | sort _ | const _ _ | lit _ => intro _ h; exact h
          | app _ _ ihf iha =>
            intro c h; simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at h
            simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
          | lam _ _ _ iht' ihb' | forallE _ _ _ iht' ihb' =>
            intro c h; simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at h
            simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.allLevelParamsDefined,
              iht' c h.1.1, ihb' (c + 1) h.1.2, h.2]
          | letE _ _ _ _ iht' ihv' ihb' =>
            intro c h; simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at h
            simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.allLevelParamsDefined,
              iht' c h.1.1, ihv' c h.1.2, ihb' (c + 1) h.2]
          | proj _ _ _ ihe => intro c h; exact ihe c h
        have hinst : ∀ (e : KExpr) (c : Nat),
            e.allLevelParamsDefined (List.range nl) = true →
            (e.instantiate1Lift v' c).allLevelParamsDefined (List.range nl) = true := by
          intro e
          induction e with
          | bvar _ =>
            intro c _; simp only [Ix.Kernel.Expr.instantiate1Lift]; split
            · exact hlift c v' 0 hv'
            · split <;> rfl
          | fvar _ _ _ => intro _ h; exact h
          | sort _ | const _ _ | lit _ => intro _ h; exact h
          | app _ _ ihf iha =>
            intro c h; simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at h
            simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.allLevelParamsDefined, ihf c h.1, iha c h.2]
          | lam _ _ _ iht' ihb' | forallE _ _ _ iht' ihb' =>
            intro c h; simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at h
            simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.allLevelParamsDefined,
              iht' c h.1.1, ihb' (c + 1) h.1.2, h.2]
          | letE _ _ _ _ iht' ihv' ihb' =>
            intro c h; simp only [Ix.Kernel.Expr.allLevelParamsDefined, Bool.and_eq_true] at h
            simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.allLevelParamsDefined,
              iht' c h.1.1, ihv' c h.1.2, ihb' (c + 1) h.2]
          | proj _ _ _ ihe => intro c h; exact ihe c h
        exact hinst b' 0 hb'
      exact h1', hr3⟩
  | proj _ _ e ihe =>
    intro plan w rem hE hplan htr
    simp only [Ingress.applyBinderTrace, bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at htr
    obtain ⟨⟨e', r1⟩, h1, rfl, rfl⟩ := htr
    simpa [Ix.Kernel.Expr.allLevelParamsDefined] using ihe plan hE hplan h1

/-- **`CheckedLimAt` on a standalone `.defn` with `d.kind = .defn`** validates `loadedAt`
(including binder metadata) for `d.value` at any blob store `E_b`. -/
theorem checkedLimAt_defnVal_loaded_levelsOk_blob {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {a : _root_.Address} {lim : Option Nat}
    {c : Ixon.Constant} {d : Ixon.Definition}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hrec : recordOf E₀ a = some c) (hci : c.info = .defn d) (hdk : d.kind = .defn)
    (hchk : Claim.CheckedLimAt calls bAddr t a lim) :
    ∀ w, loadedAt t (fun x => E_b.blobs.get? x) c (soloSelf t a) d.lvls.toNat 1 d.value = some w →
      w.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
  have ⟨hnl, hrd⟩ := checkedLimAt_defnVal_levelsOk_blob (E_b := E_b) hS hbd hrec hci hdk hchk
  obtain ⟨h_pre, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk,
    -, -, ⟨ab, rab, hab⟩, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hchk
  subst hab
  obtain ⟨rawBytes, c', hh, ha, hde, htrRes⟩ := Ingress.get_ci_trace_spec rab ev_ld
  have hc_eq : c' = c := record_eq_of_hashed_l hS hsub_ld hrec hh ha hde
  subst hc_eq
  simp only [Ingress.GetCITraceResult, hci] at htrRes
  obtain ⟨blobs, tree, v', -, hbuilt, hld', -, tyPtr, valPtr, hint, planT, planV, hv',
    -, -, -, hpV, -, hlV⟩ := htrRes
  rw [hld'] at hld; injection hld with hv; subst hv; subst hv'
  simp only [Ingress.defnValShape, hdk] at ev_chk
  have hplan_ok : ∀ ℓ ∈ planV, ℓ.allParamsDefined (List.range d.lvls.toNat) = true := by
    match Obs.«KernelCheck::check_const».obs ev_chk with
    | .Defn (ev14 := ev14) (ev311 := ev311) (ev348 := ev348) (hv269 := hv) .. =>
      injection hv with _ _ hl
      injection hl with h1 hl; injection hl with _ hl; injection hl with h3 _
      subst h1 h3
      exact validate_plan_levels hnl hlV (ev14.heap_extends.trans ev311.heap_extends) ev348
    | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
      simp [kciEnum] at hv
    | .Thm (hne521 := hne) .. | .Opaque (hne521 := hne) .. | .Quot (hne521 := hne) ..
    | .Induct_n0 (hne521 := hne) .. | .Induct_other_n0 (hne521 := hne) ..
    | .Induct_other_other (hne521 := hne) ..
    | .Ctor_n0_n0 (hne521 := hne) .. | .Ctor_n0_other (hne521 := hne) ..
    | .Ctor_other_n0 (hne521 := hne) .. | .Ctor_other_other (hne521 := hne) ..
    | .Rec_n0 (hne521 := hne) .. | .Rec_other (hne521 := hne) .. =>
      exact (hne _ rfl rfl).elim
  intro w hload
  unfold loadedAt LoadedReads.canonAnn at hload
  cases hr0 : (exprReader t (fun x => E_b.blobs.get? x) c' id (soloSelf t (ixAddr ab))).read d.value with
  | error _ => rw [hr0] at hload; simp [Except.toOption] at hload
  | ok E_rd =>
    rw [hr0] at hload
    rw [LoadedReads.canonTree_eq hbuilt] at hload
    have h01 : (0 : F) + 1 = 1 := zero_add 1
    rw [h01] at hpV
    simp only [Except.toOption, Option.bind_some, hpV, Option.map_eq_some_iff] at hload
    obtain ⟨⟨w', rem⟩, hap, rfl⟩ := hload
    exact (applyBinderTrace_allLevelParamsDefined E_rd planV (hrd E_rd hr0) hplan_ok hap).1

/-- **`MemberCheckedLimAt` on a definition member `ms[k] = .defn d` with `d.kind = .defn`**
validates `loadedAt` (including binder metadata) for `d.value` at any blob store `E_b`. -/
theorem memberCheckedLimAt_defnVal_loaded_levelsOk_blob {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {d : Ixon.Definition} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.defn d)) (hdk : d.kind = .defn)
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    ∀ w, loadedAt t (fun x => E_b.blobs.get? x) cb (blockSelf t b ms) d.lvls.toNat
      (mutsRoot ms k + 1) d.value = some w →
      w.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
  have ⟨hnl, hrd⟩ := memberCheckedLimAt_defnVal_levelsOk_blob (E_b := E_b) hS hbd hcb hms hk hdk hmc
  have hk56 : k < 72057594037927936 := (memberChecked_unpack hS hbd hcb hms hk hmc).1
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_rep, ⟨bb, rbb, hbb⟩, ev_pa, -, hsub_pa,
    -, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hmc
  subst hbb
  obtain ⟨-, -, -, mc', ba, hget', rba, hba_eq, hh_proj⟩ :=
    Ingress.projection_addr_hashed_spec hmem_rep rbb ev_pa
  obtain ⟨iv, hiv⟩ : ∃ iv, ((k : F)).val = iv := ⟨_, rfl⟩
  rw [hiv] at hget' hba_eq hh_proj
  have hiv' : iv = k := hiv.symm.trans (Ingress.val_cast_u56_ing hk56)
  rw [hiv'] at hget' hba_eq hh_proj
  have hmc_eq : mc' = .defn d := by
    rw [Array.getElem?_toList] at hget'
    exact Option.some.inj (hget'.symm.trans hk)
  subst hmc_eq
  obtain ⟨rawBytes, c_ld, hh_ld, ha_ld, hde_ld, htrRes⟩ := Ingress.get_ci_trace_spec rba ev_ld
  have hX : IxVM.V05.blake3 (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) k (.defn d), #[], #[], #[], #[]⟩) =
      ixAddr ba := hba_eq.symm
  have hbytes_eq : rawBytes = Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) k (.defn d), #[], #[], #[], #[]⟩ :=
    hS.hashed_inj (Core.hashed_mono hsub_ld hh_ld) (Core.hashed_mono hsub_pa hh_proj)
      (ha_ld.trans hX.symm)
  have hwf : IxVM.V05.Ixon.Constant.wireWF (⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) k (.defn d), #[], #[], #[], #[]⟩ :
      Ixon.Constant) := Ingress.projConstant_wireWF_dPrj k.toUInt64 bb
  rw [hbytes_eq, IxVM.V05.Ixon.deConstantExact_serConstant _ hwf] at hde_ld
  injection hde_ld with hc_ld; subst hc_ld
  simp only [Ingress.GetCITraceResult, Core.Specs.Callees.memberProjInfo] at htrRes
  obtain ⟨-, blkBytes, cb', ms', d', blobs, tree, v', hhB, haB, hdeB, hms', hd', -, hbuilt,
    hld', -, tyPtr, valPtr, hint, planT, planV, hv', -, -, -, hpV, -, hlV⟩ := htrRes
  have hcb_eq : cb' = cb := record_eq_of_hashed_l hS hsub_ld hcb hhB haB hdeB
  subst hcb_eq
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst hms_eq
  have hidx_eq : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hidx_eq] at hd' hpV
  rw [Array.getElem?_toList, hk] at hd'
  injection hd' with hd_mc; injection hd_mc with hd_eq; subst hd_eq
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq; subst hv'
  simp only [Ingress.defnValShape, hdk] at ev_chk
  have hplan_ok : ∀ ℓ ∈ planV, ℓ.allParamsDefined (List.range d.lvls.toNat) = true := by
    match Obs.«KernelCheck::check_const».obs ev_chk with
    | .Defn (ev14 := ev14) (ev311 := ev311) (ev348 := ev348) (hv269 := hv) .. =>
      injection hv with _ _ hl
      injection hl with h1 hl; injection hl with _ hl; injection hl with h3 _
      subst h1 h3
      exact validate_plan_levels hnl hlV (ev14.heap_extends.trans ev311.heap_extends) ev348
    | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
      simp [kciEnum] at hv
    | .Thm (hne521 := hne) .. | .Opaque (hne521 := hne) .. | .Quot (hne521 := hne) ..
    | .Induct_n0 (hne521 := hne) .. | .Induct_other_n0 (hne521 := hne) ..
    | .Induct_other_other (hne521 := hne) ..
    | .Ctor_n0_n0 (hne521 := hne) .. | .Ctor_n0_other (hne521 := hne) ..
    | .Ctor_other_n0 (hne521 := hne) .. | .Ctor_other_other (hne521 := hne) ..
    | .Rec_n0 (hne521 := hne) .. | .Rec_other (hne521 := hne) .. =>
      exact (hne _ rfl rfl).elim
  intro w hload
  unfold loadedAt LoadedReads.canonAnn at hload
  cases hr0 : (exprReader t (fun x => E_b.blobs.get? x) cb' id (blockSelf t (ixAddr bb) ms')).read d.value with
  | error _ => rw [hr0] at hload; simp [Except.toOption] at hload
  | ok E_rd =>
    rw [hr0] at hload
    rw [LoadedReads.canonTree_eq hbuilt] at hload
    simp only [Except.toOption, Option.bind_some, mutsRoot, hpV, Option.map_eq_some_iff] at hload
    obtain ⟨⟨w', rem⟩, hap, rfl⟩ := hload
    exact (applyBinderTrace_allLevelParamsDefined E_rd planV (hrd E_rd hr0) hplan_ok hap).1

/-- **Any safe record checked by `UnitCheckedAt`** satisfies `UnitLevelsAndParamsOk` at any blob
store `E_b`. -/
theorem unitCheckedAt_unitLevelsAndParamsOk_blob {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ E_b : Ixon.Env} {a : _root_.Address} {c : Ixon.Constant}
    {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hrec : recordOf E₀ a = some c) (hlogic : InLogic c)
    (hU : UnitCheckedAt calls bAddr t E₀ a lim) :
    UnitLevelsAndParamsOk t E_b a c := by
  rcases hU with hchk | ⟨c', ms', hc', hms', hmem⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hci hdk
      exact checkedLimAt_defnVal_levelsOk_blob hS hbd hrec hci hdk hchk
    · intro ms i d hms _ _
      exact (Claim.checked_not_block hS hrec hms hchk).elim
    · intro ms i ind hms _
      exact (Claim.checked_not_block hS hrec hms hchk).elim
    · intro ms k r hms _
      exact (Claim.checked_not_block hS hrec hms hchk).elim
    · intro d hci hdk
      exact checkedLimAt_defnVal_loaded_levelsOk_blob hS hbd hrec hci hdk hchk
    · intro ms i d hms _ _
      exact (Claim.checked_not_block hS hrec hms hchk).elim
  · have hc_eq : c' = c := Option.some.inj (hc'.symm.trans hrec)
    subst hc_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hci _; rw [hms'] at hci; cases hci
    · intro ms i d hms hi hdk
      have heq : ms = ms' := Ixon.ConstantInfo.muts.inj (hms.symm.trans hms')
      subst heq
      have hi_lt := (Array.getElem?_eq_some_iff.mp hi).1
      exact memberCheckedLimAt_defnVal_levelsOk_blob hS hbd hrec hms hi hdk (hmem i hi_lt)
    · intro ms i ind hms hi
      have heq : ms = ms' := Ixon.ConstantInfo.muts.inj (hms.symm.trans hms')
      subst heq
      have hi_lt := (Array.getElem?_eq_some_iff.mp hi).1
      exact memberCheckedLimAt_ind_levelsOk_blob hS hbd hrec hms hlogic hi (hmem i hi_lt)
    · intro ms k r hms hk
      have heq : ms = ms' := Ixon.ConstantInfo.muts.inj (hms.symm.trans hms')
      subst heq
      have hk_lt := (Array.getElem?_eq_some_iff.mp hk).1
      exact memberCheckedLimAt_recr_levelsOk_blob hS hbd hrec hms hk (hmem k hk_lt)
    · intro d hci _; rw [hms'] at hci; cases hci
    · intro ms i d hms hi hdk
      have heq : ms = ms' := Ixon.ConstantInfo.muts.inj (hms.symm.trans hms')
      subst heq
      have hi_lt := (Array.getElem?_eq_some_iff.mp hi).1
      exact memberCheckedLimAt_defnVal_loaded_levelsOk_blob hS hbd hrec hms hi hdk (hmem i hi_lt)

/-- **Any safe record checked by `UnitCheckedAt`** satisfies `UnitLevelsAndParamsOk`. -/
theorem unitCheckedAt_unitLevelsAndParamsOk {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {a : _root_.Address} {c : Ixon.Constant}
    {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hrec : recordOf E₀ a = some c) (hlogic : InLogic c)
    (hU : UnitCheckedAt calls bAddr t E₀ a lim) :
    UnitLevelsAndParamsOk t E₀ a c :=
  unitCheckedAt_unitLevelsAndParamsOk_blob hS hbd hrec hlogic hU

/-- **Any non-definition, non-block record trivially satisfies `UnitLevelsAndParamsOk`.** -/
theorem unitLevelsAndParamsOk_of_nonUnit {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {a : _root_.Address} {c : Ixon.Constant}
    (hnd : ∀ d, c.info ≠ .defn d) (hnm : ∀ ms, c.info ≠ .muts ms) :
    UnitLevelsAndParamsOk t E₀ a c :=
  ⟨fun d h _ => (hnd d h).elim,
   fun ms _ _ h _ _ => (hnm ms h).elim,
   fun ms _ _ h _ => (hnm ms h).elim,
   fun ms _ _ h _ => (hnm ms h).elim,
   fun d h _ => (hnd d h).elim,
   fun ms _ _ h _ _ => (hnm ms h).elim⟩

end IxVM.Refinement.Binding.FamilyRecon

