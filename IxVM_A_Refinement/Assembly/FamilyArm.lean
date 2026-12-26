import IxVM_A_Refinement.Assembly.NativeBlockReads
import IxVM_A_Refinement.Assembly.TypingSkeleton
import IxVM_A_Refinement.Claim.TopValue
import IxVM_A.Obs.KernelModeled

/-! # Modeled-block and modeled-family arm extraction

The walked check of a member of a safe mutual or nested inductive block takes `check_const`'s
modeled `Induct` arm, which runs `KernelModeled::check_modeled_block(rc, block)` →
`KernelModeled::check_modeled_block_info(rc, block)`. This module provides:

* `ModeledRouteAt`: every observation of `block_is_modeled` at the block in the run answers
  non-zero.
* `ModeledBlockCallAtLim`: `KernelModeled::check_modeled_block_info [rc, B]` observed under a
  role context at `lim : Option Nat`, with its calls in the run.
* `FamilyCallAtLim` / `FamilyCallAt`: `KernelModeled::check_family [rc, B, rb]` observed under a
  role context at `lim` (resp. `some n`), with its calls in the run.
* `check_modeled_block_info_of_block`: unwraps `KernelModeled::check_modeled_block` into its
  single call to `KernelModeled::check_modeled_block_info`.
* `modeledBlockCall_of_member`: extracts `ModeledBlockCallAtLim` from a member check of a safe
  modeled block (`Claim.MemberCheckedLimAt` + `ModeledRouteAt`).
-/

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open Ix.Kernel (ConstantInfo ConstantVal)

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## The modeled route and observed modeled-check calls -/

/-- **A modeled block's record**: a block of inductives at `B`, in Lean's logic, whose member and
constructor projection records the run's store holds. -/
structure FamBlockRecord (E₀ : Ixon.Env) (B : _root_.Address) (cb : Ixon.Constant)
    (ms : Array Ixon.MutConst) : Prop where
  record : recordOf E₀ B = some cb
  muts : cb.info = .muts ms
  indcs : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind
  logic : InLogic cb
  members : ∀ i m, ms[i]? = some m →
    recordOf E₀ (IxVM.V05.memberAddr B i m) = some (memberProjection B i m)
  ctors : ∀ i ind j, ms[i]? = some (.indc ind) → j < ind.ctors.size →
    recordOf E₀ (IxVM.V05.ctorAddr B i j) = some (constructorProjection B i j)

/-- **A family record**: a block of recursors at `rb`, in Lean's logic, whose member projection
records the run's store holds. -/
structure FamRecRecord (E₀ : Ixon.Env) (rb : _root_.Address) (crb : Ixon.Constant)
    (rs : Array Ixon.MutConst) : Prop where
  record : recordOf E₀ rb = some crb
  muts : crb.info = .muts rs
  recrs : ∀ m ∈ rs.toList, ∃ r, m = .recr r
  logic : InLogic crb
  members : ∀ i m, rs[i]? = some m →
    recordOf E₀ (IxVM.V05.memberAddr rb i m) = some (memberProjection rb i m)

/-- **A constant address of the family record holds a projection record of it.** -/
theorem FamRecRecord.constAddr {E₀ : Ixon.Env} {rb : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} (hR : FamRecRecord E₀ rb crb rs) {x : _root_.Address}
    (hx : ConstAddrOf rb crb x) :
    ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = rb := by
  rcases hx with ⟨-, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
  · exact (standalone_not_block hs ⟨rs, hR.muts⟩).elim
  · rw [hR.muts] at hms
    have hrs : rs = ms := Ixon.ConstantInfo.muts.inj hms
    subst hrs
    rcases hxm with h | ⟨ind, j, hind, -, -⟩
    · rw [h]
      exact ⟨_, hR.members i m hm, memberProjection_isProj rb i m,
        ownerOf_memberProjection _ rb i m⟩
    · have hm' : rs.toList[i]? = some m := by simpa only [Array.getElem?_toList] using hm
      obtain ⟨r, hr⟩ := hR.recrs m (List.mem_of_getElem? hm')
      rw [hind] at hr
      cases hr

/-- **The modeled case**: every observation of the circuit's dispatch on the block in the run
answers non-zero (mutual or nested). -/
def ModeledRouteAt (calls : List (Call F)) (B : _root_.Address) : Prop :=
  ∀ (bp r : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
    ObsFn Core.W "KernelModeled::block_is_modeled" [bp] h r h' cs →
    (∀ cl ∈ cs, cl ∈ calls) → Bytes.RepAddressRef Core.addrTy h b bp →
    Core.ixAddr b = B → r ≠ .field 0

/-- **The standalone checked-route block check of the block at `B`**, under a role context at
`lim : Option Nat`: `check_modeled_block_info [rc, B]` observed with calls `cs`, the call and
its calls in the run. -/
def ModeledBlockCallAtLim (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (B : _root_.Address) (lim : Option Nat) (cs : List (Call F)) : Prop :=
  ∃ (h h' : Heap F) (rc xb ta np bnl uo : SourceValue F),
    Claim.RCLimRep t bAddr lim h rc ∧ Core.BaseSeams.addr h xb B ∧
    ObsFn Obs.W "KernelModeled::check_modeled_block_info" [rc, xb] h
      (.tuple [ta, np, bnl, uo]) h' cs ∧
    (⟨"KernelModeled::check_modeled_block_info", [rc, xb], h⟩ : Call F) ∈ calls ∧
    (∀ cl ∈ cs, cl ∈ calls)

/-- **The family check of the block at `B` with the family record at `rb`**, under a role
context at `lim : Option Nat`: `check_family [rc, B, rb]` observed with calls `cs`, the call
and its calls in the run. -/
def FamilyCallAtLim (calls : List (Call F)) (bAddr : _root_.Address) (t : Ix.Kernel.RoleTable)
    (B rb : _root_.Address) (lim : Option Nat) (cs : List (Call F)) : Prop :=
  ∃ (h h' : Heap F) (rc xb xrb r : SourceValue F),
    Claim.RCLimRep t bAddr lim h rc ∧ Core.BaseSeams.addr h xb B ∧ Core.BaseSeams.addr h xrb rb ∧
    ObsFn Obs.W "KernelModeled::check_family" [rc, xb, xrb] h r h' cs ∧
    (⟨"KernelModeled::check_family", [rc, xb, xrb], h⟩ : Call F) ∈ calls ∧
    (∀ cl ∈ cs, cl ∈ calls)

/-- **The family check of the block at `B` with the family record at `rb`**, under a role
context at the group limit `lim : Nat`. -/
def FamilyCallAt (calls : List (Call F)) (bAddr : _root_.Address) (t : Ix.Kernel.RoleTable)
    (B rb : _root_.Address) (lim : Nat) (cs : List (Call F)) : Prop :=
  ∃ (h h' : Heap F) (rc xb xrb r : SourceValue F),
    Claim.RCFullRep t bAddr lim h rc ∧ Core.BaseSeams.addr h xb B ∧ Core.BaseSeams.addr h xrb rb ∧
    ObsFn Obs.W "KernelModeled::check_family" [rc, xb, xrb] h r h' cs ∧
    (⟨"KernelModeled::check_family", [rc, xb, xrb], h⟩ : Call F) ∈ calls ∧
    (∀ cl ∈ cs, cl ∈ calls)

/-! ## `check_modeled_block` → `check_modeled_block_info` -/

/-- **`check_modeled_block` runs `check_modeled_block_info` directly** on `(rc, iblk)`. -/
theorem check_modeled_block_info_of_block {rc iblk r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)}
    (ev : ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, iblk] h r h' calls) :
    ∃ (ta np bnl uo : SourceValue F) (cs : List (Call F)),
      ObsFn Obs.W "KernelModeled::check_modeled_block_info" [rc, iblk] h
        (.tuple [ta, np, bnl, uo]) h' cs ∧
      (⟨"KernelModeled::check_modeled_block_info", [rc, iblk], h⟩ : Call F) ∈ calls ∧
      ∀ cl ∈ cs, cl ∈ calls := by
  cases Obs.«KernelModeled::check_modeled_block».obs ev with
  | run m_out cs_info ta np bnl uo ev_info hr hm hc =>
    subst hm
    refine ⟨ta, np, bnl, uo, cs_info, ev_info, ?_, ?_⟩
    · rw [hc]; simp
    · intro cl hcl; rw [hc]; simp [hcl]

/-! ## Extracting `check_modeled_block_info` from a walked member check -/

section Arm

variable {t : Ix.Kernel.RoleTable} {calls : List (Call F)} {E₀ : Ixon.Env}
  {bAddr B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
  {ind : Ixon.Inductive} {k : Nat} {lim : Option Nat}

/-- **The standalone block check a modeled block's arm ran.** The walk's check of member `k` of
the safe modeled block at `B`, at limit `lim`, ran `check_modeled_block_info [rc, B]` under a
role context at `lim`, with its calls in the run. -/
theorem modeledBlockCall_of_member (hbound : Bounded calls) (hS : LoadedReads.RunStore calls E₀)
    (hrecB : recordOf E₀ B = some cb) (hmuts : cb.info = .muts ms) (hlogic : InLogic cb)
    (hk : ms[k]? = some (.indc ind))
    (hrecP : recordOf E₀ (IxVM.V05.memberAddr B k (.indc ind)) = some (memberProjection B k (.indc ind)))
    (hchk : Claim.MemberCheckedLimAt calls bAddr t B ms k lim)
    (hmod : ModeledRouteAt calls B) :
    ∃ cs, ModeledBlockCallAtLim calls bAddr t B lim cs := by
  obtain ⟨h_pre, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_ld, cs_chk,
    hrc_pre, hrc_m, ha_pre, ha_m, ev_ld, _hcl_ld, hsub_ld, hld, ev_chk, _hcl_chk, hsub_chk⟩ :=
    memberCheckedLimAt_checkedLimAt (mc := .indc ind) hbound hchk hk
  obtain ⟨a', ha'_ref, ha'_eq⟩ := ha_pre
  have hbound_ld : Bounded cs_ld := RomBound.bounded_mono hbound hsub_ld
  obtain ⟨-, bytes, E_ld, hhash, hblake, hload_ld, hL1⟩ :=
    Ingress.get_ci_loadedRecords_spec hbound_ld ha'_ref ev_ld
  rw [ha'_eq] at hblake
  have hrecP' : Ix.Cert.recordAt E₀ (IxVM.V05.memberAddr B k (.indc ind)) =
      some (memberProjection B k (.indc ind)) :=
    (hS.recordOf_eq_recordAt _).symm.trans hrecP
  have hrecB' : Ix.Cert.recordAt E₀ B = some cb :=
    (hS.recordOf_eq_recordAt _).symm.trans hrecB
  obtain ⟨-, -, v', hld', hraw⟩ :=
    LoadedReads.loadedRecords_record hS hsub_ld hhash hblake hL1 hrecP'
  have hvv : v' = v := Except.ok.inj (hld'.symm.trans hld)
  subst hvv
  have hinfo : (memberProjection B k (.indc ind)).info = .iPrj ⟨k.toUInt64, B⟩ := rfl
  unfold Ingress.RawCIRep at hraw
  rw [hinfo] at hraw
  obtain ⟨-, lcB, cb', ms', ind', blobs, hgetB, -, -, hexB, -, hcb', hms', -, raw⟩ := hraw
  obtain ⟨hhB, haB⟩ := hload_ld.1 _ lcB hgetB
  have hcb_eq : cb' = cb := hS.record_eq hrecB' (Core.hashed_mono hsub_ld hhB) haB hexB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
  subst ms'
  obtain ⟨-, -, -, -, -, tyPtr, blkPtr, b, hb_eq, hbp_m, hv, -⟩ := raw
  subst hv
  have hsafe : ind'.isUnsafe = false := by
    have hl := hlogic
    simp only [IxVM.Consistency.InLogic, hmuts] at hl
    exact (hl (.indc ind') (List.mem_of_getElem? hms')).1
  simp only [Ingress.repBoolField, hsafe, Bool.false_eq_true, ↓reduceIte] at ev_chk
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
  | .Axiom_other_other (hv37 := hv) ..
  | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
  | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) ..
  | .Ctor_other_other (hv1989 := hv) ..
  | .Rec_n0 (hv2727 := hv) .. | .Rec_other (hv2727 := hv) .. =>
    injection hv with _ htag _; exact absurd htag (by decide)
  | .Induct_n0 (m2 := m2) (x_ind_block := xblk)
      (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1396 := m1396) (m1427 := m1427) (m1440 := m1440) (m1470 := m1470)
      (cs1503 := cs_mod)
      (ev14 := ev_iu) (hv1240 := hv_ind) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := ev_mod) (hc1634 := hc) .. =>
    injection hv_ind with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with hblk _
    subst hblk
    have e_1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc m1283 _
    have e_1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc m1376 _
    have e_1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc m1333 _
    have e_to_1470 : Heap.Extends m_chk m1470 :=
      ev_iu.heap_extends.trans (ev_ws.heap_extends.trans
        (e_1376.trans (e_1354.trans (ev_emb.heap_extends.trans
          (e_1427.trans (ev_es.heap_extends.trans (ev_saf.heap_extends.trans
            ev_mk.heap_extends)))))))
    have hbp := Bytes.repAddressRef_heapMono₂ Core.addrTy e_to_1470 hbp_m
    exact absurd rfl (hmod _ _ _ _ _ b ev_mod
      (fun cl hcl => hsub_chk cl (by rw [hc]; simp [hcl])) hbp hb_eq)
  | .Induct_other_other (hv1240 := hv_ind) (hne1975 := hne_u) .. =>
    injection hv_ind with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with hiu _
    exact absurd hiu.symm hne_u
  | .Induct_other_n0 (m2 := m2) (x_ind_block := xblk)
      (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1396 := m1396) (m1427 := m1427) (m1440 := m1440) (m1470 := m1470)
      (m1492 := m1492) (m1749 := m1701) (m1793 := m1745) (m1841 := m1793)
      (m1854 := m1806) (cs1955 := cs_mb)
      (ev14 := ev_iu) (hv1240 := hv_ind) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := ev_mod) (ev1663 := ev_role)
      (ev1711 := ev_fa) (ev1759 := ev_tele)
      (hm1849 := hm1793) (ev1805 := ev_rsl) (ev1866 := ev_mc) (ev1957 := ev_mb)
      (hc1974 := hc) .. =>
    injection hv_ind with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with hblk _
    subst hblk
    have e_1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc m1283 _
    have e_1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc m1376 _
    have e_1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc m1333 _
    have e_1793 : Heap.Extends m1701 m1793 := by rw [hm1793]; exact Heap.Extends.snoc m1701 _
    have e_to_1806 : Heap.Extends m_chk m1806 :=
      ev_iu.heap_extends.trans (ev_ws.heap_extends.trans
        (e_1376.trans (e_1354.trans (ev_emb.heap_extends.trans
          (e_1427.trans (ev_es.heap_extends.trans (ev_saf.heap_extends.trans
            (ev_mk.heap_extends.trans (ev_mod.heap_extends.trans
              (ev_role.heap_extends.trans
                (ev_fa.heap_extends.trans (ev_tele.heap_extends.trans
                  (e_1793.trans (ev_rsl.heap_extends.trans ev_mc.heap_extends))))))))))))))
    have hsub_mb : ∀ cl ∈ cs_mb, cl ∈ calls := fun cl hcl =>
      hsub_chk cl (by rw [hc]; simp [hcl])
    obtain ⟨ta, np, bnl, uo, cs_info, ev_info, hcl_info, hsub_info⟩ :=
      check_modeled_block_info_of_block ev_mb
    refine ⟨cs_info, m1806, _, rc, blkPtr, ta, np, bnl, uo,
      Claim.RCLimRep.mono e_to_1806 hrc_m,
      ⟨b, Bytes.repAddressRef_heapMono₂ Core.addrTy e_to_1806 hbp_m, hb_eq⟩,
      ev_info, hsub_mb _ hcl_info, fun cl hcl => hsub_mb cl (hsub_info cl hcl)⟩

end Arm

end IxVM.Refinement.Typing
