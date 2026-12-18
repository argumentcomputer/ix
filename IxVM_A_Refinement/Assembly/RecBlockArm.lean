import IxVM_A_Refinement.Assembly.Closure
import IxVM_A_Refinement.Assembly.FamilyArm
import IxVM_A_Refinement.Binding.FamilyOf
import IxVM_A_Refinement.Claim.TopCheckFacts
import IxVM_A_Refinement.Claim.TopProj
import IxVM_A_Refinement.Core.SpineChain
import IxVM_A_Refinement.Ingress.Ingress
import IxVM_A.Obs.Convert
import IxVM_A.Obs.Ingress
import IxVM_A.Obs.KernelCheck
import IxVM_A.Obs.KernelModeled
import IxVM_A.Obs.KernelTypes

/-! # Recursor-block arm extraction (`check_const` on `.rPrj` → `check_family`)

Proves that every checked recursor-projection member of a `.muts` block of recursors takes the
modeled `Rec_other` arm of `KernelCheck::check_const`, invoking `KernelModeled::check_family` on
the family's inductive block and recursor block:

* `IndBlock` / `RecBlock`: non-empty inductive and recursor block predicates;
* `motiveCarrierAt_usedRef`: the head constant of a recursor's motive carrier is a used reference
  of its block record;
* `get_ci_rprj_raw_uncond`, `get_ci_of_rec_raw_uncond`, `rec_family_block_spec`,
  `rec_family_block_det`: raw conversion and motive-0 carrier extraction for `rec_family_block`;
* `rprj_check_const_rec_other`: `KernelCheck::check_const` on any `.rPrj ⟨idx, a⟩` closes
  `Rec_n0` by contradiction (`is_muts_block` forces `a = parent_blk`, impossible since `a` has
  only `.recr` members while `parent_blk` has an `.indc` member) and returns `FamilyCallAtLim`
  together with `UsedRef E₀ a t0` for an `.iPrj` of the inductive block `ib`.
-/

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement.Core
open IxVM.Refinement.Obs
open IxVM.Consistency
open IxVM_A (F)

set_option linter.unusedVariables false

/-! ## Block kinds -/

/-- **A non-empty block of inductive types.** -/
def IndBlock (E₀ : Ixon.Env) (B : _root_.Address) : Prop :=
  ∃ cb ms, recordOf E₀ B = some cb ∧ cb.info = .muts ms ∧ 0 < ms.size ∧
    ∀ m ∈ ms.toList, ∃ ind, m = Ixon.MutConst.indc ind

/-- **A non-empty block of recursors.** -/
def RecBlock (E₀ : Ixon.Env) (A : _root_.Address) : Prop :=
  ∃ c rs, recordOf E₀ A = some c ∧ c.info = .muts rs ∧ 0 < rs.size ∧
    ∀ m ∈ rs.toList, ∃ r, m = Ixon.MutConst.recr r

theorem muts_indc_recr_absurd {ms : Array Ixon.MutConst} (hpos : 0 < ms.size)
    (hi : ∀ m ∈ ms.toList, ∃ ind, m = Ixon.MutConst.indc ind)
    (hr : ∀ m ∈ ms.toList, ∃ r, m = Ixon.MutConst.recr r) : False := by
  have h0 : ms[0]? = some ms[0] := Array.getElem?_eq_getElem hpos
  have h0' : ms.toList[0]? = some ms[0] := by simpa only [Array.getElem?_toList] using h0
  have hmem : ms[0] ∈ ms.toList := List.mem_of_getElem? h0'
  obtain ⟨ind, e1⟩ := hi _ hmem
  obtain ⟨r, e2⟩ := hr _ hmem
  rw [e1] at e2
  cases e2

/-- A non-empty block of recursors is no block of inductive types. -/
theorem RecBlock.not_indBlock {E₀ : Ixon.Env} {A : _root_.Address} (hr : RecBlock E₀ A) :
    ¬ IndBlock E₀ A := by
  rintro ⟨cb, ms, hcb, hms, hpos, hall⟩
  obtain ⟨c, rs, hc, hrs, -, hallr⟩ := hr
  have e : c = cb := Option.some.inj (hc.symm.trans hcb)
  subst e
  have e' : rs = ms := Ixon.ConstantInfo.muts.inj (hrs.symm.trans hms)
  subst e'
  exact muts_indc_recr_absurd hpos hall hallr

/-! ## `motiveCarrierAt` yields a used reference of the family record -/

private def CarrierExprRefsIn (c : Ixon.Constant) (e : Ixon.Expr) : Prop :=
  ∀ i ∈ BaseSeams.exprRefIdxs e, i ∈ BaseSeams.usedRefIdxs c

private theorem carrierExprRefsIn_sharing (c : Ixon.Constant) {i : Nat} {e : Ixon.Expr}
    (h : c.sharing[i]? = some e) : CarrierExprRefsIn c e := by
  intro j hj
  unfold BaseSeams.usedRefIdxs
  apply List.mem_append_left
  rw [List.mem_flatMap]
  refine ⟨e, ?_, hj⟩
  have hL : c.sharing.toList[i]? = some e := by rw [Array.getElem?_toList]; exact h
  exact List.mem_of_getElem? hL

private theorem carrierExprRefsIn_unshare (c : Ixon.Constant) :
    ∀ (k : Nat) (e : Ixon.Expr),
      CarrierExprRefsIn c e → CarrierExprRefsIn c (Binding.FamilyOf.unshare c k e)
  | 0, _, h => h
  | k + 1, .share i, _ => by
    unfold Binding.FamilyOf.unshare
    cases hs : c.sharing[i.toNat]? with
    | none => intro j hj; cases hj
    | some e' => exact carrierExprRefsIn_unshare c k e' (carrierExprRefsIn_sharing c hs)
  | _ + 1, .sort _, h | _ + 1, .var _, h | _ + 1, .ref _ _, h | _ + 1, .recur _ _, h
  | _ + 1, .prj _ _ _, h | _ + 1, .str _, h | _ + 1, .nat _, h | _ + 1, .app _ _, h
  | _ + 1, .lam _ _, h | _ + 1, .all _ _, h | _ + 1, .letE _ _ _ _ _, h => h

private theorem carrierExprRefsIn_node (c : Ixon.Constant) {e : Ixon.Expr}
    (h : CarrierExprRefsIn c e) : CarrierExprRefsIn c (Binding.FamilyOf.node c e) :=
  carrierExprRefsIn_unshare c (c.sharing.size + 1) e h

private theorem carrierExprRefsIn_peel (c : Ixon.Constant) :
    ∀ (n : Nat) {e e' : Ixon.Expr},
      CarrierExprRefsIn c e → Binding.FamilyOf.peel c n e = some e' → CarrierExprRefsIn c e'
  | 0, _, _, h, hp => by cases hp; exact h
  | n + 1, e, _, h, hp => by
    unfold Binding.FamilyOf.peel at hp
    have hn := carrierExprRefsIn_node c h
    cases hnd : Binding.FamilyOf.node c e with
    | all d b =>
      rw [hnd] at hp hn
      exact carrierExprRefsIn_peel c n (fun j hj => hn j (List.mem_append_right _ hj)) hp
    | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _
    | letE _ _ _ _ _ | share _ =>
      rw [hnd] at hp; cases hp

private theorem carrierExprRefsIn_domOf (c : Ixon.Constant) {e d : Ixon.Expr}
    (h : CarrierExprRefsIn c e) (hd : Binding.FamilyOf.domOf c e = some d) :
    CarrierExprRefsIn c d := by
  unfold Binding.FamilyOf.domOf at hd
  have hn := carrierExprRefsIn_node c h
  cases hnd : Binding.FamilyOf.node c e with
  | all d' b =>
    rw [hnd] at hd hn
    cases hd
    exact fun j hj => hn j (List.mem_append_left _ hj)
  | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _
  | letE _ _ _ _ _ | share _ =>
    rw [hnd] at hd; cases hd

private theorem carrierExprRefsIn_lastDom (c : Ixon.Constant) :
    ∀ (n : Nat) {e d : Ixon.Expr},
      CarrierExprRefsIn c e → Binding.FamilyOf.lastDom c n e = some d → CarrierExprRefsIn c d
  | 0, _, _, _, hl => by simp [Binding.FamilyOf.lastDom] at hl
  | n + 1, e, d, h, hl => by
    unfold Binding.FamilyOf.lastDom at hl
    have hn := carrierExprRefsIn_node c h
    split at hl
    · rename_i d' b hnd
      rw [hnd] at hn
      split at hl
      · exact carrierExprRefsIn_lastDom c n (fun j hj => hn j (List.mem_append_right _ hj)) hl
      · cases hl
        exact fun j hj => hn j (List.mem_append_left _ hj)
    · cases hl

private theorem carrierExprRefsIn_spineHead (c : Ixon.Constant) :
    ∀ (n : Nat) (e : Ixon.Expr),
      CarrierExprRefsIn c e → CarrierExprRefsIn c (Binding.FamilyOf.spineHead c n e)
  | 0, e, h => carrierExprRefsIn_node c h
  | n + 1, e, h => by
    unfold Binding.FamilyOf.spineHead
    have hn := carrierExprRefsIn_node c h
    cases hnd : Binding.FamilyOf.node c e with
    | app f a =>
      rw [hnd] at hn
      exact carrierExprRefsIn_spineHead c n f (fun j hj => hn j (List.mem_append_left _ hj))
    | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | lam _ _ | all _ _
    | letE _ _ _ _ _ | share _ =>
      rw [hnd] at hn; exact hn

/-- **The head constant of a recursor's motive carrier is a used reference of its block record.** -/
theorem motiveCarrierAt_usedRef {E₀ : Ixon.Env} {rb a : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} {k i n : Nat} {r : Ixon.Recursor}
    (hrec : recordOf E₀ rb = some crb) (hmuts : crb.info = .muts rs)
    (hr : rs[k]? = some (.recr r))
    (hmot : Binding.FamilyOf.motiveCarrierAt crb r i n = some a) :
    UsedRef E₀ rb a := by
  have htyp : CarrierExprRefsIn crb r.typ := by
    intro j hj
    unfold BaseSeams.usedRefIdxs
    rw [hmuts]
    apply List.mem_append_right
    rw [List.mem_flatMap]
    refine ⟨.recr r, ?_, List.mem_append_left _ hj⟩
    have hL : rs.toList[k]? = some (.recr r) := by rw [Array.getElem?_toList]; exact hr
    exact List.mem_of_getElem? hL
  unfold Binding.FamilyOf.motiveCarrierAt at hmot
  cases hp : Binding.FamilyOf.peel crb (r.params.toNat + i) r.typ with
  | none => rw [hp] at hmot; simp at hmot
  | some e =>
    rw [hp] at hmot
    dsimp only [bind, Option.bind] at hmot
    cases hd : Binding.FamilyOf.domOf crb e with
    | none => rw [hd] at hmot; simp at hmot
    | some m =>
      rw [hd] at hmot
      dsimp only [bind, Option.bind] at hmot
      cases hl : Binding.FamilyOf.lastDom crb n m with
      | none => rw [hl] at hmot; simp at hmot
      | some d =>
        rw [hl] at hmot
        dsimp only [bind, Option.bind] at hmot
        have hsp := carrierExprRefsIn_spineHead crb n d
          (carrierExprRefsIn_lastDom crb n
            (carrierExprRefsIn_domOf crb (carrierExprRefsIn_peel crb _ htyp hp) hd) hl)
        unfold Binding.FamilyOf.refHeadAt at hmot
        cases hsh : Binding.FamilyOf.spineHead crb n d with
        | ref idx _ =>
          rw [hsh] at hmot hsp
          refine ⟨crb, idx.toNat, hrec, ?_, hmot⟩
          rw [← Assembly.usedRefIdxs_eq]
          exact hsp idx.toNat (List.mem_singleton_self _)
        | sort _ | var _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _ | all _ _
        | letE _ _ _ _ _ | share _ =>
          rw [hsh] at hmot; cases hmot

/-! ## Unconditional raw conversion of a recursor projection -/

theorem val_cast_lt_u56 {n : Nat} (hn : n < 72057594037927936) :
    ((n : F)).val = n := by
  have hlt : n < Aiur.Library.U32.Goldilocks.modulus := by
    change n < 18446744069414584321
    omega
  change (n : ZMod Aiur.Library.U32.Goldilocks.modulus).val = n
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem get_ci_rprj_raw_uncond {b : Bytes.Address} {idx : F}
    {x_block_addr r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    (hb : Bytes.RepAddressRef Core.addrTy h b x_block_addr)
    (ev : ObsFn Obs.W "Ingress::get_ci_rprj" [x_block_addr, .field idx] h r h' calls) :
    Heap.Extends h h' ∧
      idx.val < 72057594037927936 ∧
      ∃ (blkBytes : ByteArray) (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
        (rc : Ixon.Recursor) (blobs : List (_root_.Address × ByteArray)) (v : SourceValue F),
        Hashed calls blkBytes ∧
        _root_.Address.blake3Pure blkBytes = Core.ixAddr b ∧
        Ixon.deConstantExact blkBytes = .ok cb ∧
        cb.info = .muts ms ∧
        ms.toList[idx.val]? = some (.recr rc) ∧
        loadValue h' r = .ok v ∧
        Ingress.RawRecrValRep cb.refs.toList (Ingress.blockRecurAddrs (Core.ixAddr b) ms.toList)
          cb.univs.toList cb.sharing.toList blobs h' rc (Core.ixAddr b) idx.val v := by
  obtain ⟨m2, cs12, x_sharing, x_refs, x_univs, x_binders, x_members,
      m86, cs96, x_r, v136, m137, cs147, v166, m167, cs174,
      v184, v185, m236, cs244, m256, cs264,
      ev14, ev98, ev149, he170, hm169, ev246, ev266, ev176, hc283⟩ :=
    Obs.«Ingress::get_ci_rprj».obs ev
  obtain ⟨ext1, blkList, cb, hlen_blk, hhash_blk, haddr_blk, hexact_blk, -,
      -, -, -, hbd32, -, cRep⟩ :=
    Ingress.load_verified_constant_decode_bounded hb ev14
  obtain ⟨infoVal, shPtr, rfPtr, unPtr, bdPtr, hc_eq, hinfo, hsh, hrf, hun, hbd⟩ := cRep
  simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
  rcases hc_eq with ⟨_, _, hinfo_eq, hsh_eq, hrf_eq, hun_eq, hbd_eq⟩
  subst infoVal shPtr rfPtr unPtr bdPtr
  obtain ⟨ms, hcb_info, hms⟩ := Ingress.repConstantInfo_muts_inv hinfo
  obtain ⟨hm86, hidx_lt_ms, mc, hmc_get, hmc_rep⟩ := Ingress.muts_member_at_spec hms ev98
  subst m86
  have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound ⟨blkList.toArray⟩ cb hexact_blk
  have hms_le := Claim.muts_size_le hcb_info
  have hidx56 : idx.val < 72057594037927936 := by
    simp only [ByteArray.size, List.size_toArray] at hres
    rw [Array.length_toList] at hidx_lt_ms
    omega
  have hrecr : ∃ rc : Ixon.Recursor, mc = .recr rc ∧ Ingress.RepRecursor m2 rc x_r := by
    cases mc with
    | recr rc =>
      obtain ⟨rv, hrv_eq, hrv⟩ := hmc_rep
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hrv_eq
      rcases hrv_eq with ⟨_, _, rfl⟩
      exact ⟨rc, rfl, hrv⟩
    | defn _ => obtain ⟨dv, hdv, _⟩ := hmc_rep; simp at hdv
    | indc _ => obtain ⟨iv, hiv, _⟩ := hmc_rep; simp at hiv
  obtain ⟨rc, rfl, hrc_rep⟩ := hrecr
  have hb2 := Bytes.repAddressRef_heapMono₂ Core.addrTy ext1 hb
  obtain ⟨ext2, hrecs⟩ := Ingress.build_recur_addrs_ixon_spec hms hb2 ev149
  obtain ⟨ext3, htbl⟩ := Ingress.binder_table_spec (hbd.mono Deserialize.repBinderBlock_heapMono₂ ext2) hbd32 ev246
  have ext23 := ext2.trans ext3
  obtain ⟨_, _, hm256⟩ := Ingress.muts_root_offset_spec (hms.mono Ingress.repMutConst_heapMono₂ ext23) ev266
  subst m256
  have ev176' : ObsFn Obs.W "Convert::convert_recursor"
      [x_r, x_block_addr, .field ((idx.val : Nat) : F), x_sharing, x_refs, v136,
       x_univs, v184, v185] m236 v166 m167 cs174 := by
    rwa [ZMod.natCast_zmod_val idx]
  obtain ⟨ext4, blobs, -, hraw⟩ :=
    Ingress.convert_recursor_spec
      (hrc_rep.mono ext23)
      ((Ingress.core_to_repIxonAddressRef hb2).mono ext23)
      hidx56
      (Deserialize.RepShareVec.mono ext23 hsh)
      (hrf.mono Ingress.repIxonAddressRef_heapMono₂ ext23)
      (hrecs.mono Ingress.repIxonAddressRef_heapMono₂ ext3)
      (hun.mono Deserialize.repUnivPtr_heapMono₂ ext23)
      htbl ev176'
  rw [he170, hm169]
  have ext_snoc := Heap.Extends.snoc m167 v166
  exact ⟨(((ext1.trans ext23).trans ext4).trans ext_snoc), hidx56,
    ⟨blkList.toArray⟩, cb, ms, rc, blobs, v166,
    Core.hashed_mono (by rw [hc283]; intro x hx; simp [hx]) hhash_blk,
    haddr_blk, hexact_blk, hcb_info, hmc_get,
    Claim.loadValue_snoc_self m167 v166,
    hraw.mono ext_snoc (fun _ hm => hm)⟩

/-! ## Subexpression relation and raw-expression bridge -/

/-- Structural subexpression reachability along `Forall` (domain or body) and `App` (function)
edges in a converted `KExprNode` heap. -/
inductive KExprSub (h : Heap F) : SourceValue F → SourceValue F → Prop where
  | refl (p : SourceValue F) : KExprSub h p p
  | forallDom {p d b bi q : SourceValue F} :
      loadValue h p = .ok (.construct "KernelTypes::KExprNode" "Forall" [d, b, bi]) →
      KExprSub h d q → KExprSub h p q
  | forallBody {p d b bi q : SourceValue F} :
      loadValue h p = .ok (.construct "KernelTypes::KExprNode" "Forall" [d, b, bi]) →
      KExprSub h b q → KExprSub h p q
  | appFn {p f a q : SourceValue F} :
      loadValue h p = .ok (.construct "KernelTypes::KExprNode" "App" [f, a]) →
      KExprSub h f q → KExprSub h p q

theorem KExprSub.mono {h h' : Heap F} (ext : Heap.Extends h h') {p q : SourceValue F}
    (hs : KExprSub h p q) : KExprSub h' p q := by
  induction hs with
  | refl p => exact .refl p
  | forallDom ld _ ih => exact .forallDom (Ingress.loadValue_extend ext ld) ih
  | forallBody ld _ ih => exact .forallBody (Ingress.loadValue_extend ext ld) ih
  | appFn ld _ ih => exact .appFn (Ingress.loadValue_extend ext ld) ih

theorem KExprSub.trans {h : Heap F} {p q r : SourceValue F}
    (h1 : KExprSub h p q) (h2 : KExprSub h q r) : KExprSub h p r := by
  induction h1 with
  | refl _ => exact h2
  | forallDom ld _ ih => exact .forallDom ld (ih h2)
  | forallBody ld _ ih => exact .forallBody ld (ih h2)
  | appFn ld _ ih => exact .appFn ld (ih h2)

private theorem rawConvExpr_unshare {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)}
    {h : Heap F} {bound : Nat} {e : Ixon.Expr} {kp : SourceValue F} :
    Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp →
    ∀ k, (bound ≤ k ∨ c.sharing.size ≤ k) →
      ∃ b', Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b'
        (Binding.FamilyOf.unshare c k e) kp ∧
        (∀ i, Binding.FamilyOf.unshare c k e ≠ .share i)
  | .share (idx := idx) (s := s) hidx hsh rs, k, hk => by
    have hlt_sz : idx.toNat < c.sharing.size := by
      have := (List.getElem?_eq_some_iff.mp hsh).1
      simpa only [Array.length_toList] using this
    have hlt_k : idx.toNat < k := by rcases hk with h1 | h2 <;> omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hget : c.sharing[idx.toNat]? = some s := by simpa only [Array.getElem?_toList] using hsh
    simp only [Binding.FamilyOf.unshare, hget]
    exact rawConvExpr_unshare rs k' (Or.inl (by omega))
  | r@(.var ..), k, _ | r@(.sort ..), k, _ | r@(.ref ..), k, _ | r@(.recur ..), k, _
  | r@(.prj ..), k, _ | r@(.str ..), k, _ | r@(.nat ..), k, _
  | r@(.app ..), k, _ | r@(.lam ..), k, _ | r@(.all ..), k, _ | r@(.letE ..), k, _ => by
    cases k <;> exact ⟨_, r, fun _ h => by cases h⟩

private theorem rawConvExpr_node {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)}
    {h : Heap F} {bound : Nat} {e : Ixon.Expr} {kp : SourceValue F}
    (raw : Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp) :
    ∃ b', Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b'
      (Binding.FamilyOf.node c e) kp ∧
      (∀ i, Binding.FamilyOf.node c e ≠ .share i) :=
  rawConvExpr_unshare raw (c.sharing.size + 1) (Or.inr (Nat.le_succ _))

theorem rawConvExpr_forall_inv {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)}
    {h : Heap F} {bound : Nat} {e : Ixon.Expr} {kp d b bi : SourceValue F}
    (raw : Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp)
    (ld : loadValue h kp = .ok (.construct "KernelTypes::KExprNode" "Forall" [d, b, bi])) :
    ∃ b' ed eb, Binding.FamilyOf.node c e = .all ed eb ∧
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b' ed d ∧
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b' eb b := by
  obtain ⟨b', raw', hns⟩ := rawConvExpr_node raw
  generalize he' : Binding.FamilyOf.node c e = e' at raw' hns
  cases raw' with
  | all _ rt rb cell =>
    have hxs := (Core.load_cell cell ld).2
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl⟩ := hxs
    exact ⟨b', _, _, rfl, rt, rb⟩
  | share _ _ _ => exact (hns _ rfl).elim
  | var _ cell | sort _ _ _ cell | ref _ _ _ _ _ _ cell | recur _ _ _ _ _ _ cell
  | prj _ _ _ _ _ _ cell | str _ _ _ _ _ cell | nat _ _ _ _ _ _ _ cell
  | app _ _ cell | lam _ _ _ cell | letE _ _ _ cell =>
    exact (Core.load_cell_ne cell ld (by decide)).elim

private theorem rawConvExpr_not_forall_inv {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {kp v : SourceValue F}
    (raw : Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp)
    (ld : loadValue h kp = .ok v)
    (hne : ∀ vs : List (SourceValue F), vs.length = 3 →
      v ≠ .construct "KernelTypes::KExprNode" "Forall" vs) :
    ∀ ed eb, Binding.FamilyOf.node c e ≠ .all ed eb := by
  obtain ⟨b', raw', hns⟩ := rawConvExpr_node raw
  generalize he' : Binding.FamilyOf.node c e = e' at raw' hns
  cases raw' with
  | all _ _ _ cell =>
    rw [Core.loadValue_enum_cell cell] at ld
    exact fun _ _ _ => hne [_, _, _] rfl (Except.ok.inj ld).symm
  | share _ _ _ => exact (hns _ rfl).elim
  | var _ _ | sort _ _ _ _ | ref _ _ _ _ _ _ _ | recur _ _ _ _ _ _ _
  | prj _ _ _ _ _ _ _ | str _ _ _ _ _ _ | nat _ _ _ _ _ _ _ _
  | app _ _ _ | lam _ _ _ _ | letE _ _ _ _ =>
    intro _ _ he; cases he

private theorem rawConvExpr_app_inv {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)}
    {h : Heap F} {bound : Nat} {e : Ixon.Expr} {kp f a : SourceValue F}
    (raw : Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp)
    (ld : loadValue h kp = .ok (.construct "KernelTypes::KExprNode" "App" [f, a])) :
    ∃ b' ef ea, Binding.FamilyOf.node c e = .app ef ea ∧
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b' ef f ∧
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b' ea a := by
  obtain ⟨b', raw', hns⟩ := rawConvExpr_node raw
  generalize he' : Binding.FamilyOf.node c e = e' at raw' hns
  cases raw' with
  | app rf ra cell =>
    have hxs := (Core.load_cell cell ld).2
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    exact ⟨b', _, _, rfl, rf, ra⟩
  | share _ _ _ => exact (hns _ rfl).elim
  | var _ cell | sort _ _ _ cell | ref _ _ _ _ _ _ cell | recur _ _ _ _ _ _ cell
  | prj _ _ _ _ _ _ cell | str _ _ _ _ _ cell | nat _ _ _ _ _ _ _ cell
  | lam _ _ _ cell | all _ _ _ cell | letE _ _ _ cell =>
    exact (Core.load_cell_ne cell ld (by decide)).elim

theorem rawConvExpr_const_inv_any {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)}
    {h : Heap F} {bound : Nat} {e : Ixon.Expr} {kp x_c w : SourceValue F}
    (raw : Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp)
    (ld : loadValue h kp = .ok (.construct "KernelTypes::KExprNode" "Const" [x_c, w])) :
    (∃ rIdx uIdxs a d, Binding.FamilyOf.node c e = .ref rIdx uIdxs ∧
      c.refs[rIdx.toNat]? = some a ∧ Core.ixAddr d = a ∧
      Bytes.RepAddressRef Core.addrTy h d x_c) ∨
    (∃ recIdx uIdxs a d, Binding.FamilyOf.node c e = .recur recIdx uIdxs ∧
      recurAddrs[recIdx.toNat]? = some a ∧ Core.ixAddr d = a ∧
      Bytes.RepAddressRef Core.addrTy h d x_c) := by
  obtain ⟨b', raw', hns⟩ := rawConvExpr_node raw
  generalize he' : Binding.FamilyOf.node c e = e' at raw' hns
  cases raw' with
  | ref _ href hd ra _ _ cell =>
    have hxs := (Core.load_cell cell ld).2
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    exact Or.inl ⟨_, _, _, _, rfl, by simpa only [Array.getElem?_toList] using href, hd, ra⟩
  | recur _ hrec hd ra _ _ cell =>
    have hxs := (Core.load_cell cell ld).2
    simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    exact Or.inr ⟨_, _, _, _, rfl, hrec, hd, ra⟩
  | share _ _ _ => exact (hns _ rfl).elim
  | var _ cell | sort _ _ _ cell | prj _ _ _ _ _ _ cell | str _ _ _ _ _ cell
  | nat _ _ _ _ _ _ _ cell | app _ _ cell | lam _ _ _ cell | all _ _ _ cell | letE _ _ _ cell =>
    exact (Core.load_cell_ne cell ld (by decide)).elim

theorem rawConvExpr_const_inv {c : Ixon.Constant} {blobs : List (_root_.Address × ByteArray)}
    {h : Heap F} {bound : Nat} {e : Ixon.Expr} {kp x_c w : SourceValue F}
    (raw : Ingress.RawConvExpr c.refs.toList [] c.univs.toList c.sharing.toList blobs h bound e kp)
    (ld : loadValue h kp = .ok (.construct "KernelTypes::KExprNode" "Const" [x_c, w])) :
    ∃ rIdx uIdxs a d, Binding.FamilyOf.node c e = .ref rIdx uIdxs ∧
      c.refs[rIdx.toNat]? = some a ∧
      Core.ixAddr d = a ∧
      Bytes.RepAddressRef Core.addrTy h d x_c := by
  rcases rawConvExpr_const_inv_any raw ld with h1 | ⟨_, _, _, _, -, hrec, -⟩
  · exact h1
  · simp at hrec

theorem peel_n_foralls_raw {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} :
    ∀ (n : Nat) {bound : Nat} {e : Ixon.Expr} {kp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      n < 72057594037927936 →
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp →
      ObsFn Obs.W "KernelCheck::peel_n_foralls" [kp, .field (n : F)] h r h' cs →
      h' = h ∧ KExprSub h kp r ∧
        ∃ b' e', Binding.FamilyOf.peel c n e = some e' ∧
          Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b' e' r
  | 0, bound, e, kp, r, h, h', cs, _, raw, ev => by
    match Obs.«KernelCheck::peel_n_foralls».obs ev with
    | .n0 (he16 := hr) (he17 := hh) .. =>
      subst hr hh
      exact ⟨rfl, .refl _, bound, e, rfl, raw⟩
    | .other (hne19 := hne) .. => exact (hne (by simp)).elim
  | n + 1, bound, e, kp, r, h, h', cs, hlt, raw, ev => by
    have hne0 : (.field ((n + 1 : Nat) : F) : SourceValue F) ≠ .field 0 := by
      intro he
      have hv := congrArg ZMod.val (Value.field.inj he)
      rw [val_cast_lt_u56 hlt] at hv
      simp at hv
    match Obs.«KernelCheck::peel_n_foralls».obs ev with
    | .n0 (hv14 := hv) .. => exact (hne0 hv).elim
    | .other (x_body := x_body) (v66 := v66) (ld34 := ld) (op87 := op) (ev64 := ev64) .. =>
      have hv66 : v66 = .field (n : F) := by
        simp only [evalBinOp, Except.ok.injEq] at op
        rw [← op]
        push_cast
        ring_nf
      subst hv66
      obtain ⟨b₁, ed, eb, hnd, -, raw_b⟩ := rawConvExpr_forall_inv raw ld
      obtain ⟨hh, hsub, b₂, e', hpeel, raw'⟩ :=
        peel_n_foralls_raw n (by omega) raw_b ev64
      refine ⟨hh, .forallBody ld hsub, b₂, e', ?_, raw'⟩
      simp only [Binding.FamilyOf.peel, hnd]
      exact hpeel

theorem last_binder_dom_raw_aux {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} :
    ∀ (m : Nat) {bound : Nat} {e : Ixon.Expr} {kp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      cs.length ≤ m →
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp →
      ObsFn Obs.W "KernelModeled::last_binder_dom" [kp] h r h' cs →
      h' = h ∧ KExprSub h kp r ∧
        ∃ n b' ed, Binding.FamilyOf.lastDom c n e = some ed ∧
          Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b' ed r
  | 0, bound, e, kp, r, h, h', cs, hlen, raw, ev => by
    match Obs.«KernelModeled::last_binder_dom».obs ev with
    | .Forall (hc87 := hc) .. => simp [hc] at hlen
    | .other (ld12 := ld12) (ld47 := ld47) (hne88 := hne) (he93 := hr) (he94 := hh) .. =>
      subst hr hh
      obtain ⟨b₁, ed, eb, hnd, raw_d, raw_b⟩ := rawConvExpr_forall_inv raw ld12
      have hnb := rawConvExpr_not_forall_inv raw_b ld47 hne
      have hld : Binding.FamilyOf.lastDom c 1 e = some ed := by
        change Binding.FamilyOf.lastDom c (0 + 1) e = some ed
        unfold Binding.FamilyOf.lastDom
        rw [hnd]
        dsimp only
        split
        · rename_i d' b' heq
          exact (hnb d' b' heq).elim
        · rfl
      exact ⟨rfl, .forallDom ld12 (.refl _), 1, b₁, ed, hld, raw_d⟩
  | m + 1, bound, e, kp, r, h, h', cs, hlen, raw, ev => by
    match Obs.«KernelModeled::last_binder_dom».obs ev with
    | .Forall (cs76 := cs76) (ld12 := ld12) (ld47 := ld47) (ev78 := ev78) (hc87 := hc) .. =>
      have hlen' : cs76.length ≤ m := by rw [hc] at hlen; simp at hlen; omega
      obtain ⟨b₁, ed, eb, hnd, -, raw_b⟩ := rawConvExpr_forall_inv raw ld12
      obtain ⟨_, _, _, hnb, -, -⟩ := rawConvExpr_forall_inv raw_b ld47
      obtain ⟨hh, hsub, n, b₂, ed', hld, raw'⟩ := last_binder_dom_raw_aux m hlen' raw_b ev78
      refine ⟨hh, .forallBody ld12 hsub, n + 1, b₂, ed', ?_, raw'⟩
      simp only [Binding.FamilyOf.lastDom, hnd, hnb]
      exact hld
    | .other (ld12 := ld12) (ld47 := ld47) (hne88 := hne) (he93 := hr) (he94 := hh) .. =>
      subst hr hh
      obtain ⟨b₁, ed, eb, hnd, raw_d, raw_b⟩ := rawConvExpr_forall_inv raw ld12
      have hnb := rawConvExpr_not_forall_inv raw_b ld47 hne
      have hld : Binding.FamilyOf.lastDom c 1 e = some ed := by
        change Binding.FamilyOf.lastDom c (0 + 1) e = some ed
        unfold Binding.FamilyOf.lastDom
        rw [hnd]
        dsimp only
        split
        · rename_i d' b' heq
          exact (hnb d' b' heq).elim
        · rfl
      exact ⟨rfl, .forallDom ld12 (.refl _), 1, b₁, ed, hld, raw_d⟩

theorem collect_spine_raw_aux {c : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} :
    ∀ (m : Nat) {bound : Nat} {e : Ixon.Expr} {kp hd sp : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      cs.length ≤ m →
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp →
      ObsFn Obs.W "KernelTypes::collect_spine" [kp] h (.tuple [hd, sp]) h' cs →
      Heap.Extends h h' ∧ KExprSub h kp hd ∧
        ∃ n b',
          Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h' b'
            (Binding.FamilyOf.spineHead c n e) hd ∧
          (∀ i, Binding.FamilyOf.spineHead c n e ≠ .share i)
  | _, bound, e, kp, hd, sp, h, h', cs, _, raw, ev => by
    obtain ⟨ps, hch, -, -⟩ := Core.collect_spine_chain_tup ev
    have ext : Heap.Extends h h' := ev.heap_extends
    have haux :
        ∀ {kp hd' : SourceValue F} {ps : List (SourceValue F)},
          Core.SpineChain h kp hd' ps →
          ∀ {bound : Nat} {e : Ixon.Expr},
            Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bound e kp →
            KExprSub h kp hd' ∧
              ∃ n b',
                Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h b'
                  (Binding.FamilyOf.spineHead c n e) hd' ∧
                (∀ i, Binding.FamilyOf.spineHead c n e ≠ .share i) := by
      intro kp hd' ps sc
      induction sc with
      | head _ _ =>
        intro bound e raw
        obtain ⟨b', raw', hns⟩ := rawConvExpr_node raw
        exact ⟨.refl _, 0, b', raw', hns⟩
      | app ld _ ih =>
        intro bound e raw
        obtain ⟨b₁, ef, ea, hnd, raw_f, -⟩ := rawConvExpr_app_inv raw ld
        obtain ⟨hsub, n, b₂, raw', hns⟩ := ih raw_f
        refine ⟨.appFn ld hsub, n + 1, b₂, ?_, ?_⟩
        · simp only [Binding.FamilyOf.spineHead, hnd]; exact raw'
        · simp only [Binding.FamilyOf.spineHead, hnd]; exact hns
    obtain ⟨hsub, n, b', raw', hns⟩ := haux hch raw
    exact ⟨ext, hsub, n, b', raw'.mono ext (fun _ hm => hm), hns⟩

theorem node_of_not_share {c : Ixon.Constant} {e : Ixon.Expr}
    (hns : ∀ i, e ≠ .share i) : Binding.FamilyOf.node c e = e := by
  unfold Binding.FamilyOf.node
  cases e with
  | share i => exact (hns i rfl).elim
  | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _
  | all _ _ | letE _ _ _ _ _ => rfl

/-! ## `get_ci` load inversions for recursor and inductive projections -/

private theorem convert_definition_not_rec
    {x_d x_sh x_rf x_ra x_un x_ht x_tb x_bs : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {args : List (SourceValue F)}
    (ev : ObsFn Obs.W "Convert::convert_definition"
      [x_d, x_sh, x_rf, x_ra, x_un, x_ht, x_tb, x_bs] h
      (.construct "KernelTypes::KConstantInfo" "Rec" args) h' cs) : False := by
  match Obs.«Convert::convert_definition».obs ev with
  | .Definition (he242 := he) .. => exact absurd (Value.construct.inj he).2.1 (by decide)
  | .Opaque (he329 := he) .. => exact absurd (Value.construct.inj he).2.1 (by decide)
  | .Theorem (he373 := he) .. => exact absurd (Value.construct.inj he).2.1 (by decide)

/-- **A record whose `Ingress::get_ci` load reads as `KConstantInfo::Rec` is a standalone recursor
or a recursor projection.** -/
theorem get_ci_loads_rec_is_recr_or_rPrj {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {ab : Bytes.Address} {ap ptr : SourceValue F} {h h' : Heap F}
    {args : List (SourceValue F)} {c : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hab : Bytes.RepAddressRef Core.addrTy h ab ap)
    (ev : ObsFn Obs.W "Ingress::get_ci" [ap] h ptr h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hld : loadValue h' ptr = .ok (.construct "KernelTypes::KConstantInfo" "Rec" args))
    (hc : recordOf E₀ (Core.ixAddr ab) = some c) :
    (∃ rcr, c.info = .recr rcr) ∨ ∃ p, c.info = .rPrj p := by
  obtain ⟨raw, c', -, hh, hba, hde, -, hhead⟩ := Claim.get_ci_head hab ev
  have hcc : c' = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc) (Claim.hashed_mono hsub hh) hba hde
  subst c'
  cases hinfo : c.info with
  | recr rcr => exact Or.inl ⟨rcr, rfl⟩
  | rPrj p => exact Or.inr ⟨p, rfl⟩
  | muts ms => exact (hhead.notMuts ms hinfo).elim
  | axio ax =>
    obtain ⟨_, _, hl⟩ := hhead.axio ax hinfo
    rw [hld] at hl
    exact absurd (Value.construct.inj (Except.ok.inj hl)).2.1 (by decide)
  | quot q =>
    obtain ⟨_, _, hl⟩ := hhead.quot q hinfo
    rw [hld] at hl
    exact absurd (Value.construct.inj (Except.ok.inj hl)).2.1 (by decide)
  | iPrj p =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hl, _, _⟩ := hhead.iPrj p.idx p.block hinfo
    rw [hld] at hl
    exact absurd (Value.construct.inj (Except.ok.inj hl)).2.1 (by decide)
  | cPrj p =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _, _⟩ :=
      hhead.cPrj p.idx p.cidx p.block hinfo
    rw [hld] at hl
    exact absurd (Value.construct.inj (Except.ok.inj hl)).2.1 (by decide)
  | defn d =>
    exfalso
    match Obs.«Ingress::get_ci».obs ev with
    | .Defn_n0 (v215 := v215) (m216 := m216) (he219 := he) (hm218 := hm) (ev225 := evc) .. =>
      rw [he, hm, Claim.loadValue_snoc_self m216 v215] at hld
      have hv : v215 = .construct "KernelTypes::KConstantInfo" "Rec" args := Except.ok.inj hld
      subst hv
      exact convert_definition_not_rec evc
    | .Defn_other (v336 := v336) (m337 := m337) (he340 := he) (hm339 := hm) (ev346 := evc) .. =>
      rw [he, hm, Claim.loadValue_snoc_self m337 v336] at hld
      have hv : v336 = .construct "KernelTypes::KConstantInfo" "Rec" args := Except.ok.inj hld
      subst hv
      exact convert_definition_not_rec evc
    | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hcs) ..
    | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hcs) ..
    | .DPrj (cs12 := cs12) (ev14 := ev14) (hc675 := hcs) ..
    | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hcs) ..
    | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hcs) ..
    | .RPrj (cs12 := cs12) (ev14 := ev14) (hc926 := hcs) ..
    | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hcs) .. =>
      obtain ⟨-, raw1, c1, -, hh1, hba1, -, hde1, cRep1, -⟩ :=
        Claim.load_verified_constant_de ⟨ab, hab, rfl⟩ ev14
      have hsub1 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      have hc1 : c1 = c :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc) (Claim.hashed_mono hsub1 hh1)
          hba1 hde1
      subst c1
      obtain ⟨infoVal, _, _, _, _, hc_eq, hinfoRep, -, -, -, -⟩ := cRep1
      have hinfo_eq := (List.cons.inj (Value.construct.inj hc_eq).2.2).1
      rw [hinfo] at hinfoRep
      obtain ⟨dv, hdv, -⟩ := hinfoRep
      exact absurd (Value.construct.inj (hinfo_eq.trans hdv)).2.1 (by decide)
  | dPrj p =>
    exfalso
    match Obs.«Ingress::get_ci».obs ev with
    | .DPrj (ev650 := evdp) .. =>
      match Obs.«Ingress::get_ci_dprj».obs evdp with
      | .run (v226 := v226) (m227 := m227) (he230 := he) (hm229 := hm) (ev236 := evc) .. =>
        rw [he, hm, Claim.loadValue_snoc_self m227 v226] at hld
        have hv : v226 = .construct "KernelTypes::KConstantInfo" "Rec" args := Except.ok.inj hld
        subst hv
        exact convert_definition_not_rec evc
    | .Defn_n0 (cs12 := cs12) (ev14 := ev14) (hc302 := hcs) ..
    | .Defn_other (cs12 := cs12) (ev14 := ev14) (hc423 := hcs) ..
    | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hcs) ..
    | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hcs) ..
    | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hcs) ..
    | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hcs) ..
    | .RPrj (cs12 := cs12) (ev14 := ev14) (hc926 := hcs) ..
    | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hcs) .. =>
      obtain ⟨-, raw1, c1, -, hh1, hba1, -, hde1, cRep1, -⟩ :=
        Claim.load_verified_constant_de ⟨ab, hab, rfl⟩ ev14
      have hsub1 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      have hc1 : c1 = c :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc) (Claim.hashed_mono hsub1 hh1)
          hba1 hde1
      subst c1
      obtain ⟨infoVal, _, _, _, _, hc_eq, hinfoRep, -, -, -, -⟩ := cRep1
      have hinfo_eq := (List.cons.inj (Value.construct.inj hc_eq).2.2).1
      rw [hinfo] at hinfoRep
      obtain ⟨pv, hpv, -⟩ := hinfoRep
      exact absurd (Value.construct.inj (hinfo_eq.trans hpv)).2.1 (by decide)

/-- Unconditional raw recursor representation from `Ingress::get_ci` on a standalone `.recr` or
`.rPrj` record. -/
theorem get_ci_of_rec_raw_uncond {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {ab : Bytes.Address} {x_r ptr v : SourceValue F} {h h' : Heap F}
    {c : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hab : Bytes.RepAddressRef Core.addrTy h ab x_r)
    (ev : ObsFn Obs.W "Ingress::get_ci" [x_r] h ptr h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hld : loadValue h' ptr = .ok v)
    (hc : recordOf E₀ (Core.ixAddr ab) = some c) :
    (∀ rc, c.info = .recr rc →
      ∃ blobs, Ingress.RawRecrValRep c.refs.toList [Core.ixAddr ab] c.univs.toList c.sharing.toList
        blobs h' rc (Core.ixAddr ab) 0 v) ∧
    (∀ idx blk, c.info = .rPrj ⟨idx, blk⟩ →
      ∃ cb ms rc blobs, recordOf E₀ blk = some cb ∧ cb.info = .muts ms ∧
        ms[idx.toNat]? = some (.recr rc) ∧
        Ingress.RawRecrValRep cb.refs.toList (Ingress.blockRecurAddrs blk ms.toList)
          cb.univs.toList cb.sharing.toList blobs h' rc blk idx.toNat v) := by
  have match_wrong : ∀ {cs12 : List (Call F)} {m2 : Heap F} {x_c : SourceValue F},
      (∀ cl ∈ cs12, cl ∈ calls) →
      ObsFn Obs.W "Ingress::load_verified_constant" [x_r] h x_c m2 cs12 →
      ∃ c', c' = c ∧ Ingress.RepConstant m2 c' x_c := by
    intro cs12 m2 x_c hsub12 ev14
    obtain ⟨-, _, c', -, hh, haddr, hexact, -, -, -, -, -, -, cRep⟩ :=
      Ingress.load_verified_constant_decode_bounded hab ev14
    have hcc : c' = c :=
      hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
        (Core.hashed_mono hsub12 hh) haddr hexact
    exact ⟨c', hcc, cRep⟩
  constructor
  · intro rc hrc
    match Obs.«Ingress::get_ci».obs ev with
    | .Recr (m2 := m2) (m965 := m965) (m941 := m941) (cs12 := cs12) (ev14 := ev14)
        (hm951 := hm951) (hm973 := hm973)
        (he981 := he981) (hm980 := hm980) (ev1056 := ev1056) (ev987 := ev987)
        (hc1071 := hcs) .. =>
      have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      obtain ⟨ext1, rawList, c', -, hhash, haddr, hexact, -, -, -, -, hbd32, -, cRep⟩ :=
        Ingress.load_verified_constant_decode_bounded hab ev14
      have hcc : c' = c :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
          (Core.hashed_mono hsub12 hhash) haddr hexact
      subst c'
      obtain ⟨infoVal, shPtr, rfPtr, unPtr, bdPtr, hc_eq, hinfo, hsh, hrf, hun, hbd⟩ := cRep
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
      rcases hc_eq with ⟨_, _, hinfo_eq, hsh_eq, hrf_eq, hun_eq, hbd_eq⟩
      subst infoVal shPtr rfPtr unPtr bdPtr
      obtain ⟨rc', hc_info, hrc_rep⟩ := Ingress.repConstantInfo_recr_inv hinfo
      have hrc_eq : rc' = rc := Ixon.ConstantInfo.recr.inj (hc_info.symm.trans hrc)
      subst rc'
      have ext2a : Heap.Extends m2 m965 := by rw [hm973]; exact Heap.Extends.snoc m2 _
      have ext2b : Heap.Extends m965 m941 := by rw [hm951]; exact Heap.Extends.snoc m965 _
      have ext2 := ext2a.trans ext2b
      have hnil965 : RepList Names.«Lists::Node<&[Field; 32]>» Ingress.RepIxonAddressRef m965 []
          (.ptr (.enum Names.«Lists::Node<&[Field; 32]>») m2.length) := by
        rw [hm973]; exact Lib.rep_store_nil m2
      have ha965 : Ingress.RepIxonAddressRef m965 (Core.ixAddr ab) x_r :=
        (Ingress.core_to_repIxonAddressRef hab).mono (ext1.trans ext2a)
      have hrecs : RepList Deserialize.addressListEnum Ingress.RepIxonAddressRef m941 [Core.ixAddr ab]
          (.ptr (.enum Names.«Lists::Node<&[Field; 32]>») m965.length) := by
        rw [hm951, Ingress.addressListEnum_eq]
        exact Lib.rep_store_cons Ingress.repIxonAddressRef_heapMono₂ ha965 hnil965
      obtain ⟨ext3, htbl⟩ :=
        Ingress.binder_table_spec (hbd.mono Deserialize.repBinderBlock_heapMono₂ ext2) hbd32 ev1056
      have ext23 := ext2.trans ext3
      obtain ⟨ext4, blobs, -, hraw⟩ :=
        Ingress.convert_recursor_spec (recIdx := 0)
          (hrc_rep.mono ext23)
          ((Ingress.core_to_repIxonAddressRef hab).mono (ext1.trans ext23))
          (by decide)
          (Deserialize.RepShareVec.mono ext23 hsh)
          (hrf.mono Ingress.repIxonAddressRef_heapMono₂ ext23)
          (hrecs.mono Ingress.repIxonAddressRef_heapMono₂ ext3)
          (hun.mono Deserialize.repUnivPtr_heapMono₂ ext23)
          htbl (by simpa using ev987)
      rw [he981, hm980] at hld
      have hv_eq := Except.ok.inj ((Claim.loadValue_snoc_self _ _).symm.trans hld)
      subst hv_eq
      rw [hm980]
      exact ⟨blobs, hraw.mono (Heap.Extends.snoc _ _) (fun _ hm => hm)⟩
    | .Defn_n0 (cs12 := cs12) (ev14 := ev14) (hc302 := hcs) ..
    | .Defn_other (cs12 := cs12) (ev14 := ev14) (hc423 := hcs) ..
    | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hcs) ..
    | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hcs) ..
    | .DPrj (cs12 := cs12) (ev14 := ev14) (hc675 := hcs) ..
    | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hcs) ..
    | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hcs) ..
    | .RPrj (cs12 := cs12) (ev14 := ev14) (hc926 := hcs) .. =>
      exfalso
      obtain ⟨c', rfl, cRep⟩ := match_wrong (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) ev14
      obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo, -, -, -, -⟩ := cRep
      rw [hrc] at hinfo
      obtain ⟨rv, hrv, -⟩ := hinfo
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
      rw [← hc_eq.2.2.1] at hrv
      simp at hrv
  · intro idx blk hrprj
    match Obs.«Ingress::get_ci».obs ev with
    | .RPrj (cs12 := cs12) (cs894 := cs894) (ev14 := ev14) (ev917 := ev917) (ev896 := ev896)
        (hc926 := hcs) .. =>
      have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      have hsub894 : ∀ cl ∈ cs894, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      obtain ⟨-, _, c', -, hhash, haddr, hexact, -, -, -, -, -, -, cRep⟩ :=
        Ingress.load_verified_constant_decode_bounded hab ev14
      have hcc : c' = c :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
          (Core.hashed_mono hsub12 hhash) haddr hexact
      subst c'
      obtain ⟨infoVal, _, _, _, _, hc_mk, hinfo, -, -, -, -⟩ := cRep
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_mk
      rcases hc_mk with ⟨_, _, hinfo_eq, _, _, _, _⟩
      subst infoVal
      obtain ⟨p, hp_eq, hx_idx, hblk_ix⟩ := Ingress.repConstantInfo_rPrj_inv hinfo
      have hp_val : p = ⟨idx, blk⟩ := Ixon.ConstantInfo.rPrj.inj (hp_eq.symm.trans hrprj)
      subst hp_val
      subst hx_idx
      obtain ⟨hidx56, hv898, hm907⟩ :=
        Lib.u64_to_field_spec (Deserialize.repU64_u64Value _ idx) ev917
      subst hv898 hm907
      obtain ⟨b_blk, hb_eq, hb_rep⟩ := Ingress.repIxonAddressRef_to_core_ing hblk_ix
      obtain ⟨-, -, blkBytes, cb, ms, rc, blobs, v',
        hhash_blk, haddr_blk, hexact_blk, hcb_info, hmc_get, hld', hraw⟩ :=
        get_ci_rprj_raw_uncond hb_rep ev896
      have hv_eq : v' = v := Except.ok.inj (hld'.symm.trans hld)
      subst hv_eq
      obtain ⟨_, c0, -, hh0, haddr0, hexact0, -, hgh⟩ := Claim.get_ci_head hab ev
      have hc0_eq : c0 = c :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
          (Core.hashed_mono hsub hh0) haddr0 hexact0
      subst c0
      obtain ⟨cb', ms', _, hbl, -⟩ := hgh.rPrj idx blk hrprj
      obtain ⟨hrec_cb', -⟩ := (hbl.mono hsub).stored hcov
      have hcb_eq : cb = cb' :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans (hb_eq ▸ hrec_cb'))
          (Core.hashed_mono hsub894 hhash_blk) haddr_blk hexact_blk
      subst cb
      have hidx_val : ((idx.toNat : F)).val = idx.toNat := val_cast_lt_u56 hidx56
      rw [hidx_val] at hmc_get hraw
      rw [hb_eq] at hraw
      exact ⟨cb', ms, rc, blobs, hrec_cb', hcb_info,
        by rw [← Array.getElem?_toList]; exact hmc_get, hraw⟩
    | .Defn_n0 (cs12 := cs12) (ev14 := ev14) (hc302 := hcs) ..
    | .Defn_other (cs12 := cs12) (ev14 := ev14) (hc423 := hcs) ..
    | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hcs) ..
    | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hcs) ..
    | .DPrj (cs12 := cs12) (ev14 := ev14) (hc675 := hcs) ..
    | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hcs) ..
    | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hcs) ..
    | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hcs) .. =>
      exfalso
      obtain ⟨c', rfl, cRep⟩ := match_wrong (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) ev14
      obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo, -, -, -, -⟩ := cRep
      rw [hrprj] at hinfo
      obtain ⟨pv, hpv, -⟩ := hinfo
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
      rw [← hc_eq.2.2.1] at hpv
      simp at hpv

private theorem lastDom_unique (c : Ixon.Constant) :
    ∀ n₁ n₂ {e d₁ d₂ : Ixon.Expr},
      Binding.FamilyOf.lastDom c n₁ e = some d₁ →
      Binding.FamilyOf.lastDom c n₂ e = some d₂ → d₁ = d₂
  | 0, _, _, _, _, h1, _ => by simp [Binding.FamilyOf.lastDom] at h1
  | _, 0, _, _, _, _, h2 => by simp [Binding.FamilyOf.lastDom] at h2
  | n₁ + 1, n₂ + 1, e, d₁, d₂, h1, h2 => by
    unfold Binding.FamilyOf.lastDom at h1 h2
    cases hnd : Binding.FamilyOf.node c e with
    | all d b =>
      rw [hnd] at h1 h2
      dsimp only at h1 h2
      cases hb : Binding.FamilyOf.node c b with
      | all _ _ =>
        rw [hb] at h1 h2
        exact lastDom_unique c n₁ n₂ h1 h2
      | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _
      | letE _ _ _ _ _ | share _ =>
        rw [hb] at h1 h2
        exact Option.some.inj (h1.symm.trans h2)
    | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _ | lam _ _
    | letE _ _ _ _ _ | share _ =>
      rw [hnd] at h1; cases h1

private theorem spineHead_unique (c : Ixon.Constant) :
    ∀ n₁ n₂ {e : Ixon.Expr},
      (∀ f a, Binding.FamilyOf.spineHead c n₁ e ≠ .app f a) →
      (∀ f a, Binding.FamilyOf.spineHead c n₂ e ≠ .app f a) →
      Binding.FamilyOf.spineHead c n₁ e = Binding.FamilyOf.spineHead c n₂ e
  | n₁, n₂, e, h1, h2 => by
    cases hnd : Binding.FamilyOf.node c e with
    | app f a =>
      cases n₁ with
      | zero =>
        simp only [Binding.FamilyOf.spineHead, hnd] at h1
        exact (h1 f a rfl).elim
      | succ n₁' =>
        cases n₂ with
        | zero =>
          simp only [Binding.FamilyOf.spineHead, hnd] at h2
          exact (h2 f a rfl).elim
        | succ n₂' =>
          simp only [Binding.FamilyOf.spineHead, hnd] at h1 h2 ⊢
          exact spineHead_unique c n₁' n₂' h1 h2
    | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | lam _ _ | all _ _
    | letE _ _ _ _ _ | share _ =>
      have hconst : ∀ n, Binding.FamilyOf.spineHead c n e = Binding.FamilyOf.node c e := by
        intro n
        cases n with
        | zero => rfl
        | succ n' => simp [Binding.FamilyOf.spineHead, hnd]
      rw [hconst n₁, hconst n₂]

private theorem get_ci_loads_induct_is_iprj {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {ab : Bytes.Address} {ap ptr x_blk : SourceValue F} {h h' : Heap F}
    {w0 w1 w2 w3 w4 w5 w7 : SourceValue F}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hab : Bytes.RepAddressRef Core.addrTy h ab ap)
    (ev : ObsFn Obs.W "Ingress::get_ci" [ap] h ptr h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hld : loadValue h' ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
      [w0, w1, w2, w3, w4, w5, x_blk, w7])) :
    ∃ (c : Ixon.Constant) (idx : UInt64) (blk : _root_.Address) (b_blk : Bytes.Address)
      (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive),
      recordOf E₀ (Core.ixAddr ab) = some c ∧ c.info = .iPrj ⟨idx, blk⟩ ∧
      Bytes.RepAddressRef Core.addrTy h' b_blk x_blk ∧ Core.ixAddr b_blk = blk ∧
      recordOf E₀ blk = some cb ∧ cb.info = .muts ms ∧ ms[idx.toNat]? = some (.indc ind) := by
  obtain ⟨rawBytes, c, hlen, hh, haddr, hexact, -, hhead⟩ := Claim.get_ci_head hab ev
  have hc : recordOf E₀ (Core.ixAddr ab) = some c :=
    haddr ▸ Claim.recordOf_of_hashed hcov (Claim.hashed_mono hsub hh) hlen hexact
  cases hinfo : c.info with
  | iPrj p =>
    obtain ⟨idx, blk⟩ := p
    obtain ⟨cb, ms, ind, hbl, hmem, -, _, _, _, _, x_blk', b_blk, hld', hb_rep, hb_eq⟩ :=
      hhead.iPrj idx blk hinfo
    have hargs := (Value.construct.inj (Except.ok.inj (hld'.symm.trans hld))).2.2
    simp only [List.cons.injEq, and_true] at hargs
    have hx_eq : x_blk' = x_blk := hargs.2.2.2.2.2.2.1
    subst hx_eq
    obtain ⟨hcb, hms⟩ := (hbl.mono hsub).stored hcov
    exact ⟨c, idx, blk, b_blk, cb, ms, ind, hc, hinfo, hb_rep, hb_eq, hcb, hms,
      by rw [← Array.getElem?_toList]; exact hmem⟩
  | muts ms => exact (hhead.notMuts ms hinfo).elim
  | axio ax =>
    obtain ⟨_, _, hl⟩ := hhead.axio ax hinfo
    exact absurd (Value.construct.inj (Except.ok.inj (hl.symm.trans hld))).2.1 (by decide)
  | quot q =>
    obtain ⟨_, _, hl⟩ := hhead.quot q hinfo
    exact absurd (Value.construct.inj (Except.ok.inj (hl.symm.trans hld))).2.1 (by decide)
  | cPrj p =>
    obtain ⟨idx, cidx, blk⟩ := p
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, -, -⟩ :=
      hhead.cPrj idx cidx blk hinfo
    exact absurd (Value.construct.inj (Except.ok.inj (hl.symm.trans hld))).2.1 (by decide)
  | rPrj p =>
    obtain ⟨idx, blk⟩ := p
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, -, -⟩ :=
      hhead.rPrj idx blk hinfo
    exact absurd (Value.construct.inj (Except.ok.inj (hl.symm.trans hld))).2.1 (by decide)
  | recr rc =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hl⟩ := hhead.recr rc hinfo
    exact absurd (Value.construct.inj (Except.ok.inj (hl.symm.trans hld))).2.1 (by decide)
  | defn d =>
    exfalso
    match Obs.«Ingress::get_ci».obs ev with
    | .Defn_n0 (hm218 := hm) (he219 := he) (ev225 := ev_cd) .. =>
      rw [he, hm] at hld
      have hv := Except.ok.inj ((Claim.loadValue_snoc_self _ _).symm.trans hld)
      rw [hv] at ev_cd
      match Obs.«Convert::convert_definition».obs ev_cd with
      | .Definition (he242 := h) .. | .Opaque (he329 := h) .. | .Theorem (he373 := h) .. =>
        exact absurd (Value.construct.inj h).2.1 (by decide)
    | .Defn_other (hm339 := hm) (he340 := he) (ev346 := ev_cd) .. =>
      rw [he, hm] at hld
      have hv := Except.ok.inj ((Claim.loadValue_snoc_self _ _).symm.trans hld)
      rw [hv] at ev_cd
      match Obs.«Convert::convert_definition».obs ev_cd with
      | .Definition (he242 := h) .. | .Opaque (he329 := h) .. | .Theorem (he373 := h) .. =>
        exact absurd (Value.construct.inj h).2.1 (by decide)
    | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hcs) ..
    | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hcs) ..
    | .DPrj (cs12 := cs12) (ev14 := ev14) (hc675 := hcs) ..
    | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hcs) ..
    | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hcs) ..
    | .RPrj (cs12 := cs12) (ev14 := ev14) (hc926 := hcs) ..
    | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hcs) .. =>
      obtain ⟨-, _, c', -, hh', haddr', hexact', -, -, -, -, -, -, cRep⟩ :=
        Ingress.load_verified_constant_decode_bounded hab ev14
      have hcc := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
        (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) hh') haddr' hexact'
      subst c'
      obtain ⟨infoVal, _, _, _, _, hmk, hiRep, -, -, -, -⟩ := cRep
      rw [hinfo] at hiRep
      obtain ⟨dv, hdv, -⟩ := hiRep
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hmk
      rw [← hmk.2.2.1] at hdv; simp at hdv
  | dPrj p =>
    exfalso
    match Obs.«Ingress::get_ci».obs ev with
    | .DPrj (ev650 := ev_dp) .. =>
      match Obs.«Ingress::get_ci_dprj».obs ev_dp with
      | .run (he230 := he) (hm229 := hm) (ev236 := ev_cd) .. =>
        rw [he, hm] at hld
        have hv := Except.ok.inj ((Claim.loadValue_snoc_self _ _).symm.trans hld)
        rw [hv] at ev_cd
        match Obs.«Convert::convert_definition».obs ev_cd with
        | .Definition (he242 := h) .. | .Opaque (he329 := h) .. | .Theorem (he373 := h) .. =>
          exact absurd (Value.construct.inj h).2.1 (by decide)
    | .Defn_n0 (cs12 := cs12) (ev14 := ev14) (hc302 := hcs) ..
    | .Defn_other (cs12 := cs12) (ev14 := ev14) (hc423 := hcs) ..
    | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hcs) ..
    | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hcs) ..
    | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hcs) ..
    | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hcs) ..
    | .RPrj (cs12 := cs12) (ev14 := ev14) (hc926 := hcs) ..
    | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hcs) .. =>
      obtain ⟨-, _, c', -, hh', haddr', hexact', -, -, -, -, -, -, cRep⟩ :=
        Ingress.load_verified_constant_decode_bounded hab ev14
      have hcc := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
        (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) hh') haddr' hexact'
      subst c'
      obtain ⟨infoVal, _, _, _, _, hmk, hiRep, -, -, -, -⟩ := cRep
      rw [hinfo] at hiRep
      obtain ⟨pv, hpv, -⟩ := hiRep
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hmk
      rw [← hmk.2.2.1] at hpv; simp at hpv

/-! ## `rec_family_block` specification and determinism -/

/-- **`KernelModeled::rec_family_block` specification**: extracts the inductive block `ib`, the
motive-0 carrier `t0`, and proves both that `t0` is a motive-0 carrier of the recursor record
(giving `UsedRef` for `.rPrj` blocks and determinism across calls) and that `ib` has an `.indc`
member. -/
theorem rec_family_block_spec {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {x : _root_.Address} {x_rec r : SourceValue F} {h h' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hx : BaseSeams.addr h x_rec x)
    (ev : ObsFn Obs.W "KernelModeled::rec_family_block" [x_rec] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    Heap.Extends h h' ∧
      ∃ (cx : Ixon.Constant) (ib_b : Bytes.Address) (cib : Ixon.Constant)
        (ms : Array Ixon.MutConst) (j : UInt64) (ind : Ixon.Inductive)
        (t0 : _root_.Address) (ct0 : Ixon.Constant),
        recordOf E₀ x = some cx ∧
        Bytes.RepAddressRef Core.addrTy h' ib_b r ∧
        recordOf E₀ (Core.ixAddr ib_b) = some cib ∧ cib.info = .muts ms ∧
        ms[j.toNat]? = some (.indc ind) ∧
        recordOf E₀ t0 = some ct0 ∧ ct0.info = .iPrj ⟨j, Core.ixAddr ib_b⟩ ∧
        ((∃ rc n, cx.info = .recr rc ∧ Binding.FamilyOf.motiveCarrierAt cx rc 0 n = some t0) ∨
          (∃ idx a ca rs rc n, cx.info = .rPrj ⟨idx, a⟩ ∧ recordOf E₀ a = some ca ∧
            ca.info = .muts rs ∧ rs[idx.toNat]? = some (.recr rc) ∧
            Binding.FamilyOf.motiveCarrierAt ca rc 0 n = some t0 ∧ UsedRef E₀ a t0)) := by
  obtain ⟨ab, hab, rfl⟩ := hx
  match Obs.«KernelModeled::rec_family_block».obs ev with
  | .run (m2 := m2) (m186 := m186) (w33 := w33) (x_ty := x_ty) (x_np := x_np)
      (w34 := w34) (w35 := w35) (w36 := w36) (w37 := w37) (w38 := w38) (w39 := w39)
      (w40 := w40) (w41 := w41) (x_t0 := x_t0)
      (cs16 := cs16) (cs174 := cs174) (cs196 := cs196) (cs266 := cs266)
      (ev18 := ev_ci) (ld12 := ld_rec) (ev110 := ev_peel) (ld138 := ld_for)
      (ev176 := ev_ldom) (ev198 := ev_sp) (ld232 := ld_const) (ev268 := ev_ci_t0)
      (ld262 := ld_ind) (he331 := hr) (he332 := hh) (hc333 := hc) .. =>
    have hsub16 : ∀ cl ∈ cs16, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc]; simp [hcl])
    have hsub266 : ∀ cl ∈ cs266, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc]; simp [hcl])
    obtain ⟨rawX, cx, hlenX, hhX, haddrX, hexactX, -, -⟩ := Claim.get_ci_head hab ev_ci
    have hcx : recordOf E₀ (Core.ixAddr ab) = some cx :=
      haddrX ▸ Claim.recordOf_of_hashed hcov (Claim.hashed_mono hsub16 hhX) hlenX hexactX
    have hrec_raw := get_ci_of_rec_raw_uncond hS hcov hab ev_ci hsub16 ld_rec hcx
    have extract_carrier : ∀ {cHost : Ixon.Constant} {recurAddrs : List _root_.Address}
        {rc : Ixon.Recursor} {blkAddr : _root_.Address} {recIdx : Nat}
        {blobs : List (_root_.Address × ByteArray)},
        Ingress.RawRecrValRep cHost.refs.toList recurAddrs cHost.univs.toList cHost.sharing.toList
          blobs m2 rc blkAddr recIdx
          (.construct "KernelTypes::KConstantInfo" "Rec"
            [w33, x_ty, x_np, w34, w35, w36, w37, w38, w39, w40, w41]) →
        ∃ (n : Nat) (t0_b : Bytes.Address),
          Binding.FamilyOf.motiveCarrierAt cHost rc 0 n = some (Core.ixAddr t0_b) ∧
          Bytes.RepAddressRef Core.addrTy m186 t0_b x_t0 := by
      intro cHost recurAddrs rc blkAddr recIdx blobs hraw
      obtain ⟨-, hnp56, -, -, -, -, tyPtr, rulesPtr, blkPtr, _, -, -, hv_eq, rawTy, -⟩ := hraw
      injection hv_eq with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨_, rfl, rfl, _⟩ := hargs
      obtain ⟨hm98, -, b1, e1, hpeel, raw1⟩ := peel_n_foralls_raw rc.params.toNat hnp56 rawTy ev_peel
      subst hm98
      obtain ⟨b2, em, _, hnd1, raw_m, -⟩ := rawConvExpr_forall_inv raw1 ld_for
      obtain ⟨hm164, -, n1, b3, ed, hldom, raw_d⟩ :=
        last_binder_dom_raw_aux cs174.length (Nat.le_refl _) raw_m ev_ldom
      subst hm164
      obtain ⟨ext_sp, -, n2, b4, raw_hd, hns_hd⟩ :=
        collect_spine_raw_aux cs196.length (Nat.le_refl _) raw_d ev_sp
      have hldom_mono : ∀ k₁ k₂ e d, k₁ ≤ k₂ →
          Binding.FamilyOf.lastDom cHost k₁ e = some d →
          Binding.FamilyOf.lastDom cHost k₂ e = some d := by
        intro k₁
        induction k₁ with
        | zero => intro _ _ _ _ h; simp [Binding.FamilyOf.lastDom] at h
        | succ k₁ ih =>
          intro k₂ e d hle h
          obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
          unfold Binding.FamilyOf.lastDom at h ⊢
          cases hnd : Binding.FamilyOf.node cHost e with
          | all d' b' =>
            rw [hnd] at h; dsimp only at h ⊢
            cases hb' : Binding.FamilyOf.node cHost b' with
            | all _ _ =>
              rw [hb'] at h; exact ih k₂' b' d (by omega) h
            | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _
            | lam _ _ | letE _ _ _ _ _ | share _ =>
              rw [hb'] at h; exact h
          | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _
          | lam _ _ | letE _ _ _ _ _ | share _ =>
            rw [hnd] at h; cases h
      have hsp_mono : ∀ k₁ k₂ e, k₁ ≤ k₂ →
          (∀ f a, Binding.FamilyOf.spineHead cHost k₁ e ≠ .app f a) →
          Binding.FamilyOf.spineHead cHost k₂ e = Binding.FamilyOf.spineHead cHost k₁ e := by
        intro k₁
        induction k₁ with
        | zero =>
          intro k₂ e _ hne
          simp only [Binding.FamilyOf.spineHead] at hne ⊢
          cases k₂ with
          | zero => rfl
          | succ k₂' =>
            unfold Binding.FamilyOf.spineHead
            cases hnd : Binding.FamilyOf.node cHost e with
            | app f a => exact (hne f a hnd).elim
            | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | lam _ _
            | all _ _ | letE _ _ _ _ _ | share _ => rfl
        | succ k₁ ih =>
          intro k₂ e hle hne
          obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
          unfold Binding.FamilyOf.spineHead at hne ⊢
          cases hnd : Binding.FamilyOf.node cHost e with
          | app f a =>
            rw [hnd] at hne; dsimp only at hne ⊢
            exact ih k₂' f (by omega) hne
          | sort _ | var _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | lam _ _
          | all _ _ | letE _ _ _ _ _ | share _ => rfl
      let nf := max n1 n2
      have hldom_nf := hldom_mono n1 nf em ed (Nat.le_max_left _ _) hldom
      obtain ⟨rIdx, uIdxs, t0, t0_b, hnd_hd, href_t0, hix_t0, ht0_rep⟩ :=
        rawConvExpr_const_inv raw_hd ld_const
      rw [node_of_not_share hns_hd] at hnd_hd
      have hsp_nf : Binding.FamilyOf.spineHead cHost nf ed = .ref rIdx uIdxs := by
        rw [hsp_mono n2 nf ed (Nat.le_max_right _ _) (by rw [hnd_hd]; intro _ _ h; cases h), hnd_hd]
      have hmot : Binding.FamilyOf.motiveCarrierAt cHost rc 0 nf = some (Core.ixAddr t0_b) := by
        unfold Binding.FamilyOf.motiveCarrierAt
        rw [Nat.add_zero, hpeel]
        simp only [bind, Option.bind, Binding.FamilyOf.domOf, hnd1, hldom_nf,
          Binding.FamilyOf.refHeadAt, hsp_nf]
        rw [hix_t0]
        exact href_t0
      exact ⟨nf, t0_b, hmot, ht0_rep⟩
    rcases get_ci_loads_rec_is_recr_or_rPrj hS hab ev_ci hsub16 ld_rec hcx with
      ⟨rc, hrc⟩ | ⟨⟨idx, a⟩, hrprj⟩
    · obtain ⟨blobs, hraw⟩ := hrec_raw.1 rc hrc
      obtain ⟨nf, t0_b, hmot, ht0_rep⟩ := extract_carrier hraw
      obtain ⟨ct0, j, blk, ib_b, cib, ms, ind, hct0, hct0_info, hib_rep, hib_eq, hcib, hms, hmj⟩ :=
        get_ci_loads_induct_is_iprj hS hcov ht0_rep ev_ci_t0 hsub266 ld_ind
      subst hr hh hib_eq
      exact ⟨ev_ci.heap_extends.trans (ev_peel.heap_extends.trans (ev_ldom.heap_extends.trans
        (ev_sp.heap_extends.trans ev_ci_t0.heap_extends))),
        cx, ib_b, cib, ms, j, ind, Core.ixAddr t0_b, ct0, hcx, hib_rep, hcib, hms, hmj,
        hct0, hct0_info, Or.inl ⟨rc, nf, hrc, hmot⟩⟩
    · obtain ⟨ca, rs, rc, blobs, hca, hca_muts, hca_k, hraw⟩ := hrec_raw.2 idx a hrprj
      obtain ⟨nf, t0_b, hmot, ht0_rep⟩ := extract_carrier hraw
      obtain ⟨ct0, j, blk, ib_b, cib, ms, ind, hct0, hct0_info, hib_rep, hib_eq, hcib, hms, hmj⟩ :=
        get_ci_loads_induct_is_iprj hS hcov ht0_rep ev_ci_t0 hsub266 ld_ind
      subst hr hh hib_eq
      have hu_t0 : UsedRef E₀ a (Core.ixAddr t0_b) :=
        motiveCarrierAt_usedRef hca hca_muts hca_k hmot
      exact ⟨ev_ci.heap_extends.trans (ev_peel.heap_extends.trans (ev_ldom.heap_extends.trans
        (ev_sp.heap_extends.trans ev_ci_t0.heap_extends))),
        cx, ib_b, cib, ms, j, ind, Core.ixAddr t0_b, ct0, hcx, hib_rep, hcib, hms, hmj,
        hct0, hct0_info, Or.inr ⟨idx, a, ca, rs, rc, nf, hrprj, hca, hca_muts, hca_k, hmot, hu_t0⟩⟩

private theorem motiveCarrierAt_unique (c : Ixon.Constant) (rc : Ixon.Recursor) (i n₁ n₂ : Nat)
    {a₁ a₂ : _root_.Address}
    (h1 : Binding.FamilyOf.motiveCarrierAt c rc i n₁ = some a₁)
    (h2 : Binding.FamilyOf.motiveCarrierAt c rc i n₂ = some a₂) : a₁ = a₂ := by
  unfold Binding.FamilyOf.motiveCarrierAt at h1 h2
  cases hp : Binding.FamilyOf.peel c (rc.params.toNat + i) rc.typ with
  | none => rw [hp] at h1; simp at h1
  | some e =>
    rw [hp] at h1 h2; dsimp only [bind, Option.bind] at h1 h2
    cases hd : Binding.FamilyOf.domOf c e with
    | none => rw [hd] at h1; simp at h1
    | some m =>
      rw [hd] at h1 h2; dsimp only [bind, Option.bind] at h1 h2
      cases hl1 : Binding.FamilyOf.lastDom c n₁ m with
      | none => rw [hl1] at h1; simp at h1
      | some d₁ =>
        cases hl2 : Binding.FamilyOf.lastDom c n₂ m with
        | none => rw [hl2] at h2; simp at h2
        | some d₂ =>
          have hd_eq : d₁ = d₂ := lastDom_unique c n₁ n₂ hl1 hl2
          subst hd_eq
          rw [hl1] at h1; rw [hl2] at h2; dsimp only [bind, Option.bind] at h1 h2
          unfold Binding.FamilyOf.refHeadAt at h1 h2
          have hna1 : ∀ f a, Binding.FamilyOf.spineHead c n₁ d₁ ≠ .app f a := by
            intro f a he; rw [he] at h1; cases h1
          have hna2 : ∀ f a, Binding.FamilyOf.spineHead c n₂ d₁ ≠ .app f a := by
            intro f a he; rw [he] at h2; cases h2
          have hsp_eq := spineHead_unique c n₁ n₂ hna1 hna2
          rw [hsp_eq] at h1
          exact Option.some.inj (h1.symm.trans h2)

/-- **`KernelModeled::rec_family_block` is deterministic** in the run's store: two calls on the
same recursor address return the same family block address. -/
theorem rec_family_block_det {calls cs₁ cs₂ : List (Call F)} {E₀ : Ixon.Env}
    {x ib₁ ib₂ : _root_.Address} {xa₁ xa₂ r₁ r₂ : SourceValue F} {h₁ h₁' h₂ h₂' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hx₁ : BaseSeams.addr h₁ xa₁ x) (hx₂ : BaseSeams.addr h₂ xa₂ x)
    (ev₁ : ObsFn Obs.W "KernelModeled::rec_family_block" [xa₁] h₁ r₁ h₁' cs₁)
    (ev₂ : ObsFn Obs.W "KernelModeled::rec_family_block" [xa₂] h₂ r₂ h₂' cs₂)
    (hsub₁ : ∀ cl ∈ cs₁, cl ∈ calls) (hsub₂ : ∀ cl ∈ cs₂, cl ∈ calls)
    (hr₁ : BaseSeams.addr h₁' r₁ ib₁) (hr₂ : BaseSeams.addr h₂' r₂ ib₂) :
    ib₁ = ib₂ := by
  obtain ⟨-, cx₁, ib_b₁, -, -, j₁, -, t0₁, ct0₁, hcx₁, hib₁_rep, -, -, -, hct0₁, hct0₁_info, hk₁⟩ :=
    rec_family_block_spec hS hcov hx₁ ev₁ hsub₁
  obtain ⟨-, cx₂, ib_b₂, -, -, j₂, -, t0₂, ct0₂, hcx₂, hib₂_rep, -, -, -, hct0₂, hct0₂_info, hk₂⟩ :=
    rec_family_block_spec hS hcov hx₂ ev₂ hsub₂
  have hcx_eq : cx₁ = cx₂ := Option.some.inj (hcx₁.symm.trans hcx₂)
  subst cx₂
  have ht0_eq : t0₁ = t0₂ := by
    rcases hk₁ with ⟨rc₁, n₁, hinfo₁, hmot₁⟩ | ⟨idx₁, a₁, ca₁, rs₁, rc₁, n₁, hinfo₁, hca₁, hms₁, hmk₁, hmot₁, -⟩
    · rcases hk₂ with ⟨rc₂, n₂, hinfo₂, hmot₂⟩ | ⟨_, _, _, _, _, _, hinfo₂, -⟩
      · have hrc : rc₁ = rc₂ := Ixon.ConstantInfo.recr.inj (hinfo₁.symm.trans hinfo₂)
        subst rc₂
        exact motiveCarrierAt_unique cx₁ rc₁ 0 n₁ n₂ hmot₁ hmot₂
      · rw [hinfo₁] at hinfo₂; cases hinfo₂
    · rcases hk₂ with ⟨_, _, hinfo₂, -⟩ | ⟨idx₂, a₂, ca₂, rs₂, rc₂, n₂, hinfo₂, hca₂, hms₂, hmk₂, hmot₂, -⟩
      · rw [hinfo₁] at hinfo₂; cases hinfo₂
      · have hp := Ixon.ConstantInfo.rPrj.inj (hinfo₁.symm.trans hinfo₂)
        injection hp with hidx_eq ha_eq
        subst hidx_eq ha_eq
        have hca_eq : ca₁ = ca₂ := Option.some.inj (hca₁.symm.trans hca₂)
        subst ca₂
        have hrs_eq : rs₁ = rs₂ := Ixon.ConstantInfo.muts.inj (hms₁.symm.trans hms₂)
        subst rs₂
        have hrc_eq : rc₁ = rc₂ := Ixon.MutConst.recr.inj (Option.some.inj (hmk₁.symm.trans hmk₂))
        subst rc₂
        exact motiveCarrierAt_unique ca₁ rc₁ 0 n₁ n₂ hmot₁ hmot₂
  subst t0₂
  have hct_eq : ct0₁ = ct0₂ := Option.some.inj (hct0₁.symm.trans hct0₂)
  subst ct0₂
  have hib_eq : Core.ixAddr ib_b₁ = Core.ixAddr ib_b₂ := by
    have hp := Ixon.ConstantInfo.iPrj.inj (hct0₁_info.symm.trans hct0₂_info)
    injection hp
  obtain ⟨b1, hb1, rfl⟩ := hr₁
  obtain ⟨b2, hb2, rfl⟩ := hr₂
  have heq1 : b1 = ib_b₁ := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb1 hib₁_rep
  have heq2 : b2 = ib_b₂ := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb2 hib₂_rep
  rw [heq1, heq2]
  exact hib_eq

/-! ## `check_const` on `.rPrj` always takes `Rec_other` -/

private theorem is_muts_block_of_muts {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {a : _root_.Address} {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {x_a r : SourceValue F} {h h' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (ha : BaseSeams.addr h x_a a)
    (hc : recordOf E₀ a = some c) (hms : c.info = .muts ms)
    (ev : ObsFn Obs.W "KernelCheck::is_muts_block" [x_a] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    Heap.Extends h h' ∧ r = .field 1 := by
  match Obs.«KernelCheck::is_muts_block».obs ev with
  | .Muts (ev14 := ev14) (he90 := hr) (he91 := hh) .. =>
    exact ⟨hh ▸ ev14.heap_extends, hr⟩
  | .other (cs12 := cs12) (ev14 := ev14) (hne93 := hne) (hc99 := hcs) .. =>
    exfalso
    obtain ⟨-, _, c', -, hh, haddr, -, hexact, hrep, -⟩ := Claim.load_verified_constant_de ha ev14
    have hcc : c' = c :=
      hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
        (Claim.hashed_mono (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) hh) haddr hexact
    subst c'
    obtain ⟨infoVal, _, _, _, _, hmk, hinfo, -, -, -, -⟩ := hrep
    rw [hms] at hinfo
    obtain ⟨mv, hmv, -⟩ := hinfo
    injection hmk with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hmv
    exact hne [mv] rfl hmv

private theorem peel_n_foralls_raw_any {c : Ixon.Constant} {recurAddrs : List _root_.Address} :
    ∀ (m : Nat) {blobs : List (_root_.Address × ByteArray)} {bnd : Nat} {e : Ixon.Expr}
      {h h' : Heap F} {x_e x_n r : SourceValue F} {cs : List (Call F)},
      cs.length ≤ m →
      Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bnd e x_e →
      ObsFn Obs.W "KernelCheck::peel_n_foralls" [x_e, x_n] h r h' cs →
      h' = h ∧ ∃ bnd' e', Ingress.RawConvExpr c.refs.toList recurAddrs c.univs.toList c.sharing.toList blobs h bnd' e' r
  | 0, blobs, bnd, e, h, h', x_e, x_n, r, cs, hlen, hraw, ev => by
    match Obs.«KernelCheck::peel_n_foralls».obs ev with
    | .n0 (he16 := hr) (he17 := hh) .. =>
      subst hr hh
      exact ⟨rfl, bnd, e, hraw⟩
    | .other (hc89 := hc) .. => simp [hc] at hlen
  | m + 1, blobs, bnd, e, h, h', x_e, x_n, r, cs, hlen, hraw, ev => by
    match Obs.«KernelCheck::peel_n_foralls».obs ev with
    | .n0 (he16 := hr) (he17 := hh) .. =>
      subst hr hh
      exact ⟨rfl, bnd, e, hraw⟩
    | .other (cs62 := cs62) (ld34 := hld) (ev64 := ev_rec) (hc89 := hc) .. =>
      have hlen' : cs62.length ≤ m := by
        rw [hc] at hlen; simp only [List.length_cons] at hlen; omega
      obtain ⟨_, _, _, -, -, rawBody⟩ := rawConvExpr_forall_inv hraw hld
      exact peel_n_foralls_raw_any m hlen' rawBody ev_rec

private theorem rprj_member_of_load {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {ab : Bytes.Address} {ap ptr : SourceValue F} {h h' : Heap F}
    {c : Ixon.Constant} {idx : UInt64} {blk : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hab : Bytes.RepAddressRef Core.addrTy h ab ap)
    (ev : ObsFn Obs.W "Ingress::get_ci" [ap] h ptr h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hc : recordOf E₀ (Core.ixAddr ab) = some c)
    (hrprj : c.info = .rPrj ⟨idx, blk⟩) :
    ∃ cb, recordOf E₀ blk = some cb ∧ ConstAddrOf blk cb (Core.ixAddr ab) := by
  obtain ⟨raw, c', -, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hab ev
  have hcc : c' = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
    (Core.hashed_mono hsub hh) hba hx
  subst c'
  have hproj : Assembly.IsProjInfo c.info := by rw [hrprj]; exact True.intro
  obtain ⟨hcanon, hab_eq⟩ := Claim.proj_canon hba hx htv hproj
  obtain ⟨cb, ms, rc, hbl, hmem, -⟩ := hhead.rPrj idx blk hrprj
  obtain ⟨hrec, hinfo⟩ := (hbl.mono hsub).stored hcov
  have hcm : c = memberProjection blk idx.toNat (.recr rc) := by
    rw [Claim.memberProjection_recr, ← hrprj]
    exact hcanon
  rw [hcm] at hab_eq
  exact ⟨cb, hrec, Or.inr ⟨ms, idx.toNat, .recr rc, hinfo,
    by rw [← Array.getElem?_toList]; exact hmem, Or.inl hab_eq⟩⟩

/-- **`KernelCheck::check_const` on any recursor projection record `.rPrj ⟨idx, a⟩` takes the
modeled `Rec_other` arm**: `a` is a `RecBlock`, `block_is_modeled` answers non-zero on its family
inductive block `ib`, `check_family [rc, ib, a]` runs inside `check_const`, and `a` uses `t0`
(an `.iPrj` of `ib`). -/
theorem rprj_check_const_rec_other {calls cs₁ cs₂ : List (Call F)} {E₀ : Ixon.Env}
    {t : Ix.Kernel.RoleTable} {bAddr x a : _root_.Address} {lim : Option Nat}
    {cx : Ixon.Constant} {idx : UInt64}
    {rc xx ptr v_ci r : SourceValue F} {h h₁ h₂ : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hrc : Claim.RCLimRep t bAddr lim h rc)
    (hx : BaseSeams.addr h xx x)
    (hcx : recordOf E₀ x = some cx) (hrprj : cx.info = .rPrj ⟨idx, a⟩)
    (ev_ci : ObsFn Obs.W "Ingress::get_ci" [xx] h ptr h₁ cs₁)
    (hld : loadValue h₁ ptr = .ok v_ci)
    (ev_chk : ObsFn Obs.W "KernelCheck::check_const" [rc, v_ci, xx] h₁ r h₂ cs₂)
    (hsub₁ : ∀ cl ∈ cs₁, cl ∈ calls) (hsub₂ : ∀ cl ∈ cs₂, cl ∈ calls) :
    RecBlock E₀ a ∧
      ∃ (ca : Ixon.Constant) (ib t0 : _root_.Address) (cib ct0 : Ixon.Constant)
        (ms_ib : Array Ixon.MutConst) (j : UInt64) (ind : Ixon.Inductive)
        (cs_fam : List (Call F))
        (m_bm m_bm' : Heap F) (xb_bm v_bm : SourceValue F) (cs_bm : List (Call F)),
        recordOf E₀ a = some ca ∧ ConstAddrOf a ca x ∧
        recordOf E₀ ib = some cib ∧ cib.info = .muts ms_ib ∧ ms_ib[j.toNat]? = some (.indc ind) ∧
        recordOf E₀ t0 = some ct0 ∧ ct0.info = .iPrj ⟨j, ib⟩ ∧ UsedRef E₀ a t0 ∧
        (∃ m_rfb m_rfb' r_rfb cs_rfb, BaseSeams.addr m_rfb xx x ∧ BaseSeams.addr m_rfb' r_rfb ib ∧
          ObsFn Obs.W "KernelModeled::rec_family_block" [xx] m_rfb r_rfb m_rfb' cs_rfb ∧
          ∀ cl ∈ cs_rfb, cl ∈ cs₂) ∧
        Heap.Extends h₁ m_bm ∧ BaseSeams.addr m_bm xb_bm ib ∧
        ObsFn Obs.W "KernelModeled::block_is_modeled" [xb_bm] m_bm v_bm m_bm' cs_bm ∧
        v_bm ≠ .field 0 ∧ (∀ cl ∈ cs_bm, cl ∈ cs₂) ∧
        FamilyCallAtLim calls bAddr t ib a lim cs_fam ∧ (∀ cl ∈ cs_fam, cl ∈ cs₂) := by
  obtain ⟨ab, hab, rfl⟩ := hx
  obtain ⟨rawX, cx', -, hhX, haddrX, hexactX, -, hhead⟩ := Claim.get_ci_head hab ev_ci
  have hcc : cx' = cx :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcx)
      (Claim.hashed_mono hsub₁ hhX) haddrX hexactX
  subst cx'
  obtain ⟨ca, rs, rc_m, hbl, hmem_rc, _, _, _, _, _, _, _, _, x_blk, b_a, hld_rec, hba_rep, hba_eq⟩ :=
    hhead.rPrj idx a hrprj
  have hv_eq : v_ci = .construct "KernelTypes::KConstantInfo" "Rec" _ :=
    Except.ok.inj (hld.symm.trans hld_rec)
  obtain ⟨hca, hca_muts⟩ := (hbl.mono hsub₁).stored hcov
  have hmem_arr : rs[idx.toNat]? = some (.recr rc_m) := by
    rw [← Array.getElem?_toList]; exact hmem_rc
  have hca_pos : 0 < rs.size := by
    have := (Array.getElem?_eq_some_iff.mp hmem_arr).1; omega
  have hca_const : ConstAddrOf a ca (Core.ixAddr ab) := by
    obtain ⟨ca', hca', hca_of⟩ := rprj_member_of_load hS hcov hab ev_ci hsub₁ hcx hrprj
    have e : ca' = ca := Option.some.inj (hca'.symm.trans hca)
    subst e; exact hca_of
  have ext_ci := ev_ci.heap_extends
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) ..
  | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
  | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
  | .Induct_n0 (hv1240 := hv) .. | .Induct_other_n0 (hv1240 := hv) ..
  | .Induct_other_other (hv1240 := hv) ..
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. =>
    rw [hv_eq] at hv; exact absurd (Value.construct.inj hv).2.1 (by decide)
  | .Rec_n0 (cs2940 := cs_cbk) (cs3066 := cs_crm) (hv2727 := hv)
      (ev14 := e1) (ev2801 := e2) (hm2865 := hm) (ev2838 := e3) (ev2882 := e4)
      (ev2912 := e5) (ev2942 := ev_cbk) (ev2964 := ev_rfb) (ev2986 := ev_bm)
      (ev3068 := ev_crm) (hc3093 := hc) .. =>
    exfalso
    rw [hv_eq] at hv
    injection hv with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    have hx_rb : x_blk = _ := hargs.2.2.2.2.2.2.2.2.2.1
    have ext_cbk : Heap.Extends h₁ _ :=
      e1.heap_extends.trans (e2.heap_extends.trans ((hm ▸ Heap.Extends.snoc _ _).trans
        (e3.heap_extends.trans (e4.heap_extends.trans e5.heap_extends))))
    have hrec_a_at : Ix.Cert.recordAt E₀ a = some ca :=
      (hS.recordOf_eq_recordAt a).symm.trans hca
    have hunif := Claim.check_block_member_kinds_uniform hS hrec_a_at hca_muts
      ⟨b_a, hx_rb ▸ Bytes.repAddressRef_heapMono₂ Core.addrTy ext_cbk hba_rep, hba_eq⟩
      ev_cbk (fun cl hcl => hsub₂ cl (by rw [hc]; simp [hcl]))
    have hall_rec : ∀ m ∈ rs.toList, ∃ r, m = .recr r := by
      rcases hunif with hd | hi | hr
      · obtain ⟨d, hd⟩ := hd (.recr rc_m) (List.mem_of_getElem? hmem_rc); cases hd
      · obtain ⟨i, hi⟩ := hi (.recr rc_m) (List.mem_of_getElem? hmem_rc); cases hi
      · exact hr
    match Obs.«KernelCheck::check_recursor_member».obs ev_crm with
    | .run (v72 := v72) (m73 := m73) (cs140 := cs_p) (cs276 := cs_m1) (cs290 := cs_m2) (hv15 := hv_crm)
        (ev85 := ev_r2p) (ev142 := ev_ci_p) (ld136 := ld_p) (ev233 := ev_bm_p)
        (ev278 := ev_m1) (ev292 := ev_m2) (op272 := op_mul1) (ev314 := ev_aeq)
        (op308 := op_sub) (op264 := op_mul2) (heq357 := h0) (hc898 := hc_crm) .. =>
      rw [hv_eq] at hv_crm
      injection hv_crm with _ _ hargs'
      simp only [List.cons.injEq, and_true] at hargs'
      have hx_rb' : x_blk = _ := hargs'.2.2.2.2.2.2.2.2.2.1
      have ext_to_crm := ext_cbk.trans (ev_cbk.heap_extends.trans
        (ev_rfb.heap_extends.trans ev_bm.heap_extends))
      have hv72_addr : ∃ b72 : Bytes.Address, Bytes.RepAddressRef Core.addrTy m73 b72 v72 := by
        obtain ⟨ca', rs', rc', blobs', -, -, -, hraw_rec⟩ :=
          (get_ci_of_rec_raw_uncond hS hcov hab ev_ci hsub₁ hld hcx).2 idx a hrprj
        obtain ⟨-, -, -, -, -, -, tyPtr, _, _, _, -, -, hv_raw, rawTy, -⟩ := hraw_rec
        rw [hv_eq] at hv_raw
        injection hv_raw with _ _ hargs_r
        simp only [List.cons.injEq, and_true] at hargs_r
        have hty_eq : tyPtr = _ := hargs_r.2.1.symm.trans hargs'.2.1
        rw [hty_eq] at rawTy
        have rawTy_crm := rawTy.mono ext_to_crm (fun _ hm => hm)
        match Obs.«KernelCheck::rec_to_parent_addr».obs ev_r2p with
        | .run (cs48 := cs48) (cs115 := cs115) (ev50 := ev_peel) (ld78 := ld_for)
            (ev117 := ev_sp) (ld154 := ld_const) (he174 := hr_r2p) (he175 := hh_r2p) .. =>
          obtain ⟨hm38, _, _, raw1⟩ :=
            peel_n_foralls_raw_any cs48.length (Nat.le_refl _) rawTy_crm ev_peel
          subst hm38
          obtain ⟨_, _, _, -, rawMaj, -⟩ := rawConvExpr_forall_inv raw1 ld_for
          obtain ⟨-, -, _, _, rawHd, -⟩ :=
            collect_spine_raw_aux cs115.length (Nat.le_refl _) rawMaj ev_sp
          rcases rawConvExpr_const_inv_any rawHd ld_const with
            ⟨_, _, _, t0_b, -, -, -, ht0_rep⟩ | ⟨_, _, _, t0_b, -, -, -, ht0_rep⟩
          · subst hr_r2p hh_r2p; exact ⟨t0_b, ht0_rep⟩
          · subst hr_r2p hh_r2p; exact ⟨t0_b, ht0_rep⟩
      obtain ⟨b72, hb72⟩ := hv72_addr
      obtain ⟨-, j_p, blk_p, b_p, cp, msp, indp, -, -, hbp_rep, hbp_eq, hcp, hmsp, hmj⟩ :=
        get_ci_loads_induct_is_iprj hS hcov hb72 ev_ci_p
          (fun cl hcl => hsub₂ cl (by rw [hc]; simp [hc_crm, hcl])) ld_p
      subst hbp_eq
      have ext_m1 := ext_to_crm.trans (ev_r2p.heap_extends.trans
        (ev_ci_p.heap_extends.trans ev_bm_p.heap_extends))
      have ha_m1 : Bytes.RepAddressRef Core.addrTy _ b_a _ :=
        hx_rb' ▸ Bytes.repAddressRef_heapMono₂ Core.addrTy ext_m1 hba_rep
      obtain ⟨ext_m1', hm1_eq⟩ :=
        is_muts_block_of_muts hS ⟨b_a, ha_m1, hba_eq⟩ hca hca_muts ev_m1
          (fun cl hcl => hsub₂ cl (by rw [hc]; simp [hc_crm, hcl]))
      have hp_m2 := Bytes.repAddressRef_heapMono₂ Core.addrTy
        (ev_bm_p.heap_extends.trans ext_m1') hbp_rep
      obtain ⟨ext_m2', hm2_eq⟩ :=
        is_muts_block_of_muts hS ⟨b_p, hp_m2, rfl⟩ hcp hmsp ev_m2
          (fun cl hcl => hsub₂ cl (by rw [hc]; simp [hc_crm, hcl]))
      obtain ⟨haeq, -⟩ := Lib.address_eq_spec ev_aeq
        (Bytes.repAddressRef_heapMono₂ Core.addrTy (ext_m1'.trans ext_m2') ha_m1)
        (Bytes.repAddressRef_heapMono₂ Core.addrTy ext_m2' hp_m2)
      have hba_bp : b_a = b_p := by
        by_cases he : b_a = b_p
        · exact he
        · rw [ite_eq_right he] at haeq
          rw [hm1_eq, hm2_eq] at op_mul1
          simp only [evalBinOp, mul_one, Except.ok.injEq] at op_mul1
          subst op_mul1
          rw [haeq] at op_sub
          simp only [evalBinOp, sub_zero, Except.ok.injEq] at op_sub
          subst op_sub
          simp only [evalBinOp, mul_one, Except.ok.injEq] at op_mul2
          exact absurd (Value.field.inj (op_mul2.trans h0)) one_ne_zero
      subst hba_bp
      rw [hba_eq] at hcp
      have hcp_eq : cp = ca := Option.some.inj (hcp.symm.trans hca)
      subst cp
      have hmsp_eq : msp = rs := Ixon.ConstantInfo.muts.inj (hmsp.symm.trans hca_muts)
      subst msp
      have hmem_ind : .indc indp ∈ rs.toList := by
        rw [← Array.getElem?_toList] at hmj
        exact List.mem_of_getElem? hmj
      obtain ⟨r', hr'⟩ := hall_rec (.indc indp) hmem_ind
      cases hr'
  | .Rec_other (cs2940 := cs_cbk) (cs2962 := cs_rfb) (cs2984 := cs_bm) (cs3155 := cs_fam)
      (hv2727 := hv) (ev14 := e1) (ev2801 := e2) (hm2865 := hm) (ev2838 := e3)
      (ev2882 := e4) (ev2912 := e5) (ev2942 := ev_cbk) (ev2964 := ev_rfb)
      (ev2986 := ev_bm) (hne3094 := hbm_ne0) (ev3157 := ev_cf) (hc3182 := hc) .. =>
    rw [hv_eq] at hv
    injection hv with _ _ hargs
    simp only [List.cons.injEq, and_true] at hargs
    have hx_rb : x_blk = _ := hargs.2.2.2.2.2.2.2.2.2.1
    have ext_cbk : Heap.Extends h₁ _ :=
      e1.heap_extends.trans (e2.heap_extends.trans ((hm ▸ Heap.Extends.snoc _ _).trans
        (e3.heap_extends.trans (e4.heap_extends.trans e5.heap_extends))))
    have hrec_a_at : Ix.Cert.recordAt E₀ a = some ca :=
      (hS.recordOf_eq_recordAt a).symm.trans hca
    have hunif := Claim.check_block_member_kinds_uniform hS hrec_a_at hca_muts
      ⟨b_a, hx_rb ▸ Bytes.repAddressRef_heapMono₂ Core.addrTy ext_cbk hba_rep, hba_eq⟩
      ev_cbk (fun cl hcl => hsub₂ cl (by rw [hc]; simp [hcl]))
    have hall_rec : ∀ m ∈ rs.toList, ∃ r, m = .recr r := by
      rcases hunif with hd | hi | hr
      · obtain ⟨d, hd⟩ := hd (.recr rc_m) (List.mem_of_getElem? hmem_rc); cases hd
      · obtain ⟨i, hi⟩ := hi (.recr rc_m) (List.mem_of_getElem? hmem_rc); cases hi
      · exact hr
    have hRB : RecBlock E₀ a := ⟨ca, rs, hca, hca_muts, hca_pos, hall_rec⟩
    have ext_to_rfb := ext_cbk.trans ev_cbk.heap_extends
    obtain ⟨ext_rfb, cx₂, ib_b, cib, ms_ib, j, ind, t0, ct0, hcx₂, hib_rep, hcib, hms_ib, hmj,
        hct0, hct0_info, hk_rfb⟩ :=
      rec_family_block_spec hS hcov
        ⟨ab, Bytes.repAddressRef_heapMono₂ Core.addrTy (ext_ci.trans ext_to_rfb) hab, rfl⟩
        ev_rfb (fun cl hcl => hsub₂ cl (by rw [hc]; simp [hcl]))
    have hcx₂_eq : cx₂ = cx := Option.some.inj (hcx₂.symm.trans hcx)
    subst cx₂
    have hu_t0 : UsedRef E₀ a t0 := by
      rcases hk_rfb with ⟨_, _, hbad, -⟩ | ⟨_, a', _, _, _, _, hrprj', -, -, -, -, hu⟩
      · rw [hrprj] at hbad; cases hbad
      · have hp := Ixon.ConstantInfo.rPrj.inj (hrprj.symm.trans hrprj')
        injection hp with _ ha_eq; subst ha_eq; exact hu
    have ext_to_bm := ext_to_rfb.trans ext_rfb
    have ext_to_cf := ext_to_bm.trans ev_bm.heap_extends
    have hfc : FamilyCallAtLim calls bAddr t (Core.ixAddr ib_b) a lim cs_fam :=
      ⟨_, _, rc, _, _, r,
        hrc.mono (ext_ci.trans ext_to_cf),
        ⟨ib_b, Bytes.repAddressRef_heapMono₂ Core.addrTy ev_bm.heap_extends hib_rep, rfl⟩,
        ⟨b_a, hx_rb ▸ Bytes.repAddressRef_heapMono₂ Core.addrTy ext_to_cf hba_rep, hba_eq⟩,
        ev_cf,
        hsub₂ _ (by rw [hc]; simp),
        fun cl hcl => hsub₂ cl (by rw [hc]; simp [hcl])⟩
    exact ⟨hRB, ca, Core.ixAddr ib_b, t0, cib, ct0, ms_ib, j, ind, cs_fam,
      _, _, _, _, cs_bm, hca, hca_const, hcib, hms_ib, hmj, hct0, hct0_info, hu_t0,
      ⟨_, _, _, cs_rfb,
        ⟨ab, Bytes.repAddressRef_heapMono₂ Core.addrTy (ext_ci.trans ext_to_rfb) hab, rfl⟩,
        ⟨ib_b, hib_rep, rfl⟩, ev_rfb, fun cl hcl => by rw [hc]; simp [hcl]⟩,
      ext_to_bm, ⟨ib_b, hib_rep, rfl⟩, ev_bm, hbm_ne0,
      fun cl hcl => by rw [hc]; simp [hcl],
      hfc, fun cl hcl => by rw [hc]; simp [hcl]⟩

end IxVM.Refinement.Typing
