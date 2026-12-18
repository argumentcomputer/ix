import IxVM_A_Refinement.Ingress.Decode
import IxVM_A_Refinement.StatementRel.LoadedReads
import IxVM_A_Refinement.Lib.Lists
import IxVM_A_Refinement.Lib.Words
import IxVM_A.Obs.KernelModeled

/-! # A family check whose family record is a standalone recursor record fails

`KernelCheck::check_const` checks a recursor whose family block is modeled through
`KernelModeled::check_family(rc, family, rec_block)`, with `rec_block` the block field of the
loaded recursor. For a standalone recursor record (`Ixon.ConstantInfo.recr`) that field is the
record's own address: `Ingress::get_ci`'s `Recr` arm passes the address to
`Convert::convert_recursor` as the block. Such a family check never succeeds.
`KernelModeled::family_recs` answers the one-element list of the record (its `Recr` arm), so
the family check passes `n_recs = 1` to `KernelModeled::check_recs`, whose first iteration
asserts `nmot = n_recs` and `1 < nmot` ("a modeled recursor family with one motive"). This
holds of any standalone recursor record, one of a modeled family included: such a record is
refused by the family check.

* `check_recs_single_refused`: `check_recs` on a non-empty list with `n_recs = 1` fails.
* `check_family_standalone_refused`: a family check whose family record is a standalone
  recursor record of the run's store fails.
-/

set_option linter.unusedVariables false

namespace IxVM.Refinement.Claim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement.Core
open IxVM_A (F)

/-- **`KernelModeled::check_recs` fails on a non-empty list with one recursor claimed**: its
first iteration asserts `nmot = n_recs` and `1 < nmot`. -/
theorem check_recs_single_refused
    {x_rc x_ta x_blk x_recs x_k x_np x_uo x_bnl x_fam x_form
      r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address}
    {bs : List Bytes.Address}
    (hrep : RepList addrListEnum (Bytes.RepAddressRef addrTy) h (b :: bs) x_recs)
    (ev : ObsFn Obs.W "KernelModeled::check_recs"
      [x_rc, x_ta, x_blk, x_recs, .field 1, x_k, x_np, x_uo,
        x_bnl, x_fam, x_form] h r h' cs) : False := by
  match Obs.«KernelModeled::check_recs».obs ev with
  | .Nil (ld12 := ld12) .. => exact absurd (Lib.rep_nil_of_load hrep ld12) (by simp)
  | .Cons (heq273 := hmot) (ev298 := evlt) (heq320 := hlt) .. =>
    subst hmot hlt
    obtain ⟨-, -, hiff, -, -⟩ := Lib.less_than_fields_field evlt
    exact absurd (hiff.mp rfl) (lt_irrefl _)

/-- **A family check whose family record is a standalone recursor record of the run's store
fails** (module docstring): `family_recs` answers the record alone, and `check_recs` refuses a
family of one recursor. -/
theorem check_family_standalone_refused {calls cs : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀)
    {x_rc x_b x_rb r : SourceValue F} {h h' : Heap F} {ab : Bytes.Address}
    (hrb : Bytes.RepAddressRef addrTy h ab x_rb)
    (ev : ObsFn Obs.W "KernelModeled::check_family" [x_rc, x_b, x_rb] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    {c : Ixon.Constant} {rcr : Ixon.Recursor}
    (hc : IxVM.Consistency.recordOf E₀ (ixAddr ab) = some c) (hinfo : c.info = .recr rcr) :
    False := by
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (m_rqxrpcko := mBlk) (v839 := v839) (m840 := m840) (cs850 := cs850)
      (m_pjcdckev := mNoRole) (v861 := v861) (m862 := m862) (cs872 := cs872)
      (m_abyiehlh := mLenF)
      (ev_wsivmatu := evStrip) (ev_yqjbwijz := evOrd) (ev_jslsehjn := evBlk)
      (ev852 := ev852) (ev_ursqbimm := evNoRole) (ev874 := ev874)
      (ev_cwwgzxtj := evFlat) (ev1246 := evAux) (ev_hxcntopo := evLenF)
      (ev_fstnpxip := evRecs) (hc1474 := hc1474) .. =>
    have eBlk : Heap.Extends h mBlk :=
      evStrip.heap_extends.trans (evOrd.heap_extends.trans evBlk.heap_extends)
    have hrbBlk : Bytes.RepAddressRef addrTy mBlk ab x_rb :=
      Bytes.repAddressRef_heapMono₂ addrTy eBlk hrb
    -- `family_recs` answers the record alone: the record it loads is the stored recursor
    have hlist : RepList addrListEnum (Bytes.RepAddressRef addrTy) m840 [ab] v839 := by
      match Obs.«KernelModeled::family_recs».obs ev852 with
      | .Muts (cs12 := cs12) (ev14 := ev14) (hc165 := hcf) .. =>
        exfalso
        have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl =>
          hsub cl (by rw [hc1474]; simp [show cl ∈ cs850 by rw [hcf]; simp [hcl]])
        obtain ⟨-, bytes, c', -, hh, haddr, hexact, -, -, -, -, -, -, cRep⟩ :=
          Ingress.load_verified_constant_decode_bounded hrbBlk ev14
        have hcc : c' = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
          (Core.hashed_mono hsub12 hh) haddr hexact
        subst hcc
        obtain ⟨infoVal, shPtr, rfPtr, unPtr, bdPtr, hc_eq, hinfoRep, -, -, -, -⟩ := cRep
        have hinfo_eq := (List.cons.inj (Value.construct.inj hc_eq).2.2).1
        rw [hinfo] at hinfoRep
        obtain ⟨rv, hv, -⟩ := hinfoRep
        exact absurd (Value.construct.inj (hinfo_eq.trans hv)).2.1 (by decide)
      | .Recr (m2 := m2) (m197 := m197) (ev14 := ev14) (he183 := he183) (hm182 := hm182)
          (hm205 := hm205) .. =>
        subst hm205
        subst he183
        subst hm182
        have hb' : Bytes.RepAddressRef addrTy
            (m2 ++ [.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Nil" []]) ab x_rb :=
          Bytes.repAddressRef_heapMono₂ addrTy
            (ev14.heap_extends.trans (Heap.Extends.snoc m2 _)) hrbBlk
        exact Lib.rep_store_cons (Bytes.repAddressRef_heapMono₂ addrTy) hb'
          (Lib.rep_store_nil m2)
    -- its length is one
    have ev874' : ObsFn Obs.W (Instance.mk "Lists::length" [.ptr (.array .field 32)]).symbol
        [v839] mNoRole v861 m862 cs872 := by
      rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact ev874
    have hlR : RepList (Instance.mk "Lists::Node" [.ptr (.array .field 32)]).symbol
        (Bytes.RepAddressRef addrTy) mNoRole [ab] v839 := by
      rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]
      exact RepLinkedList.mono (Bytes.repAddressRef_heapMono₂ addrTy) evNoRole.heap_extends hlist
    obtain ⟨hv861, -⟩ := Lib.Lists.length_spec ev874' hlR
    have h1 : ((([ab] : List Bytes.Address).length : Nat) : F) = 1 := by simp
    rw [hv861, h1] at evRecs
    -- `check_recs` refuses a family of one recursor
    have eLenF : Heap.Extends m840 mLenF :=
      evNoRole.heap_extends.trans
        (ev874.heap_extends.trans
          (evFlat.heap_extends.trans (evAux.heap_extends.trans evLenF.heap_extends)))
    exact check_recs_single_refused
      (RepLinkedList.mono (Bytes.repAddressRef_heapMono₂ addrTy) eLenF hlist) evRecs

/-! ## The check of a standalone recursor record -/

/-- **No family check under `rc` with the family record `block` succeeds** at a heap after `h`,
its calls among `cs`. `KernelCheck::check_const`'s `Rec` arm runs such a check on its modeled
route; at a standalone recursor record this excludes that route. -/
def FamilyCheckRefused (rc block : SourceValue F) (h : Heap F) (cs : List (Call F)) : Prop :=
  ∀ (fb r : SourceValue F) (h₀ h₀' : Heap F) (cs₀ : List (Call F)), Heap.Extends h h₀ →
    (∀ cl ∈ cs₀, cl ∈ cs) →
    ¬ ObsFn Obs.W "KernelModeled::check_family" [rc, fb, block] h₀ r h₀' cs₀

/-- The load of a record that is a recursor in the run's store has the tag `Recr`. -/
private theorem load_recr_tag {calls cs : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) {ab : Bytes.Address} {x_addr : SourceValue F}
    {tag : String} {args : List (SourceValue F)} {x_sh x_rf x_un x_bd : SourceValue F}
    {h m : Heap F} (ha : Bytes.RepAddressRef addrTy h ab x_addr)
    (ev : ObsFn Obs.W "Ingress::load_verified_constant" [x_addr] h
      (.construct "Ixon::Constant" "Mk"
        [.construct "Ixon::ConstantInfo" tag args, x_sh, x_rf, x_un, x_bd]) m cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    {c : Ixon.Constant} {rcr : Ixon.Recursor}
    (hc : IxVM.Consistency.recordOf E₀ (ixAddr ab) = some c) (hinfo : c.info = .recr rcr) :
    tag = "Recr" := by
  obtain ⟨-, bytes, c', -, hh, haddr, hexact, -, -, -, -, -, -, cRep⟩ :=
    Ingress.load_verified_constant_decode_bounded ha ev
  have hcc : c' = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
    (Core.hashed_mono hsub hh) haddr hexact
  subst hcc
  obtain ⟨infoVal, shPtr, rfPtr, unPtr, bdPtr, hc_eq, hinfoRep, -, -, -, -⟩ := cRep
  have hinfo_eq := (List.cons.inj (Value.construct.inj hc_eq).2.2).1
  rw [hinfo] at hinfoRep
  obtain ⟨rv, hv, -⟩ := hinfoRep
  exact (Value.construct.inj (hinfo_eq.trans hv)).2.1

/-- **At a standalone recursor record, `Ingress::get_ci` answers a `Rec` value whose block field
is the address it was given**: its `Recr` arm passes the address to `Convert::convert_recursor`
as the block. -/
theorem get_ci_recr_block {calls cs : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) {ab : Bytes.Address} {x_addr ptr : SourceValue F}
    {h h' : Heap F} (ha : Bytes.RepAddressRef addrTy h ab x_addr)
    (ev : ObsFn Obs.W "Ingress::get_ci" [x_addr] h ptr h' cs) (hsub : ∀ cl ∈ cs, cl ∈ calls)
    {c : Ixon.Constant} {rcr : Ixon.Recursor}
    (hc : IxVM.Consistency.recordOf E₀ (ixAddr ab) = some c) (hinfo : c.info = .recr rcr)
    {levels type parameters indices motives minors rules k unsafeFlag block position :
      SourceValue F}
    (hld : loadValue h' ptr = .ok (.construct "KernelTypes::KConstantInfo" "Rec"
      [levels, type, parameters, indices, motives, minors, rules, k, unsafeFlag, block,
        position])) :
    block = x_addr := by
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (ev14 := ev14) (hc302 := hcs) .. | .Defn_other (ev14 := ev14) (hc423 := hcs) ..
  | .Axio (ev14 := ev14) (hc515 := hcs) .. | .Quot (ev14 := ev14) (hc606 := hcs) ..
  | .DPrj (ev14 := ev14) (hc675 := hcs) .. | .IPrj (ev14 := ev14) (hc750 := hcs) ..
  | .CPrj (ev14 := ev14) (hc851 := hcs) .. | .RPrj (ev14 := ev14) (hc926 := hcs) .. =>
    exact absurd (load_recr_tag hS ha ev14
      (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])) hc hinfo) (by decide)
  | .Recr (m978 := m978) (v977 := v977) (he981 := hr) (hm980 := hh) (ev987 := conv) .. =>
    match Obs.«Convert::convert_recursor».obs conv with
    | .run (he237 := hv) .. =>
      rw [hr, hh, loadValue_snoc_self m978 _, hv] at hld
      have hargs := (Value.construct.inj (Except.ok.inj hld)).2.2
      simp only [List.cons.injEq] at hargs
      exact hargs.2.2.2.2.2.2.2.2.2.1.symm

/-- **The family check of a standalone recursor record's checked value is refused**: the walk
loaded the record (a recursor in the run's store) at `ap` and the loaded `Rec` value's block field
is `ap` itself (`get_ci_recr_block`), at which no family check succeeds
(`check_family_standalone_refused`). -/
theorem familyCheckRefused_of_recr {calls cs_load cs_chk : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) {A : _root_.Address} {c : Ixon.Constant}
    {rcr : Ixon.Recursor} (hc : IxVM.Consistency.recordOf E₀ A = some c)
    (hinfo : c.info = .recr rcr) {h_pre m_chk : Heap F} {rc ap ptr : SourceValue F}
    (ha : BaseSeams.addr h_pre ap A) (ev_ld : ObsFn Obs.W "Ingress::get_ci" [ap] h_pre ptr m_chk cs_load)
    (hsub_ld : ∀ cl ∈ cs_load, cl ∈ calls)
    {levels type parameters indices motives minors rules k unsafeFlag block position :
      SourceValue F}
    (hld : loadValue m_chk ptr = .ok (.construct "KernelTypes::KConstantInfo" "Rec"
      [levels, type, parameters, indices, motives, minors, rules, k, unsafeFlag, block,
        position]))
    (hsub_chk : ∀ cl ∈ cs_chk, cl ∈ calls) :
    FamilyCheckRefused rc block m_chk cs_chk := by
  obtain ⟨ab, hab, rfl⟩ := ha
  have hblock := get_ci_recr_block hS hab ev_ld hsub_ld hc hinfo hld
  subst hblock
  intro fb r h₀ h₀' cs₀ hext hsub₀ evf
  exact check_family_standalone_refused hS
    (Bytes.repAddressRef_heapMono₂ addrTy (ev_ld.heap_extends.trans hext) hab) evf
    (fun cl hcl => hsub_chk cl (hsub₀ cl hcl)) hc hinfo

end IxVM.Refinement.Claim
