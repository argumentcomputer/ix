import IxVM_A_Refinement.Assembly.WalkGraph
import IxVM_A_Refinement.Claim.TopWalk
import IxVM_A.Obs.KernelModeled

/-! # The reference guards on a record checked inside a family -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement.Core
open IxVM.Refinement.Obs
open IxVM.Consistency
open IxVM_A (F)

set_option linter.unusedVariables false

/-! ## Top-level coverage equivalence -/

/-- Every address covered at a limit (`Claim.CoveredAt`) is `Typing.Covered`. -/
theorem covered_of_coveredAt_top {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {x : _root_.Address} (h : Claim.CoveredAt t lim x) : Covered t x :=
  Claim.covered_of_coveredAt h

/-! ## Non-block and safety guards for inner records -/

/-- **`KernelClaim::assert_not_block_ref` certifies a stored non-block record** in the run's store:
its `Muts` branch asserts `0 = 1`, so only the non-`Muts` branch succeeds after loading and hashing
the record. -/
theorem assert_not_block_ref_stored {calls cs : List (Call F)} {E₀ : Ixon.Env}
    {a : _root_.Address} {ap r : SourceValue F} {h h' : Heap F}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (ha : BaseSeams.addr h ap a)
    (ev : ObsFn Obs.W "KernelClaim::assert_not_block_ref" [ap] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    Heap.Extends h h' ∧ ∃ c, recordOf E₀ a = some c ∧ ¬ IsBlock c := by
  match Obs.«KernelClaim::assert_not_block_ref».obs ev with
  | .Muts (heq115 := heq) .. =>
    exact absurd (Value.field.inj heq) zero_ne_one
  | .other (cs12 := cs12) (x_info := x_info) (ev14 := ev14) (hne121 := hne)
      (he128 := hh) (hc129 := hcs) .. =>
    obtain ⟨ext, rawBytes, c, hsz, hhash, haddr, hd, he, hcRep, -⟩ :=
      Claim.load_verified_constant_de ha ev14
    have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
    have hrec : recordOf E₀ a = some c := by
      rw [← haddr]
      exact Claim.recordOf_hashed hS hH (Claim.hashed_mono hsub12 hhash) hsz hd he
    refine ⟨by rw [hh]; exact ext, c, hrec, ?_⟩
    rintro ⟨ms, hms⟩
    obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo, -, -, -, -⟩ := hcRep
    have hinfo_eq : x_info = infoVal := (List.cons.inj (Value.construct.inj hc_eq).2.2).1
    rw [← hinfo_eq, hms] at hinfo
    obtain ⟨mv, hmv, -⟩ := hinfo
    exact hne [mv] rfl hmv

/-- **`KernelModeled::assert_used_not_block` certifies that every used reference holds a stored
non-block record.** -/
theorem assert_used_not_block_spec {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (refs : List _root_.Address) :
    ∀ (i : Nat) {idxs : List Nat} {rp used r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)}, i + refs.length < 8589934592 →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs rp →
      Claim.RepSortedIdxFrom h idxs i used →
      ObsFn Obs.W "KernelModeled::assert_used_not_block" [rp, used, .field (i : F)] h r h' cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j, (hj : j < refs.length) → i + j ∈ idxs →
        ∃ c, recordOf E₀ refs[j] = some c ∧ ¬ IsBlock c := by
  induction refs with
  | nil => intro i idxs rp used r h h' cs hb hr hi ev hsub j hj; cases hj
  | cons a rest ih =>
    intro i idxs rp used r h h' cs hb hr hi ev hsub
    match Obs.«KernelModeled::assert_used_not_block».obs ev with
    | .Nil (ld_bolbylmd := ld) .. => cases Lib.rep_nil_of_load hr ld
    | .Cons (m_sszfdvej := mSeg) (cs_bixmeype := csHead) (cs_uirsovbz := csTail)
        (ld_bolbylmd := ld) (ev_ahqcgauk := evPop) (sg_opqpxwys := seg) (op_urfjlksd := op)
        (ev_tuyouizb := evRest) (hc_gtnunfxa := hcs) .. =>
      obtain ⟨_, _, he, ha, hrest⟩ := Lib.rep_cons_of_load hr ld
      injection he with he1 he2
      subst he1 he2
      obtain ⟨rfl, hiff, hiNext⟩ := Claim.sorted_pop_spec idxs (by simp at hb; omega) hi evPop
      have hsegSub : ∀ cl ∈ csHead, cl ∈ calls :=
        fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      have hseg : Heap.Extends h mSeg ∧
          (i ∈ idxs → ∃ c, recordOf E₀ a = some c ∧ ¬ IsBlock c) := by
        match seg with
        | .n1 (cs_hcikeilv := csNb) (ev_wlgujvgf := evnb) (hc_yfpefzhg := hcseg) .. =>
          have hnbSub : ∀ cl ∈ csNb, cl ∈ calls :=
            fun cl hcl => hsegSub cl (by rw [hcseg]; simp [hcl])
          obtain ⟨extNb, hnb⟩ := assert_not_block_ref_stored hS hH ha evnb hnbSub
          exact ⟨extNb, fun _ => hnb⟩
        | .other (hne_yeueqpng := hn) (he_eemargwo := hh) .. =>
          exact ⟨hh ▸ Heap.Extends.refl _, fun hm => (hn (hiff.mpr hm)).elim⟩
      obtain ⟨ext, hhead⟩ := hseg
      simp only [evalBinOp, Except.ok.injEq] at op
      subst op
      have hinc : (i : F) + 1 = ((i + 1 : Nat) : F) := by push_cast; rfl
      rw [hinc] at evRest
      have htailSub : ∀ cl ∈ csTail, cl ∈ calls :=
        fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      have htail := ih (i + 1) (by simp at hb ⊢; omega)
        (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext hrest)
        (hiNext.mono ext) evRest htailSub
      intro j hj hm
      cases j with
      | zero => exact hhead (by simpa only [Nat.add_zero] using hm)
      | succ j =>
        have hj' : j < rest.length := by simpa using hj
        exact htail j hj' (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm)

/-- **`KernelModeled::assert_inner_refs_safe` certifies non-inertness and `Covered ∨ NeedOk`**
for every used reference at a top-level limit (`some 80` or `none`). -/
theorem assert_inner_refs_safe_spec {calls : List (Call F)} {E₀ : Ixon.Env}
    {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    {refs : List _root_.Address} {idxs : List Nat} {rc rp used r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsz : refs.length < 8589934592)
    (hrc : Claim.RCLimRep t bAddr lim h rc)
    (hrp : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs rp)
    (hidx : Claim.RepSortedIdx h idxs used)
    (ev : ObsFn Obs.W "KernelModeled::assert_inner_refs_safe" [rc, rp, used] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    ∀ j, (hj : j < refs.length) → j ∈ idxs →
      ¬ InertAt t refs[j] ∧ (Covered t refs[j] ∨ NeedOk E₀ refs[j]) := by
  match Obs.«KernelModeled::assert_inner_refs_safe».obs ev with
  | .run (cs_svbeyhut := csSafe) (cs_xuynpgdd := csNb)
      (ev_mxwoukvn := evSafe) (ev_hemnmxwe := evNb) (hc_sgljalbe := hcs) .. =>
    have hsafeSub : ∀ cl ∈ csSafe, cl ∈ calls :=
      fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
    have hnbSub : ∀ cl ∈ csNb, cl ∈ calls :=
      fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
    have hfull := Claim.assert_safe_used_refs_full_spec hS refs 0
      (by simpa only [Nat.zero_add] using hsz) hrc hrp hidx evSafe hsafeSub
    have hnb := assert_used_not_block_spec hS hH refs 0
      (by simpa only [Nat.zero_add] using hsz)
      (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ evSafe.heap_extends hrp)
      (hidx.mono evSafe.heap_extends)
      evNb hnbSub
    intro j hj hm
    have hm0 : 0 + j ∈ idxs := by simpa only [Nat.zero_add] using hm
    obtain ⟨hAllow, hSafe⟩ := hfull j hj hm0
    refine ⟨Claim.refAllowed_not_inert_top hAllow hlim, ?_⟩
    by_cases hcov : Covered t refs[j]
    · exact Or.inl hcov
    · have hss := hSafe (fun hc => hcov (covered_of_coveredAt_top hc))
      obtain ⟨cx, hcx, hnotb⟩ := hnb j hj hm0
      obtain ⟨hlog, hown⟩ := hss cx hcx
      exact Or.inr ⟨cx, hcx, hnotb, hlog, hown⟩

end IxVM.Refinement.Typing
