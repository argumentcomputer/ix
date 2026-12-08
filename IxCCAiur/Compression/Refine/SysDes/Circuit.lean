import IxCCAiur.Compression.Refine.SysDes.CircuitRecord
import IxCCAiur.Compression.Refine.SysDes.VkCircuit
import IxCCAiur.Compression.Refine.StarkVerifier.OodQd

/-! Parsing the circuit list, circuit-graph validation (`validate_sys_circuit`), and its canonical
verifying-key material. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.SysDes

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (byteV Stream)
open Aiur.Library.List (RepList repList_heapMono₂)
open MultiStarkSource.Aggregate.Obs.Names («Lists::Node<Field>»)

/-! ## `validate_sys_circuit` refinement -/

theorem sysQuotientDegreeOf_eq (md : Nat) :
    sysQuotientDegreeOf md = CompressWrapPure.quotientDegreeOf md := rfl

private theorem prior_with_lt {ds : NatList} {n i : Nat} {dp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hds : RepNatList h ds dp) (hd : VkDigest.DegreesSmall ds)
    (hn : Canon n) (hi : Canon i)
    (ob : ObsFn W "VkDigest::prior" [dp, natV n, natV i] h r h' cs) :
    h' = h ∧ i < n ∧ vkPrior ds n i < 2 ^ 32 ∧ r = natV (vkPrior ds n i) := by
  obtain ⟨_, _, _, _, _, _, cmp, eq, subOne, subChild, lookup, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«VkDigest::prior».obs ob
  obtain ⟨hlt, rfl⟩ := lessThanFields_one hi hn cmp eq
  obtain rfl := VkDigest.subNat (a := n) (b := 1) (by omega) (by simpa [natV] using subOne)
  obtain rfl := VkDigest.subNat (a := n - 1) (b := i) (by omega) subChild
  have hj : Canon (n - 1 - i) := by unfold Canon at hn ⊢; omega
  obtain ⟨rfl, hb, ⟨rfl, _⟩⟩ := VkDigest.lookup_jumps 12 (by decide) hj hds lookup
  rw [vkPrior, VkDigest.vkGet_eq_get hb]
  exact ⟨rfl, hlt, hd _ (List.getElem_mem _), rfl⟩

private theorem prior_bound {ds : NatList} {n i B : Nat} {dp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hds : RepNatList h ds dp) (_hB : B < 2 ^ 32)
    (hdsB : ∀ x ∈ ds.toL, x ≤ B) (hn : Canon n) (hi : Canon i)
    (ob : ObsFn W "VkDigest::prior" [dp, natV n, natV i] h r h' cs) :
    h' = h ∧ i < n ∧ vkPrior ds n i ≤ B ∧ r = natV (vkPrior ds n i) := by
  obtain ⟨_, _, _, _, _, _, cmp, eq, subOne, subChild, lookup, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«VkDigest::prior».obs ob
  obtain ⟨hlt, rfl⟩ := lessThanFields_one hi hn cmp eq
  obtain rfl := VkDigest.subNat (a := n) (b := 1) (by omega) (by simpa [natV] using subOne)
  obtain rfl := VkDigest.subNat (a := n - 1) (b := i) (by omega) subChild
  have hj : Canon (n - 1 - i) := by unfold Canon at hn ⊢; omega
  obtain ⟨rfl, hb, ⟨rfl, _⟩⟩ := VkDigest.lookup_jumps 12 (by decide) hj hds lookup
  rw [vkPrior, VkDigest.vkGet_eq_get hb]
  exact ⟨rfl, hlt, hdsB _ (List.getElem_mem _), rfl⟩

private theorem node_deg_obs {nd : SysNode} {ds : NatList} {idx : Nat}
    {v dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon idx) (hd : VkDigest.DegreesSmall ds) (hnd : RepSysNode h nd v)
    (hds : RepNatList h ds dp)
    (ob : ObsFn W "SystemDeserialize::node_deg" [v, dp, natV idx] h r h' cs) :
    h' = h ∧ r = natV (vkNodeDegree nd ds idx) ∧ vkNodeDegree nd ds idx < 2 ^ 32 := by
  obtain ⟨rfl, hc⟩ := hnd
  rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::node_deg».obs ob with
    ⟨_, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, _, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, _, htag, rfl, rfl, _⟩ |
    ⟨_, _, _, _, _, htag, rfl, rfl, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, add, check, rfl, rfl, _⟩ |
    ⟨x, _, _, _, _, _, _, _, _, _, _, htag, ca, _⟩
  all_goals cases nd <;> simp [sysNodeV] at htag
  · exact ⟨rfl, rfl, by simp [vkNodeDegree]⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree]⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree]⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree]⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree]⟩
  · exact ⟨rfl, rfl, by simp [vkNodeDegree]⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hds hd hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hds hd hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax ha hb cm
    exact ⟨rfl, rfl, max_lt ha hb⟩
  · obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, ha, rfl⟩ := VkDigest.prior hds hd hn hc.1 ca
    obtain ⟨rfl, hb, rfl⟩ := VkDigest.prior hds hd hn hc.2 cb
    obtain rfl := natV_add add
    obtain ⟨rfl, hsum, _⟩ := VkDigest.checkedWord (by
      unfold Canon; change _ < 18446744069414584321; omega) check
    exact ⟨rfl, rfl, hsum⟩
  · subst x
    obtain ⟨rfl, hi, rfl⟩ := VkDigest.prior hds hd hn hc ca
    exact ⟨rfl, rfl, hi⟩

private theorem build_degs_obs : ∀ (ns : SysNodeList) {ds : NatList} {idx : Nat}
    {np dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + ns.toL.length < 2 ^ 32 → VkDigest.DegreesSmall ds →
    RepSysNodeList h ns np → RepNatList h ds dp →
    ObsFn W "SystemDeserialize::build_degs" [np, dp, natV idx] h r h' cs →
    Heap.Extends h h' ∧ (sysBuildDegs ns ds idx).ok = 1 ∧
      RepNatList h' (sysBuildDegs ns ds idx).val r ∧
      VkDigest.DegreesSmall (sysBuildDegs ns ds idx).val := by
  intro ns
  induction ns with
  | nil =>
    intro ds idx np dp r h h' cs _ hd hn hds ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_degs».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨Heap.Extends.refl _, rfl, hds, hd⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
  | cons nd rest ih =>
    intro ds idx np dp r h h' cs hidx hd hn hds ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_degs».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, m1, _, _, _, m2, ld, ed, hmem, hadd, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hn ld
    · obtain ⟨hrNd, hrRest⟩ := VkDigest.repConsParts hn ld
      have hiC : Canon idx := canon_of_lt32 (by simp [SysNodeList.toL] at hidx; omega)
      obtain ⟨rfl, rfl, hsmall⟩ := node_deg_obs hiC hd hrNd hds ed
      obtain rfl := natV_add_one hadd
      have hsmall' : VkDigest.DegreesSmall (.cons (vkNodeDegree nd ds idx) ds) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hsmall
        · exact hd _ htail
      have ext1 : Heap.Extends m1 m2 := by rw [hmem]; exact Heap.Extends.snoc _ _
      have hds' : RepNatList m2 (.cons (vkNodeDegree nd ds idx) ds)
          (.ptr (.enum «Lists::Node<Field>») m1.length) := by
        rw [hmem]
        unfold RepNatList at hds ⊢
        rw [fieldNodeEnum_eq] at hds ⊢
        exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt32 hsmall⟩ hds
      rw [← sysNodeNodeEnum_eq] at hrRest
      obtain ⟨ext2, hok, hrep, hsm⟩ :=
        ih (by simp [SysNodeList.toL] at hidx; omega) hsmall' (repSysNodeList_mono ext1 hrRest) hds' erec
      refine ⟨ext1.trans ext2, ?_, ?_, ?_⟩
      · dsimp +zetaHave only [sysBuildDegs]
        split_ifs with h
        · cases nd <;> simp at h; omega
        · exact hok
      · dsimp +zetaHave only [sysBuildDegs]
        split_ifs with h
        · cases nd <;> simp at h; omega
        · exact hrep
      · dsimp +zetaHave only [sysBuildDegs]
        split_ifs with h
        · cases nd <;> simp at h; omega
        · exact hsm

private theorem node_tdeg_obs {nd : SysNode} {ts : NatList} {idx cap : Nat}
    {v tp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon idx) (hcap1 : 1 ≤ cap) (hcap : cap < 2 ^ 31) (ht : ∀ x ∈ ts.toL, x ≤ cap)
    (hnd : RepSysNode h nd v) (hts : RepNatList h ts tp)
    (ob : ObsFn W "SystemDeserialize::node_tdeg" [v, tp, natV idx, natV cap] h r h' cs) :
    h' = h ∧ r = natV (sysNodeTdeg nd ts idx cap) ∧ sysNodeTdeg nd ts idx cap ≤ cap := by
  have hcap32 : cap < 2 ^ 32 := by omega
  obtain ⟨rfl, hc⟩ := hnd
  rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::node_tdeg».obs ob with
    ⟨htag, rfl, rfl, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, htag, ca, cb, cm, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, hadd, hlt, rfl, rfl, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, hadd, hlt, hne, rfl, rfl, _⟩ |
    ⟨x, _, _, _, _, _, htag, ca, _⟩ |
    ⟨hneT, hneA, hneS, hneM, hneN, rfl, rfl, _⟩
  · cases nd <;> simp [sysNodeV] at htag
    exact ⟨rfl, rfl, by simpa [sysNodeTdeg] using hcap1⟩
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hts hcap32 ht hn hc.1 ca
    obtain ⟨rfl, _, hb, rfl⟩ := prior_bound hts hcap32 ht hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax (by omega) (by omega) cm
    exact ⟨rfl, rfl, max_le ha hb⟩
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hts hcap32 ht hn hc.1 ca
    obtain ⟨rfl, _, hb, rfl⟩ := prior_bound hts hcap32 ht hn hc.2 cb
    obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax (by omega) (by omega) cm
    exact ⟨rfl, rfl, max_le ha hb⟩
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hts hcap32 ht hn hc.1 ca
    obtain ⟨rfl, _, hb, rfl⟩ := prior_bound hts hcap32 ht hn hc.2 cb
    obtain rfl := natV_add hadd
    obtain ⟨hltSum, rfl⟩ := lessThanFields_one (canon_of_lt32 (by omega)) (canon_of_lt32 hcap32) hlt rfl
    exact ⟨rfl, by simp [sysNodeTdeg, hltSum], by simp [sysNodeTdeg, hltSum]; omega⟩
  · cases nd with
    | mul ma mb =>
      simp [sysNodeV] at htag
      obtain ⟨rfl, rfl⟩ := htag
      obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hts hcap32 ht hn hc.1 ca
      obtain ⟨rfl, _, hb, rfl⟩ := prior_bound hts hcap32 ht hn hc.2 cb
      obtain rfl := natV_add hadd
      obtain ⟨_, _, hbit, rfl⟩ := lessThanFields_obs hlt
      rw [ZMod.val_natCast_of_lt (canon_of_lt32 (by omega)),
        ZMod.val_natCast_of_lt (canon_of_lt32 hcap32)] at hbit
      have hge : ¬ (vkPrior ts idx ma + vkPrior ts idx mb < cap) := by
        intro hlt'
        simp [hlt'] at hbit
        exact hne hbit
      exact ⟨rfl, by simp [sysNodeTdeg, hge], by simp [sysNodeTdeg, hge]⟩
    | _ => simp [sysNodeV] at htag
  · cases nd <;> simp [sysNodeV] at htag
    subst x
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hts hcap32 ht hn hc ca
    exact ⟨rfl, rfl, ha⟩
  · cases nd with
    | isTransition => exact (hneT [] rfl (by simp [sysNodeV])).elim
    | add ma mb => exact (hneA [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | sub ma mb => exact (hneS [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | mul ma mb => exact (hneM [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | neg ma => exact (hneN [natV ma] rfl (by simp [sysNodeV])).elim
    | _ => exact ⟨rfl, by simp [sysNodeTdeg, natV], by simp [sysNodeTdeg]⟩

private theorem build_tdegs_obs : ∀ (ns : SysNodeList) {ts : NatList} {idx cap : Nat}
    {np tp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + ns.toL.length < 2 ^ 32 → 1 ≤ cap → cap < 2 ^ 31 →
    (∀ x ∈ ts.toL, x ≤ cap) →
    RepSysNodeList h ns np → RepNatList h ts tp →
    ObsFn W "SystemDeserialize::build_tdegs" [np, tp, natV idx, natV cap] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (sysBuildTdegs ns ts idx cap) r ∧
      (∀ x ∈ (sysBuildTdegs ns ts idx cap).toL, x ≤ cap) := by
  intro ns
  induction ns with
  | nil =>
    intro ts idx cap np tp r h h' cs _ _ _ ht hn hts ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_tdegs».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨Heap.Extends.refl _, hts, ht⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
  | cons nd rest ih =>
    intro ts idx cap np tp r h h' cs hidx hcap1 hcap ht hn hts ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_tdegs».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, m1, _, _, _, m2, ld, et, hmem, hadd, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hn ld
    · obtain ⟨hrNd, hrRest⟩ := VkDigest.repConsParts hn ld
      have hiC : Canon idx := canon_of_lt32 (by simp [SysNodeList.toL] at hidx; omega)
      obtain ⟨rfl, rfl, hle⟩ := node_tdeg_obs hiC hcap1 hcap ht hrNd hts et
      obtain rfl := natV_add_one hadd
      have ht' : ∀ x ∈ (NatList.cons (sysNodeTdeg nd ts idx cap) ts).toL, x ≤ cap := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hle
        · exact ht x htail
      have ext1 : Heap.Extends m1 m2 := by rw [hmem]; exact Heap.Extends.snoc _ _
      have hts' : RepNatList m2 (.cons (sysNodeTdeg nd ts idx cap) ts)
          (.ptr (.enum «Lists::Node<Field>») m1.length) := by
        rw [hmem]
        unfold RepNatList at hts ⊢
        rw [fieldNodeEnum_eq] at hts ⊢
        exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt32 (by omega)⟩ hts
      rw [← sysNodeNodeEnum_eq] at hrRest
      obtain ⟨ext2, hrep, hbd⟩ :=
        ih (by simp [SysNodeList.toL] at hidx; omega) hcap1 hcap ht' (repSysNodeList_mono ext1 hrRest) hts' erec
      exact ⟨ext1.trans ext2, hrep, hbd⟩

private theorem or_bit_field {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (1 : F) - ((1 : F) - (a : F)) * ((1 : F) - (b : F)) =
      ((if (a == 1 || b == 1) = true then 1 else 0 : Nat) : F) := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp

private theorem node_has_s2_obs {nd : SysNode} {s2s : NatList} {idx : Nat}
    {v sp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon idx) (hs2 : ∀ x ∈ s2s.toL, x ≤ 1)
    (hnd : RepSysNode h nd v) (hsp : RepNatList h s2s sp)
    (ob : ObsFn W "SystemDeserialize::node_has_s2" [v, sp, natV idx] h r h' cs) :
    h' = h ∧ r = natV (sysNodeHasS2 nd s2s idx) ∧ sysNodeHasS2 nd s2s idx ≤ 1 := by
  obtain ⟨rfl, hc⟩ := hnd
  rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::node_has_s2».obs ob with
    ⟨src, _, _, _, _, htag, hsub, ez, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, s1, hh, s2, hm, s3, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, s1, hh, s2, hm, s3, _⟩ |
    ⟨a, b, _, _, _, _, _, _, _, _, _, _, _, _, htag, ca, cb, s1, hh, s2, hm, s3, _⟩ |
    ⟨x, _, _, _, _, _, htag, ca, _⟩ |
    ⟨hneV, hneA, hneS, hneM, hneN, rfl, rfl, _⟩
  · cases nd with
    | var s off col =>
      simp [sysNodeV] at htag
      obtain ⟨rfl, rfl, rfl⟩ := htag
      simp only [natV, sub_field, Except.ok.injEq] at hsub; subst hsub
      obtain ⟨rfl, rfl⟩ := isZero_obs ez
      have heq2 : ((s : F) - 2 = 0) ↔ s = 2 := by
        constructor
        · intro h0
          exact natCast_inj hc.1 (canon_of_lt32 (by omega)) (by simpa using sub_eq_zero.mp h0)
        · rintro rfl; simp
      refine ⟨rfl, ?_, by dsimp only [sysNodeHasS2]; split_ifs <;> omega⟩
      dsimp only [sysNodeHasS2]
      by_cases h2 : s = 2
      · subst h2; simp [natV]
      · simp [h2, mt heq2.1 h2, natV]
    | _ => simp [sysNodeV] at htag
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hsp (by omega) hs2 hn hc.1 ca
    obtain ⟨rfl, _, hb, rfl⟩ := prior_bound hsp (by omega) hs2 hn hc.2 cb
    subst hh
    simp only [natV, sub_field, Except.ok.injEq] at s1 s2; subst s1 s2
    simp only [mul_field, Except.ok.injEq] at hm; subst hm
    simp only [sub_field, Except.ok.injEq] at s3; subst s3
    refine ⟨rfl, ?_, by dsimp only [sysNodeHasS2]; split_ifs <;> omega⟩
    simp only [sysNodeHasS2, natV, or_bit_field ha hb]
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hsp (by omega) hs2 hn hc.1 ca
    obtain ⟨rfl, _, hb, rfl⟩ := prior_bound hsp (by omega) hs2 hn hc.2 cb
    subst hh
    simp only [natV, sub_field, Except.ok.injEq] at s1 s2; subst s1 s2
    simp only [mul_field, Except.ok.injEq] at hm; subst hm
    simp only [sub_field, Except.ok.injEq] at s3; subst s3
    refine ⟨rfl, ?_, by dsimp only [sysNodeHasS2]; split_ifs <;> omega⟩
    simp only [sysNodeHasS2, natV, or_bit_field ha hb]
  · cases nd <;> simp [sysNodeV] at htag
    obtain ⟨rfl, rfl⟩ := htag
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hsp (by omega) hs2 hn hc.1 ca
    obtain ⟨rfl, _, hb, rfl⟩ := prior_bound hsp (by omega) hs2 hn hc.2 cb
    subst hh
    simp only [natV, sub_field, Except.ok.injEq] at s1 s2; subst s1 s2
    simp only [mul_field, Except.ok.injEq] at hm; subst hm
    simp only [sub_field, Except.ok.injEq] at s3; subst s3
    refine ⟨rfl, ?_, by dsimp only [sysNodeHasS2]; split_ifs <;> omega⟩
    simp only [sysNodeHasS2, natV, or_bit_field ha hb]
  · cases nd <;> simp [sysNodeV] at htag
    subst x
    obtain ⟨rfl, _, ha, rfl⟩ := prior_bound hsp (by omega) hs2 hn hc ca
    exact ⟨rfl, rfl, ha⟩
  · cases nd with
    | var s off col => exact (hneV [natV s, natV off, natV col] rfl (by simp [sysNodeV])).elim
    | add ma mb => exact (hneA [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | sub ma mb => exact (hneS [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | mul ma mb => exact (hneM [natV ma, natV mb] rfl (by simp [sysNodeV])).elim
    | neg ma => exact (hneN [natV ma] rfl (by simp [sysNodeV])).elim
    | _ => exact ⟨rfl, by simp [sysNodeHasS2, natV], by simp [sysNodeHasS2]⟩

private theorem build_s2_flags_obs : ∀ (ns : SysNodeList) {s2s : NatList} {idx : Nat}
    {np sp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    idx + ns.toL.length < 2 ^ 32 →
    (∀ x ∈ s2s.toL, x ≤ 1) →
    RepSysNodeList h ns np → RepNatList h s2s sp →
    ObsFn W "SystemDeserialize::build_s2_flags" [np, sp, natV idx] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (sysBuildS2Flags ns s2s idx) r ∧
      (∀ x ∈ (sysBuildS2Flags ns s2s idx).toL, x ≤ 1) := by
  intro ns
  induction ns with
  | nil =>
    intro s2s idx np sp r h h' cs _ hs2 hn hsp ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_s2_flags».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨Heap.Extends.refl _, hsp, hs2⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld; cases eq
  | cons nd rest ih =>
    intro s2s idx np sp r h h' cs hidx hs2 hn hsp ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::build_s2_flags».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, m1, _, _, _, m2, ld, es, hmem, hadd, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hn ld
    · obtain ⟨hrNd, hrRest⟩ := VkDigest.repConsParts hn ld
      have hiC : Canon idx := canon_of_lt32 (by simp [SysNodeList.toL] at hidx; omega)
      obtain ⟨rfl, rfl, hle⟩ := node_has_s2_obs hiC hs2 hrNd hsp es
      obtain rfl := natV_add_one hadd
      have hs2' : ∀ x ∈ (NatList.cons (sysNodeHasS2 nd s2s idx) s2s).toL, x ≤ 1 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hle
        · exact hs2 x htail
      have ext1 : Heap.Extends m1 m2 := by rw [hmem]; exact Heap.Extends.snoc _ _
      have hsp' : RepNatList m2 (.cons (sysNodeHasS2 nd s2s idx) s2s)
          (.ptr (.enum «Lists::Node<Field>») m1.length) := by
        rw [hmem]
        unfold RepNatList at hsp ⊢
        rw [fieldNodeEnum_eq] at hsp ⊢
        exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt32 (by omega)⟩ hsp
      rw [← sysNodeNodeEnum_eq] at hrRest
      obtain ⟨ext2, hrep, hbd⟩ :=
        ih (by simp [SysNodeList.toL] at hidx; omega) hs2' (repSysNodeList_mono ext1 hrRest) hsp' erec
      exact ⟨ext1.trans ext2, hrep, hbd⟩

private theorem check_zeros_obs : ∀ (zs : NatList) {degs tdegs s2s : NatList} {n cap acc : Nat}
    {zp dp tp sp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → cap < 2 ^ 32 → acc < 2 ^ 32 →
    VkDigest.DegreesSmall degs → VkDigest.DegreesSmall tdegs → (∀ x ∈ s2s.toL, x ≤ 1) →
    RepNatList h zs zp → RepNatList h degs dp → RepNatList h tdegs tp → RepNatList h s2s sp →
    ObsFn W "SystemDeserialize::check_zeros" [zp, dp, tp, sp, natV n, natV cap, natV acc] h r h' cs →
    h' = h ∧ (sysCheckZeros zs degs tdegs s2s n cap acc).ok = 1 ∧
      (sysCheckZeros zs degs tdegs s2s n cap acc).val < 2 ^ 32 ∧
      r = natV (sysCheckZeros zs degs tdegs s2s n cap acc).val := by
  intro zs
  induction zs with
  | nil =>
    intro degs tdegs s2s n cap acc zp dp tp sp r h h' cs _ _ hacc _ _ _ hz _ _ _ ob
    unfold RepNatList at hz; rw [fieldNodeEnum_eq] at hz
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::check_zeros».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, rfl, hacc, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hz ld; cases eq
  | cons z rest ih =>
    intro degs tdegs s2s n cap acc zp dp tp sp r h h' cs hn hcap hacc hd ht hs2 hz hdp htp hsp ob
    unfold RepNatList at hz; rw [fieldNodeEnum_eq] at hz
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::check_zeros».obs ob with
      ⟨ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, ps2, hs2z, pt, hlt, hlt1, pd, hmax, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hz ld
    · obtain ⟨⟨rfl, hzc⟩, hrest⟩ := VkDigest.repConsParts hz ld
      obtain ⟨rfl, hzlt, hs2le, hs2eq⟩ := prior_bound hsp (by omega) hs2 hn hzc ps2
      have hs2_zero : vkPrior s2s n z = 0 :=
        natCast_inj (canon_of_lt32 (by omega)) (canon_of_lt32 (by omega))
          (by simpa [natV] using hs2eq.symm.trans hs2z)
      obtain ⟨rfl, _, htsm, rfl⟩ := prior_with_lt htp ht hn hzc pt
      obtain ⟨htlt, rfl⟩ := lessThanFields_one (canon_of_lt32 htsm) (canon_of_lt32 hcap) hlt hlt1
      obtain ⟨rfl, _, hdsm, rfl⟩ := prior_with_lt hdp hd hn hzc pd
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hacc hdsm hmax
      rw [← fieldNodeEnum_eq] at hrest
      obtain ⟨rfl, hok, hval, hr⟩ := ih hn hcap (max_lt hacc hdsm) hd ht hs2 hrest hdp htp hsp erec
      have hcond : (decide (z ≥ n) || (vkPrior s2s n z != 0) || decide (vkPrior tdegs n z ≥ cap)) = false := by
        simp [hs2_zero]
        omega
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp [sysCheckZeros, hcond, hok]
      · simpa [sysCheckZeros, hcond] using hval
      · simpa [sysCheckZeros, hcond] using hr

private theorem args_max_deg_obs : ∀ (args : NatList) {degs : NatList} {n acc : Nat}
    {ap dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → acc < 2 ^ 32 → VkDigest.DegreesSmall degs →
    RepNatList h args ap → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::args_max_deg" [ap, dp, natV n, natV acc] h r h' cs →
    h' = h ∧ (sysArgsMaxDeg args degs n acc).ok = 1 ∧
      (sysArgsMaxDeg args degs n acc).val < 2 ^ 32 ∧
      r = natV (sysArgsMaxDeg args degs n acc).val := by
  intro args
  induction args with
  | nil =>
    intro degs n acc ap dp r h h' cs _ hacc _ ha _ ob
    unfold RepNatList at ha; rw [fieldNodeEnum_eq] at ha
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::args_max_deg».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, rfl, hacc, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv ha ld; cases eq
  | cons a rest ih =>
    intro degs n acc ap dp r h h' cs hn hacc hd ha hdp ob
    unfold RepNatList at ha; rw [fieldNodeEnum_eq] at ha
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::args_max_deg».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, pa, hmax, erec, _⟩
    · cases StarkVerifier.repList_nil_inv ha ld
    · obtain ⟨⟨rfl, hac⟩, hrest⟩ := VkDigest.repConsParts ha ld
      obtain ⟨rfl, halt, hda, rfl⟩ := prior_with_lt hdp hd hn hac pa
      obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hacc hda hmax
      rw [← fieldNodeEnum_eq] at hrest
      obtain ⟨rfl, hok, hval, hr⟩ := ih hn (max_lt hacc hda) hd hrest hdp erec
      have hge : ¬ (a ≥ n) := by omega
      exact ⟨rfl, by simp [sysArgsMaxDeg, hge, hok], by simpa [sysArgsMaxDeg, hge] using hval,
        by simpa [sysArgsMaxDeg, hge] using hr⟩

private theorem lookup_group_pass1_obs : ∀ (rem : Nat) {lks : SysLookupList} {degs : NatList}
    {n sum : Nat} {lp dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    rem < 2 ^ 32 → sum < 2 ^ 32 → Canon n → VkDigest.DegreesSmall degs →
    RepSysLookupList h lks lp → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::lookup_group_pass1" [lp, natV rem, dp, natV n, natV sum] h r h' cs →
    let out := sysLookupGroupPass1 lks rem degs n sum
    Heap.Extends h h' ∧ out.ok = 1 ∧ out.total < 2 ^ 32 ∧ sum ≤ out.total ∧
      (∀ x ∈ out.mds.toL, x ≤ out.total) ∧
      (rem > 0 → lks ≠ .nil → sysLookupListLen out.after < sysLookupListLen lks) ∧
      ∃ av mv, r = .tuple [av, mv, natV out.total] ∧
        RepSysLookupList h' out.after av ∧ RepNatList h' out.mds mv := by
  intro rem
  induction rem with
  | zero =>
    intro lks degs n sum lp dp r h h' cs _ hsum _ _ hl _ ob
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass1».obs ob with
      ⟨m1, _, hr, hm, hh, _⟩ | ⟨_, hne, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩
    · subst hr hm hh
      have ext := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [])
      refine ⟨ext, rfl, hsum, le_refl _, by simp [sysLookupGroupPass1, NatList.toL],
        by intro h0; omega, lp, _, rfl, repList_heapMono₂ _ repSysLookup_mono ext hl, ?_⟩
      unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
    · exact (hne (by simp [natV])).elim
    · exact (hne (by simp [natV])).elim
  | succ rem' ih =>
    intro lks degs n sum lp dp r h h' cs hrem hsum hn hd hl hdp ob
    have hremC : Canon (rem' + 1) := canon_of_lt32 hrem
    cases lks with
    | nil =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass1».obs ob with
        ⟨_, h0, _⟩ | ⟨m1, _, _, hr, hm, hh, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
      · exact absurd h0 (natV_succ_ne_zero hremC)
      · subst hr hm hh
        have ext := Heap.Extends.snoc h (.construct «Lists::Node<Field>» "Nil" [])
        refine ⟨ext, rfl, hsum, le_refl _, by simp [sysLookupGroupPass1, NatList.toL],
          by intro _ hne; exact (hne rfl).elim, lp, _, rfl, ?_, ?_⟩
        · unfold RepSysLookupList; rw [sysLookupNodeEnum_eq]
          exact repList_heapMono₂ _ repSysLookup_mono ext hl
        · unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
      · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ld; cases eq
    | cons lk rest =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass1».obs ob with
        ⟨_, h0, _⟩ | ⟨_, _, ld, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, mR, _, _, x_after, x_mds, _, _, _, ld, eargs, hadd, hchk, hsub, erec, hr, hm, hh, _⟩
      · exact absurd h0 (natV_succ_ne_zero hremC)
      · cases StarkVerifier.repList_nil_inv hl ld
      · obtain ⟨⟨av0, hmk, _, hargs⟩, hrest⟩ := VkDigest.repConsParts hl ld
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
        obtain ⟨rfl, rfl⟩ := hmk
        rw [field_zero_natV] at eargs
        obtain ⟨rfl, hokA, hvalA, rfl⟩ := args_max_deg_obs lk.args hn (by omega) hd hargs hdp eargs
        obtain rfl := natV_add hadd
        obtain ⟨rfl, hsum1, _⟩ := VkDigest.checkedWord (by
          unfold Canon; change sum + (sysArgsMaxDeg lk.args degs n 0).val < 18446744069414584321; omega) hchk
        obtain rfl := natV_sub_one hsub
        rw [← sysLookupNodeEnum_eq] at hrest
        obtain ⟨extR, hokR, htotR, hleSum, hmdsR, hltAfter, av, mv, hrR, hrepAfter, hrepMds⟩ :=
          ih (by omega) hsum1 hn hd hrest hdp erec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrR
        obtain ⟨rfl, rfl, rfl⟩ := hrR
        subst hr hm hh
        have extS := Heap.Extends.snoc mR (.construct «Lists::Node<Field>» "Cons" [natV (sysArgsMaxDeg lk.args degs n 0).val, x_mds])
        have hcond : ((sysArgsMaxDeg lk.args degs n 0).ok == 0 ||
            decide (sum + (sysArgsMaxDeg lk.args degs n 0).val ≥ 4294967296)) = false := by
          simp [hokA]; omega
        have hlenDec : sysLookupListLen (sysLookupGroupPass1 rest rem' degs n (sum + (sysArgsMaxDeg lk.args degs n 0).val)).after <
            sysLookupListLen (.cons lk rest) := by
          have hleLen : ∀ (r : Nat) (l : SysLookupList) (s : Nat),
              (sysLookupGroupPass1 l r degs n s).ok = 1 →
              sysLookupListLen (sysLookupGroupPass1 l r degs n s).after ≤ sysLookupListLen l := by
            intro r
            induction r with
            | zero => intro l s _; simp [sysLookupGroupPass1]
            | succ r' ih' =>
              intro l s hok'
              cases l with
              | nil => simp [sysLookupGroupPass1]
              | cons _ t =>
                simp only [sysLookupGroupPass1] at hok' ⊢
                split at hok'
                · simp at hok'
                · rename_i hcf
                  simp only [hcf, Bool.false_eq_true, ↓reduceIte]
                  have := ih' t _ hok'
                  simp only [sysLookupListLen]; omega
          have := hleLen rem' rest (sum + (sysArgsMaxDeg lk.args degs n 0).val) hokR
          simp only [sysLookupListLen]; omega
        refine ⟨extR.trans extS, by simp [sysLookupGroupPass1, hcond, hokR],
          by simpa [sysLookupGroupPass1, hcond] using htotR,
          by simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte]; omega,
          ?_, by intro _ _; simpa [sysLookupGroupPass1, hcond] using hlenDec,
          x_after, Value.ptr (.enum «Lists::Node<Field>») mR.length,
          by simp [sysLookupGroupPass1, hcond],
          by
            simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte]
            unfold RepSysLookupList at hrepAfter ⊢
            rw [sysLookupNodeEnum_eq] at hrepAfter ⊢
            exact repList_heapMono₂ _ repSysLookup_mono extS hrepAfter, ?_⟩
        · intro x hx
          simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte, NatList.toL,
            List.mem_cons] at hx ⊢
          rcases hx with rfl | hx'
          · omega
          · exact hmdsR x hx'
        · simp only [sysLookupGroupPass1, hcond, Bool.false_eq_true, ↓reduceIte]
          unfold RepNatList at hrepMds ⊢
          rw [fieldNodeEnum_eq] at hrepMds ⊢
          exact repList_cons_snoc repNat_mono ⟨rfl, canon_of_lt32 hvalA⟩ hrepMds

private theorem lookup_group_pass2_obs : ∀ (mds : NatList) {lks : SysLookupList} {degs : NatList}
    {n total best : Nat} {lp mp dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → total < 2 ^ 32 → best < 2 ^ 32 → VkDigest.DegreesSmall degs →
    (∀ x ∈ mds.toL, x ≤ total) →
    RepSysLookupList h lks lp → RepNatList h mds mp → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::lookup_group_pass2"
      [lp, mp, dp, natV n, natV total, natV best] h r h' cs →
    h' = h ∧ (sysLookupGroupPass2 lks mds degs n total best).ok = 1 ∧
      (sysLookupGroupPass2 lks mds degs n total best).val < 2 ^ 32 ∧
      r = natV (sysLookupGroupPass2 lks mds degs n total best).val := by
  intro mds
  induction mds with
  | nil =>
    intro lks degs n total best lp mp dp r h h' cs _ _ hbest _ _ _ hm _ ob
    unfold RepNatList at hm; rw [fieldNodeEnum_eq] at hm
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass2».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, rfl, hbest, rfl⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hm ld; cases eq
  | cons mdL mrest ih =>
    intro lks degs n total best lp mp dp r h h' cs hn htot hbest hd hmds hl hm hdp ob
    unfold RepNatList at hm; rw [fieldNodeEnum_eq] at hm
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::lookup_group_pass2».obs ob with
      ⟨ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldM, ldL, pm, hsub, hadd, hchk, hmax, erec, _⟩
    · cases StarkVerifier.repList_nil_inv hm ld
    · obtain ⟨⟨rfl, _⟩, hmrest⟩ := VkDigest.repConsParts hm ldM
      cases lks with
      | nil =>
        unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
        obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ldL; cases eq
      | cons lk lrest =>
        unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
        obtain ⟨⟨_, hmk, hmc, _⟩, hlrest⟩ := VkDigest.repConsParts hl ldL
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
        obtain ⟨rfl, rfl⟩ := hmk
        obtain ⟨rfl, hmlt, hdm, rfl⟩ := prior_with_lt hdp hd hn hmc pm
        have hmdLe : mdL ≤ total := hmds mdL (by simp [NatList.toL])
        obtain rfl := VkDigest.subNat hmdLe hsub
        obtain rfl := natV_add hadd
        obtain ⟨rfl, hterm, _⟩ := VkDigest.checkedWord (by
          unfold Canon; change vkPrior degs n lk.multNode + (total - mdL) < 18446744069414584321; omega) hchk
        obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hbest hterm hmax
        rw [← sysLookupNodeEnum_eq] at hlrest
        rw [← fieldNodeEnum_eq] at hmrest
        have hmds' : ∀ x ∈ mrest.toL, x ≤ total := fun x hx => hmds x (by simp [NatList.toL, hx])
        obtain ⟨rfl, hok, hval, hr⟩ := ih hn htot (max_lt hbest hterm) hd hmds' hlrest hmrest hdp erec
        have hnotGe : ¬ (lk.multNode ≥ n) := by omega
        have hnotOvf : ¬ (vkPrior degs n lk.multNode + (total - mdL) ≥ 4294967296) := by omega
        exact ⟨rfl, by simp [sysLookupGroupPass2, hnotGe, hnotOvf, hok],
          by simpa [sysLookupGroupPass2, hnotGe, hnotOvf] using hval,
          by simpa [sysLookupGroupPass2, hnotGe, hnotOvf] using hr⟩

private theorem derive_lookup_deg_obs : ∀ (fuel : Nat) {lks : SysLookupList} {degs : NatList}
    {k n best : Nat} {lp dp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    sysLookupListLen lks ≤ fuel → 1 ≤ k → k < 2 ^ 32 → Canon n → best < 2 ^ 32 →
    VkDigest.DegreesSmall degs →
    RepSysLookupList h lks lp → RepNatList h degs dp →
    ObsFn W "SystemDeserialize::derive_lookup_deg" [lp, natV k, dp, natV n, natV best] h r h' cs →
    Heap.Extends h h' ∧ (sysDeriveLookupDegFuel fuel lks k degs n best).ok = 1 ∧
      (sysDeriveLookupDegFuel fuel lks k degs n best).val < 2 ^ 32 ∧
      r = natV (sysDeriveLookupDegFuel fuel lks k degs n best).val := by
  intro fuel
  induction fuel with
  | zero =>
    intro lks degs k n best lp dp r h h' cs hfl _ _ _ hbest _ hl _ ob
    cases lks with
    | nil =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::derive_lookup_deg».obs ob with
        ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
      · exact ⟨Heap.Extends.refl _, rfl, hbest, rfl⟩
      · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ld; cases eq
    | cons _ _ => simp [sysLookupListLen] at hfl
  | succ fuel' ih =>
    intro lks degs k n best lp dp r h h' cs hfl hk1 hk32 hn hbest hd hl hdp ob
    cases lks with
    | nil =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::derive_lookup_deg».obs ob with
        ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
      · exact ⟨Heap.Extends.refl _, rfl, hbest, rfl⟩
      · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hl ld; cases eq
    | cons lk rest =>
      unfold RepSysLookupList at hl; rw [sysLookupNodeEnum_eq] at hl
      rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::derive_lookup_deg».obs ob with
        ⟨ld, _, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, ep1, hadd1, hchk1, hmax1, ep2, erec, _⟩
      · cases StarkVerifier.repList_nil_inv hl ld
      · rw [← sysLookupNodeEnum_eq] at hl
        rw [field_zero_natV] at ep1
        obtain ⟨ext1, hok1, htot1, _, hmds1, hlt1, av, mv, hr1, hrepAfter, hrepMds⟩ :=
          lookup_group_pass1_obs k hk32 (by omega) hn hd hl hdp ep1
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
        obtain ⟨rfl, rfl, rfl⟩ := hr1
        obtain rfl := natV_add_one hadd1
        obtain ⟨rfl, hprod, _⟩ := VkDigest.checkedWord (by
          unfold Canon; change (sysLookupGroupPass1 (.cons lk rest) k degs n 0).total + 1 < 18446744069414584321; omega) hchk1
        obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hbest hprod hmax1
        obtain ⟨rfl, hok2, hval2, rfl⟩ := lookup_group_pass2_obs _ hn htot1 (max_lt hbest hprod) hd hmds1
          (repList_heapMono₂ _ repSysLookup_mono ext1 hl) hrepMds (repNatList_mono ext1 hdp) ep2
        have hfl' : sysLookupListLen (sysLookupGroupPass1 (.cons lk rest) k degs n 0).after ≤ fuel' := by
          have := hlt1 (by omega) (by simp)
          omega
        obtain ⟨ext2, hokR, hvalR, hrR⟩ :=
          ih hfl' hk1 hk32 hn hval2 hd hrepAfter (repNatList_mono ext1 hdp) erec
        have hcond1 : ¬ ((sysLookupGroupPass1 (.cons lk rest) k degs n 0).ok = 0 ∨
            4294967295 ≤ (sysLookupGroupPass1 (.cons lk rest) k degs n 0).total) := by
          omega
        refine ⟨ext1.trans ext2, ?_, ?_, ?_⟩
        · dsimp +zetaHave only [sysDeriveLookupDegFuel]
          simp [hok2, hcond1, hokR]
        · dsimp +zetaHave only [sysDeriveLookupDegFuel]
          simpa [hok2, hcond1] using hvalR
        · dsimp +zetaHave only [sysDeriveLookupDegFuel]
          simpa [hok2, hcond1] using hrR

/-- **`SystemDeserialize::validate_sys_circuit`** refines `StarkWire.validateSysCircuit`. -/
theorem validate_sys_circuit_obs {ns : SysNodeList} {nc : Nat} {zs : NatList}
    {lks : SysLookupList} {k md : Nat} {np zp lp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hnsLen : ns.toL.length < 2 ^ 32) (hnc : Canon nc)
    (hk1 : 1 ≤ k) (hk32 : k < 2 ^ 32) (hmd : md < 2 ^ 32)
    (hnp : RepSysNodeList h ns np) (hzp : RepNatList h zs zp) (hlp : RepSysLookupList h lks lp)
    (ob : ObsFn W "SystemDeserialize::validate_sys_circuit"
      [np, natV nc, zp, lp, natV k, natV md] h r h' cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧ validateSysCircuit ns nc zs lks k md = 1 := by
  obtain ⟨_, _, _, _, _, m0, _, _, _, mD, _, mD0, _, mT, _, mT0, _, mS, _, mS0,
    _, _, _, _, _, _, _, _, _,
    eqd, hcap, hcap1, hltMd, hltMd1, hmemD, ebd, hmemT, ebt, hmemS, ebs, ecz, eld, efmax, hmdEq, hr, hh, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::validate_sys_circuit».obs ob
  obtain ⟨rfl, rfl⟩ := StarkVerifier.quotient_degree_of_refines (canon_of_lt32 hmd) eqd.erase
  rw [← sysQuotientDegreeOf_eq] at hcap
  have hqdLe : sysQuotientDegreeOf md ≤ 32 := by unfold sysQuotientDegreeOf; split_ifs <;> omega
  obtain rfl := natV_add_one hcap
  obtain rfl := natV_add_one hcap1
  obtain ⟨hmdLt, rfl⟩ := lessThanFields_one (canon_of_lt32 hmd) (canon_of_lt32 (by omega)) hltMd hltMd1
  have extD0 : Heap.Extends m0 mD0 := by rw [hmemD]; exact Heap.Extends.snoc _ _
  have hnilD : RepNatList mD0 .nil (.ptr (.enum «Lists::Node<Field>») m0.length) := by
    rw [hmemD]; unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
  rw [field_zero_natV] at ebd
  obtain ⟨extD, hokD, hrepD, hsmD⟩ := build_degs_obs ns (by omega)
    (by simp [VkDigest.DegreesSmall, NatList.toL]) (repSysNodeList_mono extD0 hnp) hnilD ebd
  have ext1 := extD0.trans extD
  have extT0 : Heap.Extends mD mT0 := by rw [hmemT]; exact Heap.Extends.snoc _ _
  have hnilT : RepNatList mT0 .nil (.ptr (.enum «Lists::Node<Field>») mD.length) := by
    rw [hmemT]; unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
  rw [field_zero_natV] at ebt
  obtain ⟨extT, hrepT, hbdT⟩ := build_tdegs_obs ns (by omega) (by omega) (by omega)
    (by simp [NatList.toL]) (repSysNodeList_mono (ext1.trans extT0) hnp) hnilT ebt
  have ext2 := ext1.trans (extT0.trans extT)
  have extS0 : Heap.Extends mT mS0 := by rw [hmemS]; exact Heap.Extends.snoc _ _
  have hnilS : RepNatList mS0 .nil (.ptr (.enum «Lists::Node<Field>») mT.length) := by
    rw [hmemS]; unfold RepNatList; rw [fieldNodeEnum_eq]; exact repList_nil_snoc _ _ _
  rw [field_zero_natV] at ebs
  obtain ⟨extS, hrepS, hbdS⟩ := build_s2_flags_obs ns (by omega)
    (by simp [NatList.toL]) (repSysNodeList_mono (ext2.trans extS0) hnp) hnilS ebs
  have ext3 := ext2.trans (extS0.trans extS)
  have htSmall : VkDigest.DegreesSmall (sysBuildTdegs ns .nil 0 (sysQuotientDegreeOf md + 1)) :=
    fun x hx => lt_of_le_of_lt (hbdT x hx) (by omega)
  rw [field_zero_natV] at ecz
  obtain ⟨rfl, hokZ, hvalZ, rfl⟩ := check_zeros_obs zs hnc (by omega) (by omega) hsmD htSmall hbdS
    (repNatList_mono ext3 hzp) (repNatList_mono (extT0.trans extT |>.trans (extS0.trans extS)) hrepD)
    (repNatList_mono (extS0.trans extS) hrepT) hrepS ecz
  rw [show (Value.field 1 : SourceValue F) = natV 1 by simp [natV]] at eld
  obtain ⟨extL, hokL, hvalL, rfl⟩ := derive_lookup_deg_obs (sysLookupListLen lks) (le_refl _) hk1 hk32
    hnc (by omega) hsmD (repList_heapMono₂ _ repSysLookup_mono ext3 hlp)
    (repNatList_mono (extT0.trans extT |>.trans (extS0.trans extS)) hrepD) eld
  obtain ⟨rfl, rfl⟩ := VkDigest.fieldMax hvalZ hvalL efmax
  subst hr hh
  have hmdEqNat : md = max (sysCheckZeros zs (sysBuildDegs ns .nil 0).val
      (sysBuildTdegs ns .nil 0 (sysQuotientDegreeOf md + 1)) (sysBuildS2Flags ns .nil 0) nc
      (sysQuotientDegreeOf md + 1) 0).val
      (sysDeriveLookupDegFuel (sysLookupListLen lks) lks k (sysBuildDegs ns .nil 0).val nc 1).val :=
    natCast_inj (canon_of_lt32 hmd) (canon_of_lt32 (max_lt hvalZ hvalL)) (Value.field.inj hmdEq)
  refine ⟨ext3.trans extL, rfl, ?_⟩
  dsimp +zetaHave only [validateSysCircuit]
  have hnotGe : ¬ (md ≥ sysQuotientDegreeOf md + 1 + 1) := by omega
  have hbeq : (md == max (sysCheckZeros zs (sysBuildDegs ns .nil 0).val
      (sysBuildTdegs ns .nil 0 (sysQuotientDegreeOf md + 1)) (sysBuildS2Flags ns .nil 0) nc
      (sysQuotientDegreeOf md + 1) 0).val
      (sysDeriveLookupDegFuel (sysLookupListLen lks) lks k (sysBuildDegs ns .nil 0).val nc 1).val) = true :=
    beq_iff_eq.mpr hmdEqNat
  simp only [hnotGe, ↓reduceIte, hokD, hokZ, hokL, hbeq, Nat.reduceBEq, Bool.false_eq_true]

/-- **`read_sys_circuit(s)`** reads a circuit and its seven transcript limbs: the mirror's
`readSysCircuit`. -/
theorem read_sys_circuit_step {l : List UInt8} {s x lv s' lpv : SourceValue F} {h m : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ev : ObsFn W "SystemDeserialize::read_sys_circuit" [s] h (.tuple [x, lv, s', lpv]) m cs) :
    Heap.Extends h m ∧ ∃ c w0 w1 w2 w3 w4 w5 w6 l' lp,
      readSysCircuit (ofBytes l) =
        { ok := 1, val := c, limbs := list7 w0 w1 w2 w3 w4 w5 w6, rest := ofBytes l', prefixLen := lp } ∧
      RepSysCircuit m c x ∧
      lv = .tuple [u64V w0, u64V w1, u64V w2, u64V w3, u64V w4, u64V w5, u64V w6] ∧
      U64Ok w0 ∧ U64Ok w1 ∧ U64Ok w2 ∧ U64Ok w3 ∧ U64Ok w4 ∧ U64Ok w5 ∧ U64Ok w6 ∧
      Stream m l' s' ∧ lpv = natV lp ∧ Canon lp := by
  obtain ⟨m_bmhmnkcf, _, x_mw, x_mwl, x_c1, v_mwz, m_mwz, _, m_kjoiaepp, _, x_pw, x_pwl, x_c2,
    m_yzwfcmzc, _, x_ph, x_phl, x_c3, v_uayrnwjz, v_ajggpriy, m_rjnpdnzi, _, m_mqiunwyn, _,
    v_tcennirv, m_azuyrknh, x_hprzcmgi, y_vewkmtfn, m_kquvlivy, x_fylsavyg, y_xmqudniq,
    m_vfypoorq, x_soltumjh, y_unusnhyi, m_pjinkauj, _, v_hdrbcylo, _, v_nojhihpo, _, v_wstfhxrh,
    _, v_sgryyusg, v_ucoremow, y_exmpqhej, m_ailvfvei, _, x_md, x_mdl, x_c4, m_eqryrlyq, _, x_k,
    x_c4b, v_nrflzoso, m_czuaafch, _, v_qwuazlgl, m_fgzwgaza, _, m_erblfchg, _, x_ncount, x_c5a,
    m_fdorcvlw, _, x_lplen, x_c5, v_duuabhuy, m_chcvlgoc, _, v_oovsntok, m_rwdrgcls, _, x_nodes,
    x_c6, m_hxbsxlnj, _, x_zcount, x_c7, m_ekkitjck, _, x_zeros, x_c8, m_vxpxatsk, _, x_lcount,
    x_c9, m_khjsofty, _, x_lks, x_c10, v_val, m_val, _, v_cntdcvid, m_knqcgbpd, _, v_zlqagted,
    m_clxbouab, y_flfptnxf, _, v_ndgflieh, x_gydmccbu, v_moqxfeot, m_noiinahl, _, v_nmftwvgb,
    v_annhtdgd, m_unuopana, _, v_sldmikis, m_qhqkerfq, _, h1, hmwz_ev, hmwz_eq, h2, h3, h4, h5,
    h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
    h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, hval_ev, hval_eq, h37, h38, h39,
    h40, h41, h42, h43, h44, h45, h46, h47, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuit».obs ev
  -- widths and the preprocessed height
  obtain ⟨rfl, a0, a1, l1, rfl, rfl, rfl, q1⟩ := vk_u16_limb_step hs h1
  obtain ⟨_, hmw0, rfl⟩ := isZero_natV (canonU16 a0 a1) hmwz_ev
  have hmw : u16 a0 a1 ≠ 0 := hmw0.mp hmwz_eq
  obtain ⟨rfl, c0, c1, l2, rfl, rfl, rfl, q2⟩ := vk_u16_limb_step q1 h2
  obtain ⟨rfl, d0, d1, d2, d3, l3, rfl, rfl, rfl, q3⟩ := vk_u32_limb_step q2 h3
  obtain ⟨rfl, rfl⟩ := isZero_obs h4
  obtain ⟨rfl, rfl⟩ := isZero_obs h5
  have hcph : Canon (le4 d0 d1 d2 d3) := canon_of_lt32 (le4_lt d0 d1 d2 d3)
  have hpz := field_isZero_eq (canonU16 c0 c1) hcph h6
  rw [u64V_limb32] at h7 h9 h12 h15
  obtain rfl := (Except.ok.inj h7).symm
  obtain rfl := (Except.ok.inj h9).symm
  obtain rfl := (Except.ok.inj h12).symm
  obtain rfl := (Except.ok.inj h15).symm
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h8
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h10
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h13
  obtain ⟨rfl, rfl⟩ := byte_popcount_obs h16
  obtain rfl := natV_add h11
  obtain rfl := natV_add h14
  obtain rfl := natV_add h17
  simp only [natV, sub_field, Except.ok.injEq] at h18
  subst h18
  simp only [natV, mul_field, Except.ok.injEq] at h19
  subst h19
  have hpopc : Canon (bytePopcount d0.toNat + bytePopcount d1.toNat + bytePopcount d2.toNat +
      bytePopcount d3.toNat) := canon_of_lt32 (by
    have := bytePopcount_le d0.toNat; have := bytePopcount_le d1.toNat
    have := bytePopcount_le d2.toNat; have := bytePopcount_le d3.toNat; omega)
  have hpop1 := le_one_of_mul_pred hpopc (Value.field.inj h20)
  -- degree, lookup group size, node count and lookup prefix
  obtain ⟨rfl, e0, e1, l4, rfl, rfl, rfl, q4⟩ := vk_u16_limb_step q3 h21
  obtain ⟨rfl, kb, l5, rfl, rfl, q5⟩ := vk_tag_step q4 h22
  have hkc : Canon kb.toNat := canon_of_lt32 (by have := kb.toNat_lt; omega)
  obtain ⟨_, hk0, rfl⟩ := isZero_natV hkc h23
  have hk : kb.toNat ≠ 0 := hk0.mp h24
  rw [field_nine_natV] at h25
  obtain ⟨hk9, rfl⟩ := lessThanFields_one hkc (canon_of_lt32 (by omega)) h25 h26
  obtain ⟨rfl, g0, g1, l6, rfl, rfl, q6⟩ := vk_u16_step q5 h27
  obtain ⟨rfl, j0, j1, l7, rfl, rfl, q7⟩ := vk_u16_step q6 h28
  obtain rfl := natV_add_one h29
  obtain ⟨hlp, rfl⟩ := lessThanFields_one (canonU16 j0 j1)
    (canon_of_lt32 (by have := u16_lt g0 g1; omega)) h30 h31
  -- nodes, zero constraints and lookups
  rw [field_zero_natV] at h32 h37
  obtain ⟨ext1, ns, l8, nv, q, hmn, hrn, hrepn, q8⟩ :=
    read_nodes_n_obs (u16 g0 g1) (idx := 0) (by have := u16_lt g0 g1; omega) q7 h32
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrn
  obtain ⟨rfl, rfl⟩ := hrn
  obtain ⟨rfl, z0, z1, l9, rfl, rfl, q9⟩ := vk_u16_step q8 h33
  obtain ⟨ext2, zs, l10, zv, q', hmz, hrz, hrepz, q10⟩ :=
    read_node_ids_n_obs (u16 z0 z1) (canonU16 z0 z1) q9 h34
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrz
  obtain ⟨rfl, rfl⟩ := hrz
  obtain ⟨rfl, f0, f1, l11, rfl, rfl, q11⟩ := vk_u16_step q10 h35
  obtain ⟨ext3, lks, l12, lkv, q'', hml, hrl, hrepl, q12⟩ :=
    read_sys_lookups_n_obs (u16 f0 f1) (canonU16 f0 f1) q11 h36
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrl
  obtain ⟨rfl, rfl⟩ := hrl
  -- circuit-graph validation (`validate_sys_circuit`)
  have hnsLen : ns.toL.length < 2 ^ 32 := by
    have hlen : ∀ (n idx : Nat) (bs : ByteList),
        (readSysNodesN bs n idx).ok = 1 → (readSysNodesN bs n idx).val.toL.length = n := by
      intro n
      induction n with
      | zero => intro _ _ _; simp [readSysNodesN, SysNodeList.toL]
      | succ n' ih' =>
        intro idx bs hok'
        simp only [readSysNodesN] at hok' ⊢
        split at hok'
        · simp at hok'
        · rename_i hne0
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, SysNodeList.toL, List.length_cons]
          have := ih' (idx + 1) _ hok'
          omega
    have := hlen (u16 g0 g1) 0 (ofBytes l7) (by rw [hmn])
    rw [hmn] at this
    dsimp only at this
    have := u16_lt g0 g1
    omega
  obtain ⟨extVal, _, hval1⟩ := validate_sys_circuit_obs hnsLen (canonU16 g0 g1) (by omega)
    (by have := kb.toNat_lt; omega) (by have := u16_lt e0 e1; omega)
    (repSysNodeList_mono (ext2.trans ext3) hrepn) (repNatList_mono ext3 hrepz) hrepl hval_ev
  -- the stage-2 width and the limbs
  obtain ⟨rfl, rfl⟩ := lookup_groups_count_obs (u16 f0 f1) (canonU16 f0 f1) (by omega)
    (by have := kb.toNat_lt; omega) h37
  have hgle := lookupGroupsCount_le (u16 f0 f1) 0 kb.toNat
  have hgc : Canon (lookupGroupsCount (u16 f0 f1) 0 kb.toNat) :=
    canon_of_lt32 (by have := u16_lt f0 f1; omega)
  obtain ⟨hgz1, hgz0, rfl⟩ := isZero_natV hgc h38
  have hvgs : v_zlqagted = natV (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) := by
    by_cases hg0 : lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0
    · rw [hgz1.mpr hg0] at h39
      simp only [natV, add_field, Except.ok.injEq] at h39
      rw [← h39]
      simp [hg0]
    · rw [hgz0.mpr hg0] at h39
      simp only [natV, add_field, Except.ok.injEq] at h39
      rw [← h39]
      simp [hg0]
  subst hvgs
  obtain rfl := natV_add h40
  obtain rfl := natV_add h41
  obtain rfl := natV_add h42
  have hgsle : (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) ≤ 65536 := by
    have := u16_lt f0 f1; split <;> omega
  generalize hGS : (if lookupGroupsCount (u16 f0 f1) 0 kb.toNat = 0 then 1
      else lookupGroupsCount (u16 f0 f1) 0 kb.toNat) = GS at *
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (by have := u16_lt z0 z1; omega) h43
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (by omega) h44
  obtain ⟨rfl, rfl⟩ := glToBytes_obs (n := kb.toNat) (by have := kb.toNat_lt; omega) h45
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h46
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h46
  subst h47
  -- the mirror
  have ext := ext1.trans (ext2.trans (ext3.trans extVal))
  refine ⟨ext, SysCircuit.mk ns (u16 g0 g1) zs (u16 e0 e1) lks kb.toNat (u16 a0 a1) (u16 c0 c1)
      (le4 d0 d1 d2 d3) (GS + GS + GS),
    u64BytesOfU32 (u16 z0 z1 + (GS + GS + GS)), limb16 e0 e1, limb32 d0 d1 d2 d3, limb16 c0 c1,
    limb16 a0 a1, u64BytesOfU32 (GS + GS + GS), u64BytesOfU32 kb.toNat, l12, u16 j0 j1, ?_, ⟨x_nodes, x_zeros, x_lks, rfl,
    repSysNodeList_mono (ext2.trans (ext3.trans extVal)) hrepn,
    repNatList_mono (ext3.trans extVal) hrepz,
    repList_heapMono₂ _ repSysLookup_mono extVal hrepl,
    canonU16 g0 g1, canonU16 e0 e1, hkc, canonU16 a0 a1, canonU16 c0 c1, hcph,
    canon_of_lt32 (show GS + GS + GS < 4294967296 by omega)⟩, rfl, ?_, u64Ok_limb16 e0 e1, u64Ok_limb32 d0 d1 d2 d3,
    u64Ok_limb16 c0 c1, u64Ok_limb16 a0 a1, ?_, ?_, stream_mono extVal q12, rfl, canonU16 j0 j1⟩
  · have hpz' : (u16 c0 c1 == 0) = (le4 d0 d1 d2 d3 == 0) := by
      by_cases e : u16 c0 c1 = 0
      · simp [e, hpz.mp e]
      · have e' : le4 d0 d1 d2 d3 ≠ 0 := fun e2 => e (hpz.mpr e2)
        simp [e, e']
    have hk9' : ¬ 9 ≤ kb.toNat := by omega
    have hlp' : ¬ u16 g0 g1 < u16 j0 j1 := by omega
    have hpop' : ¬ 1 < bytePopcount d0.toNat + bytePopcount d1.toNat + bytePopcount d2.toNat +
        bytePopcount d3.toNat := by omega
    simp only [readSysCircuit, readU16Limb_bytes, readU32Limb_bytes, readU8_cons,
      readU16LE_bytes, hmn, hmz, hml, limb32]
    simp [hmw, hk, hk9', hlp', hpz', hpop', hval1, list7, hGS]
  · simp only [U64Ok, u64BytesOfU32]; omega
  · simp only [U64Ok, u64BytesOfU32]; omega
  · simp only [U64Ok, u64BytesOfU32]; omega

/-- Parse the circuits together with the valid canonical material supplied to the key hash. -/
theorem read_sys_circuits_n_obs : ∀ (c : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon c → Stream h l s →
    ObsFn W "SystemDeserialize::read_sys_circuits_n" [s, natV c] h r h' cs →
    Heap.Extends h h' ∧ ∃ cl lim l' cv lv q material mp,
      readSysCircuitsN (ofBytes l) c =
        { ok := 1, val := cl, limbs := lim, rest := ofBytes l', material := ⟨true, material⟩ } ∧
      r = .tuple [cv, lv, q, mp] ∧ RepSysCircuitList h' cl cv ∧ RepU64List h' lim lv ∧
      Stream h' l' q ∧ RepBytes h' material mp := by
  intro c
  induction c with
  | zero =>
    intro l s r h h' cs _ hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨m1, m2, m3, _, hr, h1, h2, h3, hout, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nz, _⟩
    · subst h1 h2 h3 hout hr
      have e1 := Heap.Extends.snoc h
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" [])
      have e2 := Heap.Extends.snoc (h ++ [.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []])
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" [])
      have e3 := Heap.Extends.snoc
        (h ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::SysCircuit>» "Nil" []] ++
          [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» "Nil" []])
        (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" [])
      refine ⟨e1.trans (e2.trans e3), .nil, .nil, l, _, _, s, .nil, _,
        rfl, rfl, ?_, ?_, stream_mono (e1.trans (e2.trans e3)) hs, ?_⟩
      · unfold RepSysCircuitList
        rw [sysCircuitNodeEnum_eq]
        exact repList_heapMono₂ _ repSysCircuit_mono (e2.trans e3) (repList_nil_snoc _ _ h)
      · unfold RepU64List
        rw [u64NodeEnum_eq]
        exact repList_heapMono₂ _ repU64_mono e3 (repList_nil_snoc _ _ _)
      · exact Refine.StarkVerifier.repBytes_nil_snoc _
    · exact absurd (by simp) nz
  | succ c ih =>
    intro l s r h h' cs hc hs ev
    rcases MultiStarkSource.Aggregate.Obs.«SystemDeserialize::read_sys_circuits_n».obs ev with
      ⟨_, _, _, zero, _⟩ |
      ⟨m1, _, xx, xl, j, lpv, m2, _, sub, cr, lr, j2, tp, lv, mp, m3, m4, _, m5, _,
        _, readRec, subOne, readRest, hr, hcons, shape, encode, hout, _⟩
    · exact absurd zero (natV_succ_ne_zero hc)
    · obtain ⟨ext1, cc, w0, w1, w2, w3, w4, w5, w6, l1, lp, hread, hcc, rfl, hw0, hw1,
        hw2, hw3, hw4, hw5, hw6, hnext, rfl, hlp⟩ := read_sys_circuit_step hs readRec
      obtain rfl := natV_sub_one subOne
      obtain ⟨ext2, cl, lim, l', cv, lw, q, material, materialV, htail, hrTail, hcl, hlw,
        hq, hmaterial⟩ := ih (Nat.lt_of_succ_lt hc) hnext readRest
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrTail
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrTail
      have grow3 : Heap.Extends m2 m3 := ⟨_, hcons⟩
      subst hcons
      obtain ⟨grow4, hshape⟩ := cons_shape7_obs hw0 hw1 hw2 hw3 hw4 hw5 hw6
        (repU64List_mono grow3 hlw) shape
      have grow34 := grow3.trans grow4
      have grow5 := encode.heap_extends
      have ⟨ok, bytes⟩ := Refine.VkDigest.circuit_onto hread hlp (repSysCircuit_mono (ext2.trans grow34) hcc)
        (RepBytes.mono grow34 hmaterial) encode
      subst hout hr
      refine ⟨ext1.trans (ext2.trans (grow34.trans grow5)), .cons cc cl,
        u64ListAppend (list7 w0 w1 w2 w3 w4 w5 w6) lim, l', _, _, _, _, _,
        ?_, rfl, ?_, repU64List_mono grow5 hshape, stream_mono (grow34.trans grow5) hq,
        bytes⟩
      · simp [readSysCircuitsN, hread, htail, ok]
      · unfold RepSysCircuitList at hcl ⊢
        rw [sysCircuitNodeEnum_eq] at hcl ⊢
        exact repList_heapMono₂ _ repSysCircuit_mono (grow4.trans grow5)
          (repList_cons_snoc repSysCircuit_mono (repSysCircuit_mono ext2 hcc) hcl)

end Refine.SysDes
