import IxCCAiur.Compression.Refine.SysDes.VkDegree

/-! The canonical node stream and the full vector of checked u32 degrees. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names

theorem nodes_onto : ∀ (ns : SysNodeList) {ds : NatList} {idx lp : Nat} {t : ByteList}
    {np dp tp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon idx → Canon lp → DegreesSmall ds → RepSysNodeList h ns np →
    RepNatList h ds dp → RepBytes h t tp →
    ObsFn W "VkDigest::nodes_onto" [np, dp, natV idx, natV lp, tp] h r h' cs →
    let z := vkNodesOnto ns ds idx lp t
    z.ok = true ∧ ∃ bp ep, r = .tuple [bp, ep] ∧ RepBytes h' z.bytes bp ∧
      RepNatList h' z.degrees ep ∧ DegreesSmall z.degrees := by
  intro ns
  induction ns with
  | nil =>
    intro ds idx lp t np dp tp r h h' cs hi hp hs hn hd ht ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::nodes_onto».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, tp, dp, rfl, ht, hd, hs⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hn ld
      cases eq
  | cons nd ns ih =>
    intro ds idx lp t np dp tp r h h' cs hi hp hs hn hd ht ob
    unfold RepSysNodeList at hn
    rw [sysNodeNodeEnum_eq] at hn
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::nodes_onto».obs ob with
      ⟨ld, _, _, _⟩ |
      ⟨_, _, _, mDegree, _, _, _, _, mrec, _, _, mnext, _, _, _, _, _, ld, cmp, evalD, mem, add, rec,
        rfl, pack, rfl, _⟩
    · have e := StarkVerifier.repList_nil_inv hn ld
      cases e
    · obtain ⟨hrNd, hrNs⟩ := repConsParts hn ld
      have ⟨hi32, _, bit, rfl⟩ := SysDes.lessThanFields_obs cmp
      rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hp] at bit
      rw [ZMod.val_natCast_of_lt hi] at hi32
      subst bit
      obtain ⟨rfl, rfl, hsmall, plain⟩ := degree (inside := decide (idx < lp)) hi hs hrNd hd
        (by simpa using evalD)
      have valid : (decide (vkNodeDegree nd ds idx ≥ 2 ^ 32) ||
          (decide (idx < lp) && !vkLookupPlain nd)) = false := by
        by_cases hl : idx < lp
        · simpa [hl, plain (by simp [hl])] using hsmall
        · simpa [hl] using hsmall
      let d := vkNodeDegree nd ds idx
      have small' : DegreesSmall (.cons d ds) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | inTail
        · exact hsmall
        · exact hs _ inTail
      obtain rfl := SysDes.natV_add_one add
      have ext : Heap.Extends mDegree mnext := by rw [mem]; exact Heap.Extends.snoc _ _
      have hrDs : RepNatList mnext (.cons d ds) (.ptr (.enum «Lists::Node<Field>») mDegree.length) := by
        rw [mem]
        unfold RepNatList at hd ⊢
        rw [fieldNodeEnum_eq] at hd ⊢
        exact SysDes.repList_cons_snoc repNat_mono ⟨rfl, SysDes.canon_of_lt32 hsmall⟩ hd
      rw [← sysNodeNodeEnum_eq] at hrNs
      obtain ⟨hok, bp, ep, hr, hb, hds', hsmall'⟩ :=
        ih (idx := idx + 1) (lp := lp) (by change idx + 1 < 18446744069414584321; omega) hp small'
          (repSysNodeList_mono ext hrNs) hrDs (RepBytes.mono ext ht) rec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨grow, packed⟩ := node_onto (repSysNode_mono (ext.trans rec.heap_extends) hrNd) hb pack
      simp only [vkNodesOnto, valid, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hok, _, _, rfl, packed, repNatList_mono grow hds', hsmall'⟩

end Refine.VkDigest
