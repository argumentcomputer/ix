import IxCCAiur.Compression.Refine.SysDes.VkNode

/-! Root IDs must fit their declared bound before their canonical u32 encodings enter the digest. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList)
open Refine.SysDes (lessThanFields_one canon_of_lt32)

theorem repConsParts {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {x : α} {xs : List α} {p v q : SourceValue F}
    (hs : RepList en R h (x :: xs) p) (ld : loadValue h p = .ok (.construct en "Cons" [v, q])) :
    R h x v ∧ RepList en R h xs q := by
  obtain ⟨y, ys, eq, hy, ht⟩ := StarkVerifier.repList_cons_inv hs ld
  cases eq
  exact ⟨hy, ht⟩

theorem natListLength (xs : NatList) : xs.toL.length = natListLen xs := by
  induction xs <;> simp [NatList.toL, natListLen, *, Nat.add_comm]

theorem lookupListLength (xs : SysLookupList) : xs.toL.length = sysLookupListLen xs := by
  induction xs <;> simp [SysLookupList.toL, sysLookupListLen, *, Nat.add_comm]

theorem ids_onto : ∀ (ids : NatList) {limit : Nat} {t : ByteList} {p tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon limit → RepNatList h ids p → RepBytes h t tp →
    ObsFn W "VkDigest::ids_onto" [p, natV limit, tp] h r h' cs →
    vkIdsBelow ids limit = true ∧ RepBytes h' (vkIdsOnto ids t) r := by
  intro ids
  induction ids with
  | nil =>
    intro n t p tp r h h' cs hn hp ht ob
    unfold RepNatList at hp
    rw [fieldNodeEnum_eq] at hp
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::ids_onto».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, ht⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hp ld
      cases eq
  | cons i ids ih =>
    intro n t p tp r h h' cs hn hp ht ob
    unfold RepNatList at hp
    rw [fieldNodeEnum_eq] at hp
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::ids_onto».obs ob with
      ⟨ld, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, ld, cmp, eq, rec, word, _⟩
    · have e := StarkVerifier.repList_nil_inv hp ld
      cases e
    · obtain ⟨⟨rfl, hi⟩, hrest⟩ := repConsParts hp ld
      obtain ⟨lt, rfl⟩ := lessThanFields_one hi hn cmp eq
      rw [← fieldNodeEnum_eq] at hrest
      obtain ⟨ok, rest⟩ := ih hn hrest ht rec
      exact ⟨by simp [vkIdsBelow, lt, ok], (u32_onto hi rest word).2⟩

theorem lookups_onto : ∀ (ls : SysLookupList) {lp : Nat} {t : ByteList} {p tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon lp →
    (∀ l ∈ ls.toL, l.args.toL.length < 65536) → RepSysLookupList h ls p → RepBytes h t tp →
    ObsFn W "VkDigest::lookups_onto" [p, natV lp, tp] h r h' cs →
    vkLookupsCovered ls lp = true ∧ RepBytes h' (vkLookupsOnto ls t) r := by
  intro ls
  induction ls with
  | nil =>
    intro lp t p tp r h h' cs hlp _ hp ht ob
    unfold RepSysLookupList at hp
    rw [sysLookupNodeEnum_eq] at hp
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::lookups_onto».obs ob with
      ⟨_, rfl, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, _⟩
    · exact ⟨rfl, ht⟩
    · obtain ⟨_, _, eq, _, _⟩ := StarkVerifier.repList_cons_inv hp ld
      cases eq
  | cons lk ls ih =>
    intro lp t p tp r h h' cs hlp sizes hp ht ob
    unfold RepSysLookupList at hp
    rw [sysLookupNodeEnum_eq] at hp
    rcases MultiStarkSource.Aggregate.Obs.«VkDigest::lookups_onto».obs ob with
      ⟨ld, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ld, cmp, eq, rec, len, ids, size, mult, _⟩
    · have e := StarkVerifier.repList_nil_inv hp ld
      cases e
    · obtain ⟨⟨a, hm, hmcan, hargs⟩, hrest⟩ := repConsParts hp ld
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hm
      obtain ⟨rfl, rfl⟩ := hm
      obtain ⟨lt, rfl⟩ := lessThanFields_one hmcan hlp cmp eq
      rw [← sysLookupNodeEnum_eq] at hrest
      have sizeHead := sizes lk (by simp [SysLookupList.toL])
      have sizeRest : ∀ l ∈ ls.toL, l.args.toL.length < 65536 := by
        intro l hl; exact sizes l (by simp [SysLookupList.toL, hl])
      obtain ⟨okLs, rest⟩ := ih hlp sizeRest hrest ht rec
      have argsR := repNatList_mono rec.heap_extends hargs
      have lengthName : «Lists::length<Field>» =
          (Instance.mk "Lists::length" [.field]).symbol := by decide +kernel
      rw [lengthName] at len
      obtain ⟨rfl, rfl⟩ := StarkVerifier.listLength_obs .field argsR len
      rw [natListLength] at sizeHead size
      obtain ⟨oki, bs⟩ := ids_onto _ hlp argsR rest ids
      have bw := (u64_onto (canon_of_lt32 (by omega)) bs size).2
      exact ⟨by simp [vkLookupsCovered, lt, oki, okLs], (u32_onto hmcan bw mult).2⟩

end Refine.VkDigest
