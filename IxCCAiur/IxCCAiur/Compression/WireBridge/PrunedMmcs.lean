import IxCCAiur.Compression.WireBridge.PrunedWalk

/-! # An MMCS opening the mirror accepts is one `prunedMmcs` accepts (`WireBridge.PrunedMmcs`)

`mmcsVerifyMulti_prunedMmcs`: under the hypotheses of `mmcsVerifyMulti_verifyOpenings`, and with
CertiFRI's pruned proof holding the digests of the mirror's proof, CertiFRI's
`(prunedMmcs v6Hasher).verifyMultiBatch` accepts what the mirror's `mmcsVerifyMulti` accepts:
`restorePaths` succeeds, and the paths it restores pass `Merkle.verifyOpenings`.

* **The leaves.** CertiFRI sorts the queries by index (`mergeSort`, stable) and keeps the first of
  each run of equal indices (`eraseRepsBy`); the mirror sorts its leaves and drops a repeated index
  only after checking that the two leaves carry the same rows and digest. Both lists are strictly
  ascending in index and hold one node per queried index, so they are related node by node
  (`lrel_of_sorted`). The mirror's check makes every query at one index open the same rows
  (`opened_eq_of_index`), so which of them CertiFRI keeps does not matter.
* **The walk** is `walk_sim` (`WireBridge.PrunedWalk`). The mirror ends with one node and an
  exhausted proof, so CertiFRI does too, and the mirror's root is the cap.
* **The paths.** Every query's index is recorded below the root with a path along which a query
  at that index, hence this query, climbs to the root (`BelowOk`); `List.lookup` finds such a path.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Frontier

/-! ## Lists -/

namespace PrunedLeaves

theorem eraseRepsBy_loop {α : Type} (r : α → α → Bool) :
    ∀ (a : α) (as acc : List α),
      List.eraseRepsBy.loop r a as acc = acc.reverse ++ List.eraseRepsBy r (a :: as)
  | a, [], acc => by simp [List.eraseRepsBy, List.eraseRepsBy.loop]
  | a, b :: as, acc => by
    simp only [List.eraseRepsBy, List.eraseRepsBy.loop]
    cases r a b
    · simp only
      rw [eraseRepsBy_loop r b as (a :: acc), eraseRepsBy_loop r b as [a]]
      simp
    · simp only
      rw [eraseRepsBy_loop r a as acc]
      rfl

theorem eraseRepsBy_cons_cons {α : Type} (r : α → α → Bool) (a b : α) (as : List α) :
    List.eraseRepsBy r (a :: b :: as) =
      if r a b then List.eraseRepsBy r (a :: as) else a :: List.eraseRepsBy r (b :: as) := by
  simp only [List.eraseRepsBy, List.eraseRepsBy.loop]
  cases r a b
  · simp [eraseRepsBy_loop]
  · rfl

/-- Erasing the repetitions of keys from a list sorted by key leaves a list strictly sorted by
key, made of elements of the list, with every key. -/
theorem eraseRepsBy_fst {β : Type} :
    ∀ l : List (Nat × β), l.Pairwise (fun a b => a.1 ≤ b.1) →
      ((l.eraseRepsBy fun a b => a.1 == b.1).map Prod.fst).Pairwise (· < ·)
        ∧ (∀ x ∈ l.eraseRepsBy (fun a b => a.1 == b.1), x ∈ l)
        ∧ ∀ x ∈ l, ∃ y ∈ l.eraseRepsBy (fun a b => a.1 == b.1), y.1 = x.1
  | [], _ => by simp [List.eraseRepsBy]
  | [a], _ => by simp [List.eraseRepsBy, List.eraseRepsBy.loop]
  | a :: b :: as, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨ha, hbs⟩ := h
    rw [eraseRepsBy_cons_cons]
    by_cases heq : a.1 = b.1
    · have hrab : (a.1 == b.1) = true := beq_iff_eq.mpr heq
      simp only [hrab, ↓reduceIte]
      have has : (a :: as).Pairwise (fun a b => a.1 ≤ b.1) :=
        List.pairwise_cons.mpr ⟨fun y hy => ha y (List.mem_cons_of_mem _ hy),
          (List.pairwise_cons.mp hbs).2⟩
      obtain ⟨ih1, ih2, ih3⟩ := eraseRepsBy_fst (a :: as) has
      refine ⟨ih1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp (ih2 x hx) with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ih3 x List.mem_cons_self
        · rcases List.mem_cons.mp hx with rfl | hx
          · obtain ⟨y, hy, hya⟩ := ih3 a List.mem_cons_self
            exact ⟨y, hy, hya.trans heq⟩
          · exact ih3 x (List.mem_cons_of_mem _ hx)
    · have hrab : (a.1 == b.1) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hrab, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨ih1, ih2, ih3⟩ := eraseRepsBy_fst (b :: as) hbs
      have hab : a.1 ≤ b.1 := ha b List.mem_cons_self
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun k hk => ?_, ih1⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
        have hby : b.1 ≤ y.1 := by
          rcases List.mem_cons.mp (ih2 y hy) with rfl | hy'
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp hbs).1 y hy'
        omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih2 x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, List.mem_cons_self, rfl⟩
        · obtain ⟨y, hy, hyx⟩ := ih3 x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hyx⟩

end PrunedLeaves

/-- Two lists strictly ascending in a key, related by a relation that preserves the key, in which
every element of each list is related to some element of the other, are related elementwise. -/
theorem lrel_of_sorted {α β : Type} (R : α → β → Prop) (ka : α → Nat) (kb : β → Nat)
    (hk : ∀ a b, R a b → ka a = kb b) :
    ∀ (as : List α) (bs : List β), (as.map ka).Pairwise (· < ·) → (bs.map kb).Pairwise (· < ·) →
      (∀ a ∈ as, ∃ b ∈ bs, R a b) → (∀ b ∈ bs, ∃ a ∈ as, R a b) → LRel R as bs
  | [], [], _, _, _, _ => trivial
  | [], b :: _, _, _, _, hb => by obtain ⟨_, ha, _⟩ := hb b List.mem_cons_self; cases ha
  | a :: _, [], _, _, ha, _ => by obtain ⟨_, hb, _⟩ := ha a List.mem_cons_self; cases hb
  | a :: as, b :: bs, hsa, hsb, ha, hb => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hsa hsb
    obtain ⟨b', hb', hab'⟩ := ha a List.mem_cons_self
    obtain ⟨a', ha', hba'⟩ := hb b List.mem_cons_self
    have hkab : ka a = kb b := by
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hk _ _ hab'
      · rcases List.mem_cons.mp ha' with rfl | ha'
        · exact hk _ _ hba'
        · have h1 := hsb.1 b' hb'; have h2 := hsa.1 a' ha'
          have h3 := hk _ _ hab'; have h4 := hk _ _ hba'
          omega
    have hRab : R a b := by
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hab'
      · have h1 := hsb.1 b' hb'; have h3 := hk _ _ hab'; omega
    refine ⟨hRab, lrel_of_sorted R ka kb hk as bs hsa.2 hsb.2 ?_ ?_⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := ha x (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp hy with rfl | hy
      · have h1 := hsa.1 x hx; have h3 := hk _ _ hxy; omega
      · exact ⟨y, hy, hxy⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hb y (List.mem_cons_of_mem _ hy)
      rcases List.mem_cons.mp hx with rfl | hx
      · have h1 := hsb.1 y hy; have h3 := hk _ _ hxy; omega
      · exact ⟨x, hx, hxy⟩

theorem LRel.map_right {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop} (f : β → γ)
    (h : ∀ a b, R a b → S a (f b)) :
    ∀ {as : List α} {bs : List β}, LRel R as bs → LRel S as (bs.map f)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, LRel.map_right f h h2⟩

theorem frontierToList_sorted :
    ∀ {M : FrontierList}, FrontierStrictlySorted M →
      ((frontierToList M).map (·.idx)).Pairwise (· < ·)
  | .nil, _ => by simp [frontierToList]
  | .cons a rest, hs => by
    simp only [frontierToList, List.map_cons, List.pairwise_cons, List.mem_map]
    refine ⟨?_, frontierToList_sorted (frontierStrictlySorted_tail hs)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact frontierStrictlySorted_lt_of_mem hs (mem_frontierToList.mp hx)

theorem frontierLeaves_mem (lhs : NatList) (logMax : Nat) :
    ∀ (indices : BitListList) (rows : U64List3) (n : FrontierNode),
      FrontierMem n (frontierLeaves indices rows lhs logMax).nodes →
      ∃ bits r, QueryPairMem bits r indices rows ∧
        n = { idx := bitsToNum bits, bits := bits, rows := r,
              digest := (leafHashAt r lhs logMax).digest }
  | .nil, .nil, _, hn => hn.elim
  | .nil, .cons _ _, _, hn => hn.elim
  | .cons _ _, .nil, _, hn => hn.elim
  | .cons bits irest, .cons r rrest, n, hn => by
    unfold frontierLeaves at hn
    dsimp only at hn
    rcases hn with rfl | hn
    · exact ⟨bits, r, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · obtain ⟨b', r', hm, he⟩ := frontierLeaves_mem lhs logMax irest rrest n hn
      exact ⟨b', r', Or.inr hm, he⟩

theorem queryPairMem_index :
    ∀ {bits : BitList} {r : U64ListList} {indices : BitListList} {rows : U64List3},
      QueryPairMem bits r indices rows →
      ∃ (t : Nat) (h1 : t < (bitListListToList indices).length)
        (h2 : t < (u64List3ToList rows).length),
        (bitListListToList indices)[t] = bits ∧ (u64List3ToList rows)[t] = r
  | _, _, .nil, _, h => h.elim
  | _, _, .cons _ _, .nil, h => h.elim
  | _, _, .cons b br, .cons q qr, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, by simp [bitListListToList], by simp [u64List3ToList], rfl, rfl⟩
    · obtain ⟨t, h1, h2, e1, e2⟩ := queryPairMem_index h
      exact ⟨t + 1, by simp [bitListListToList]; omega, by simp [u64List3ToList]; omega, e1, e2⟩

theorem lookup_of_mem {β : Type} (k : Nat) :
    ∀ (l : List (Nat × β)), (∃ e ∈ l, e.1 = k) → ∃ p, l.lookup k = some p ∧ (k, p) ∈ l
  | [], ⟨_, he, _⟩ => by cases he
  | (k', v) :: l, ⟨e, he, hek⟩ => by
    rw [List.lookup_cons]
    by_cases hkk : k = k'
    · subst hkk
      simp
    · have hf : (k == k') = false := beq_eq_false_iff_ne.mpr hkk
      simp only [hf]
      have : ∃ e ∈ l, e.1 = k := by
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd hek.symm hkk
        · exact ⟨e, he, hek⟩
      obtain ⟨p, hp, hm⟩ := lookup_of_mem k l this
      exact ⟨p, hp, List.mem_cons_of_mem _ hm⟩

theorem mapM_lookup {β : Type} (found : List (Nat × List β)) :
    ∀ (l : List Nat), (∀ i ∈ l, ∃ e ∈ found, e.1 = i) →
      ∃ ps, l.mapM (fun i => (found.lookup i).map List.reverse) = some ps ∧
        LRel (fun i q => ∃ p, (i, p) ∈ found ∧ q = p.reverse) l ps
  | [], _ => ⟨[], rfl, trivial⟩
  | i :: l, h => by
    obtain ⟨p, hp, hm⟩ := lookup_of_mem i found (h i List.mem_cons_self)
    obtain ⟨ps, hps, hrel⟩ := mapM_lookup found l (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨p.reverse :: ps, ?_, ⟨⟨p, hm, rfl⟩, hrel⟩⟩
    simp [List.mapM_cons, hp, hps]

theorem validQuery_getElem {L : Nat} :
    ∀ {indices : BitListList}, ValidQueryIndices L indices →
      ∀ (t : Nat) (h : t < (bitListListToList indices).length),
        ValidBits (bitListListToList indices)[t] ∧ bitListLen (bitListListToList indices)[t] = L
  | .nil, _, t, h => by simp [bitListListToList] at h
  | .cons _ _, ⟨hv, hl, _⟩, 0, _ => ⟨hv, hl⟩
  | .cons _ rest, ⟨_, _, hr⟩, t + 1, h => by
    simp only [bitListListToList, List.length_cons] at h
    exact validQuery_getElem hr t (by omega)

/-! ## The mirror's acceptance -/


/-- What `mmcsVerifyMulti` checks, unfolded: one row list per index, the leaves and their sort
pass, the walk passes, exhausts the proof and ends with one node, whose digest is the cap. -/
theorem mmcsVerifyMulti_unfold {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (hok : mmcsVerifyMulti cap rows lhs indices proof logMax = 1) :
    let leaves := frontierLeaves indices rows lhs logMax
    let sorted := frontierSortFuel (frontierLen leaves.nodes + 2) leaves.nodes
    let fold := frontierFold sorted.nodes proof lhs logMax
    u64List3Len rows = bitListListLen indices ∧ leaves.ok = 1 ∧ sorted.ok = 1 ∧ fold.ok = 1 ∧
      fold.proof = .nil ∧ ∃ root, fold.nodes = .cons root .nil ∧ cap = .cons root.digest .nil := by
  unfold mmcsVerifyMulti at hok
  by_cases hlen : u64List3Len rows ≠ bitListListLen indices
  · rw [ite_eq_left (bne_iff_ne.mpr hlen)] at hok; cases hok
  rw [ite_eq_right (by rw [bne_iff_ne]; exact hlen)] at hok
  dsimp only at hok ⊢
  refine ⟨by omega, ?_⟩
  have hl01 := frontierLeaves_ok_zero_or_one lhs logMax indices rows
  generalize frontierLeaves indices rows lhs logMax = leavesRes at hok hl01 ⊢
  rcases hl01 with hl0 | hl1
  · simp [hl0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq, hl1]; omega)] at hok
  have hs01 := frontierSortFuel_ok_zero_or_one (frontierLen leavesRes.nodes + 2) leavesRes.nodes
  generalize frontierSortFuel (frontierLen leavesRes.nodes + 2) leavesRes.nodes = sortedRes
    at hok hs01 ⊢
  rcases hs01 with hs0 | hs1
  · simp [hs0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq, hs1]; omega)] at hok
  have hf01 := frontierFold_ok_zero_or_one lhs logMax sortedRes.nodes proof
  generalize frontierFold sortedRes.nodes proof lhs logMax = foldRes at hok hf01 ⊢
  rcases hf01 with hf0 | hf1
  · simp [hf0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq, hf1]; omega)] at hok
  refine ⟨hl1, hs1, hf1, ?_⟩
  cases hpr : foldRes.proof with
  | cons _ _ => rw [hpr] at hok; cases hok
  | nil =>
    rw [hpr] at hok
    refine ⟨rfl, ?_⟩
    cases hfn : foldRes.nodes with
    | nil => rw [hfn] at hok; cases hok
    | cons root noMore =>
      rw [hfn] at hok
      cases noMore with
      | cons _ _ => cases hok
      | nil =>
        dsimp only at hok
        by_cases hidx : root.idx ≠ 0
        · rw [ite_eq_left (bne_iff_ne.mpr hidx)] at hok; cases hok
        rw [ite_eq_right (by rw [bne_iff_ne]; exact hidx)] at hok
        cases cap with
        | nil => cases hok
        | cons expected capRest =>
          cases capRest with
          | cons _ _ => cases hok
          | nil =>
            have hexp : expected = root.digest :=
              (digestBytesEq_eq_one_iff expected root.digest).mp hok
            exact ⟨root, rfl, by rw [hexp]⟩

/-! ## The opening -/

/-- **`prunedMmcs` accepts what the mirror accepts**: under the hypotheses of
`mmcsVerifyMulti_verifyOpenings`, if CertiFRI's pruned proof `pp` holds the digests of the mirror's
proof `proof`, CertiFRI's pruned MMCS check accepts the opening. -/
theorem mmcsVerifyMulti_prunedMmcs {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    {root : Digest} {dims : Array Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))} {pp : PrunedPaths Digest}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = logMax)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList indices) idxs.toList)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices logMax indices) (hpp : PathsRel proof pp)
    (hok : mmcsVerifyMulti cap rows lhs indices proof logMax = 1) :
    (prunedMmcs v6Hasher).verifyMultiBatch root dims idxs opened pp = true := by
  obtain ⟨hlen, hl1, hs1, hf1, hfp, mroot, hfn, hcapEq⟩ := mmcsVerifyMulti_unfold hok
  set ds := dims.toList with hds
  set I := bitListListToList indices with hI
  set Q := u64List3ToList rows with hQ
  have hlenI : I.length = idxs.size := by simpa using hidx.length_eq
  have hlenQ : Q.length = opened.size := by simpa using hrows.length_eq
  have hIQ : I.length = Q.length := by
    rw [hI, hQ, length_bitListListToList, length_u64List3ToList]; omega
  have hsz : opened.size = idxs.size := by omega
  -- the mirror's sorted leaves
  have hleaves := frontierLeaves_sound lhs logMax indices rows hvIdx hl1
  have hsorted := frontierSortFuel_sound logMax _ _ hleaves.1 (by omega) hs1
  set S := (frontierSortFuel (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
    (frontierLeaves indices rows lhs logMax).nodes).nodes with hS
  -- the node of query `t`
  have hqnode : ∀ (t : Nat) (h1 : t < I.length) (h2 : t < Q.length),
      FrontierMem (FrontierNode.mk (bitsToNum I[t]) I[t] Q[t] (leafHashAt Q[t] lhs logMax).digest) S :=
    fun t h1 h2 => (hsorted.2.2 _).mpr (hleaves.2 _ _ (queryPairMem_getElem indices rows t h1 h2)).2
  have hIt : ∀ (t : Nat) (h1 : t < I.length) (h3 : t < idxs.size), bitsToNum I[t] = idxs[t] :=
    fun t h1 h3 => by
      rw [← Array.getElem_toList]; exact LRel.getElem hidx t h1 (by simpa using h3)
  have hQt : ∀ (t : Nat) (h2 : t < Q.length) (h4 : t < opened.size), RowsRel Q[t] opened[t] :=
    fun t h2 h4 => by
      rw [← Array.getElem_toList]; exact LRel.getElem hrows t h2 (by simpa using h4)
  -- queries at one index open the same rows
  have hdup : ∀ (t t' : Nat) (ht : t < idxs.size) (ht' : t' < idxs.size),
      idxs[t] = idxs[t'] → opened[t]'(by omega) = opened[t']'(by omega) ∧
        Q[t]'(by omega) = Q[t']'(by omega) := by
    intro t t' ht ht' he
    have heq := frontierStrictlySorted_unique hsorted.2.1 _ _ (hqnode t (by omega) (by omega))
      (hqnode t' (by omega) (by omega))
      (by simp only; rw [hIt t (by omega) ht, hIt t' (by omega) ht', he])
    have hQe : Q[t]'(by omega) = Q[t']'(by omega) := by
      simp only [FrontierNode.mk.injEq] at heq; exact heq.2.2.1
    refine ⟨RowsRel.unique (hQt t (by omega) (by omega)) ?_, hQe⟩
    rw [hQe]; exact hQt t' (by omega) (by omega)
  -- CertiFRI's leaves
  set queries := idxs.toList.zip (opened.toList.map (·.toList)) with hqueries
  have hmemq : ∀ x, x ∈ queries ↔ ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size),
      x = (idxs[t], opened[t].toList) := by
    intro x
    rw [hqueries, List.mem_iff_getElem]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [List.length_zip, List.length_map, Array.length_toList] at ht
      exact ⟨t, by omega, by omega, by simp⟩
    · rintro ⟨t, ht, ho, rfl⟩
      exact ⟨t, by simp; omega, by simp⟩
  set sortedQ := queries.mergeSort (fun a b => decide (a.1 ≤ b.1)) with hsortedQ
  have hpw : sortedQ.Pairwise (fun a b => a.1 ≤ b.1) := by
    have := List.pairwise_mergeSort (le := fun a b : Nat × List (Array Goldilocks) =>
      decide (a.1 ≤ b.1)) (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
      (fun a b => by simp; omega) queries
    exact this.imp (fun h => by simpa using h)
  obtain ⟨hE1, hE2, hE3⟩ := PrunedLeaves.eraseRepsBy_fst sortedQ hpw
  set E := sortedQ.eraseRepsBy (fun a b => a.1 == b.1) with hE
  have hEq : ∀ y ∈ E, ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size),
      y = (idxs[t], opened[t].toList) := fun y hy =>
    (hmemq y).mp (List.mem_mergeSort.mp (hE2 y hy))
  have hEex : ∀ (t : Nat) (ht : t < idxs.size), ∃ y ∈ E, y.1 = idxs[t] := by
    intro t ht
    obtain ⟨y, hy, hyx⟩ := hE3 (idxs[t], opened[t].toList)
      (List.mem_mergeSort.mpr ((hmemq _).mpr ⟨t, ht, by omega, rfl⟩))
    exact ⟨y, hy, hyx⟩
  let mk : Nat × List (Array Goldilocks) → PNode := fun q =>
    { index := q.1, rows := q.2, digest := Merkle.groupDigest v6Hasher ds q.2 logMax,
      below := [(q.1, [])] }
  have hleaf : Pruned.leaves v6Hasher ds logMax queries = E.map mk := rfl
  -- the leaves are related
  have hRq : ∀ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size) (m : FrontierNode),
      m.idx = idxs[t] → m.rows = Q[t]'(by omega) →
      m.digest = (leafHashAt (Q[t]'(by omega)) lhs logMax).digest →
      PNodeRel opened m (mk (idxs[t], opened[t].toList)) := by
    intro t ht ho m hmi hmr hmd
    have hrt := hQt t (by omega) ho
    obtain ⟨-, hdig⟩ := leafHashAt_eq hrt hl (hbound _ (Array.getElem_mem_toList ho)) logMax
    refine ⟨hmi, ?_, opened[t], Array.getElem_mem_toList ho, rfl, hmr ▸ hrt⟩
    rw [hmd, hdig]

  have hR0 : LRel (PNodeRel opened) (frontierToList S) (E.map mk) := by
    refine LRel.map_right mk (fun _ _ h => h) ?_
    refine lrel_of_sorted (fun m q => PNodeRel opened m (mk q)) (·.idx) Prod.fst
      (fun _ _ h => h.1) _ _ (frontierToList_sorted hsorted.2.1) hE1 ?_ ?_
    · intro a ha
      have haS := mem_frontierToList.mp ha
      obtain ⟨bits, r, hm, rfl⟩ := frontierLeaves_mem lhs logMax indices rows a
        ((hsorted.2.2 a).mp haS)
      obtain ⟨t, h1, h2, e1, e2⟩ := queryPairMem_index hm
      obtain ⟨y, hy, hy1⟩ := hEex t (by rw [← hlenI]; exact h1)
      obtain ⟨t', ht', ho', rfl⟩ := hEq y hy
      obtain ⟨hop, hQe⟩ := hdup t' t ht' (by rw [← hlenI]; exact h1) hy1
      refine ⟨_, hy, hRq t' ht' ho' _ ?_ ?_ ?_⟩
      · show bitsToNum bits = idxs[t']
        rw [← e1, hIt t h1 (by rw [← hlenI]; exact h1)]; exact hy1.symm
      · show r = Q[t']
        rw [← e2, hQe]
      · show (leafHashAt r lhs logMax).digest = (leafHashAt Q[t'] lhs logMax).digest
        rw [← e2, hQe]
    · intro y hy
      obtain ⟨t, ht, ho, rfl⟩ := hEq y hy
      exact ⟨_, mem_frontierToList.mpr (hqnode t (by omega) (by omega)),
        hRq t ht ho _ (hIt t (by omega) ht) rfl rfl⟩
  -- the leaves satisfy the path invariant, and every query is recorded below one
  have hB0 : ∀ n ∈ E.map mk, ∀ e ∈ n.below, BelowOk ds idxs opened logMax logMax n e := by
    intro n hn e he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
    obtain ⟨t, ht, ho, rfl⟩ := hEq y hy
    simp only [mk, List.mem_singleton] at he
    subst he
    exact ⟨by simp, by simp only [Nat.sub_self, Nat.shiftRight_zero]; rfl, t, ht, ho, rfl,
      by simp only [List.reverse_nil, Merkle.climb]; rfl, fun _ _ => rfl⟩
  have hC0 : ∀ (t : Nat) (ht : t < idxs.size), ∃ n ∈ E.map mk, ∃ e ∈ n.below, e.1 = idxs[t] := by
    intro t ht
    obtain ⟨y, hy, hy1⟩ := hEex t ht
    exact ⟨mk y, List.mem_map_of_mem hy, (y.1, []), List.mem_singleton_self _, hy1⟩
  -- the walk
  obtain ⟨N', sup', hwalk, hRN, hPN, hBN, hCN⟩ := walk_sim lhs ds opened idxs logMax hl hwidths
    hbound logMax S (E.map mk) proof pp.siblingHashes.toList (Nat.le_refl _) hsorted.1
    hsorted.2.1 hR0 hB0 hpp hf1
  rw [hfp] at hPN
  rw [hfn] at hRN
  have hsup : sup' = [] := by
    cases sup' with
    | nil => rfl
    | cons _ _ => exact hPN.elim
  obtain ⟨nr, rfl⟩ : ∃ nr, N' = [nr] := by
    rcases N' with _ | ⟨nr, _ | ⟨_, _⟩⟩
    · exact hRN.elim
    · exact ⟨nr, rfl⟩
    · exact hRN.2.elim
  subst hsup
  have hroot : nr.digest = root := by
    have hc := hcap.symm.trans hcapEq
    simp only [DigestBytesList.cons.injEq, and_true] at hc
    exact (digestBytesOf_injective (hc.trans hRN.1.2.1)).symm
  have hcov : ∀ (t : Nat) (ht : t < idxs.size), ∃ e ∈ nr.below, e.1 = idxs[t] := by
    intro t ht
    obtain ⟨n, hn, e, he, he1⟩ := hC0 t ht
    obtain ⟨n', hn', e', he', he'1⟩ := hCN n hn e he
    simp only [List.mem_singleton] at hn'
    subst hn'
    exact ⟨e', he', he'1.trans he1⟩
  -- the restored paths
  obtain ⟨ps, hps, hpsRel⟩ := mapM_lookup nr.below idxs.toList (fun i hi => by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [Array.length_toList] at ht
    simpa using hcov t ht)
  have hwalk' : Pruned.walk v6Hasher dims.toList (Merkle.maxLogHeight dims.toList)
      (Pruned.leaves v6Hasher dims.toList (Merkle.maxLogHeight dims.toList)
        (idxs.toList.zip (opened.toList.map (·.toList)))) pp.siblingHashes.toList =
      some ([nr], []) := by
    rw [htop]; exact hwalk
  have hrp : restorePaths v6Hasher dims idxs opened pp = some ps.toArray := by
    have hd : (dims.isEmpty || opened.size != idxs.size) = false := by
      simp [Array.isEmpty, hne, hsz]
    unfold restorePaths
    simp only [hd, Bool.false_eq_true, ↓reduceIte, hwalk', List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [Array.mapM_eq_mapM_toList, hps]
    rfl
  unfold prunedMmcs
  dsimp only
  rw [hrp]
  have hpslen : ps.length = idxs.size := by simpa using hpsRel.length_eq.symm
  unfold Merkle.verifyOpenings
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.size_toArray]
  refine ⟨⟨hsz, hpslen⟩, fun t ht => ?_⟩
  rw [Array.getElem?_eq_getElem ht, Array.getElem?_eq_getElem (by omega : t < opened.size),
    List.getElem?_toArray, List.getElem?_eq_getElem (by omega : t < ps.length)]
  dsimp only
  obtain ⟨p, hpm, hpe⟩ := LRel.getElem hpsRel t (by simpa using ht) (by omega)
  simp only [Array.getElem_toList] at hpm hpe
  rw [hpe]
  obtain ⟨hplen, -, t', ht', ho', hit', hcl, -⟩ := hBN nr List.mem_cons_self _ hpm
  obtain ⟨hop, -⟩ := hdup t' t ht' ht hit'
  simp only at hplen hcl
  rw [hop] at hcl
  have hmemR : opened[t] ∈ opened.toList := Array.getElem_mem_toList _
  have hvb := validQuery_getElem hvIdx t (by rw [hI] at hlenI; omega)
  have hlt := bitsToNum_lt hvb.1
  rw [hvb.2, hIt t (by omega) ht] at hlt
  unfold Merkle.verifyOpening
  rw [← hds]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq, htop,
    List.length_reverse, hplen, Nat.sub_zero]
  refine ⟨⟨⟨⟨?_, hwidths _ hmemR⟩, trivial⟩, hlt⟩, ?_⟩
  · intro h0; exact hne (by simp [h0])
  · rw [hcl, hroot]


end WireBridge
