import IxCCAiur.Compression.WireBridge.MmcsOpening
import CryptixProofs.CertiFRI.P3.GoldilocksWord

/-! # CertiFRI's pruned walk simulates the mirror's frontier walk (`WireBridge.PrunedWalk`)

CertiFRI restores one authentication path per query from a pruned multi-opening proof by walking
the frontier of the tree from the leaves to the root (`Pruned.ascend`, `Pruned.walk`); the mirror
checks the same proof by walking its own frontier (`frontierLevelFuel`, `frontierFold`). The two
walks take the same steps: at each level they visit the nodes in ascending order of index, pair
two nodes with one parent, take the sibling of any other node from the front of the proof, and
inject the rows of the left node.

This module proves the simulation one level at a time (`ascend_sim`) and over the whole walk
(`walk_sim`). The nodes of the two walks are related by `PNodeRel`: same index, the mirror's digest
is the bytes of CertiFRI's, and CertiFRI's rows are the opened rows of a query that the mirror's
rows encode. Along the way, every entry `(index, path)` that CertiFRI records below a node
satisfies `BelowOk`: the recorded siblings, leaf level first, climb from the leaf of a query at
`index`, injecting that query's own rows, to the node's digest, and the query's rows agree with the
node's on every height still to be injected. The agreement of the rows of two paired nodes is the
mirror's `assertSameClaims` check of `selectRowsLe`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Frontier

/-- A node of CertiFRI's pruned walk under the pinned verifier's types. -/
abbrev PNode := Pruned.Node Goldilocks Digest

/-! ## Lists -/

def frontierToList : FrontierList → List FrontierNode
  | .nil => []
  | .cons x xs => x :: frontierToList xs

theorem mem_frontierToList {x : FrontierNode} :
    ∀ {xs : FrontierList}, x ∈ frontierToList xs ↔ FrontierMem x xs
  | .nil => by simp [frontierToList, FrontierMem]
  | .cons y ys => by
    simp only [frontierToList, List.mem_cons, FrontierMem]
    rw [mem_frontierToList]

theorem LRel.unique {α β : Type} {R : α → β → Prop}
    (hR : ∀ x a b, R x a → R x b → a = b) :
    ∀ {xs : List α} {as bs : List β}, LRel R xs as → LRel R xs bs → as = bs
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | x :: _, _ :: _, _ :: _, ha, hb => by
    rw [hR x _ _ ha.1 hb.1, LRel.unique hR ha.2 hb.2]

theorem WRel.unique : ∀ (x : U64Bytes) (a b : Goldilocks), WRel x a → WRel x b → a = b :=
  fun _ _ _ ha hb => Goldilocks.toNat_injective (ha.2.symm.trans hb.2)

theorem RowsRel.unique {q : U64ListList} {a b : Array (Array Goldilocks)}
    (ha : RowsRel q a) (hb : RowsRel q b) : a = b := by
  have := LRel.unique (R := fun r (a : Array Goldilocks) => LRel WRel (u64ListToList r) a.toList)
    (fun x a b ha hb => Array.toList_inj.mp (LRel.unique WRel.unique ha hb)) ha hb
  exact Array.toList_inj.mp this

theorem LRel.mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | [], [], _, _, hb => by cases hb
  | a :: _, _ :: _, ⟨h1, h2⟩, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨a', ha', hr⟩ := LRel.mem_left h2 b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hr⟩

/-! ## Climbs -/

theorem climb_append (H : MerkleHasher Goldilocks Digest) (ds : List Dimensions)
    (rows : List (Array Goldilocks)) :
    ∀ (p q : List Digest) (k i : Nat) (d : Digest),
      Merkle.climb H ds rows k i d (p ++ q) =
        Merkle.climb H ds rows (k - p.length) (i >>> p.length) (Merkle.climb H ds rows k i d p) q
  | [], q, k, i, d => by simp [Merkle.climb]
  | x :: p, q, k, i, d => by
    simp only [List.cons_append, Merkle.climb, List.length_cons]
    rw [climb_append H ds rows p q]
    congr 1
    · omega
    · simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [Nat.mul_comm]

theorem inject_congr {H : MerkleHasher Goldilocks Digest} {ds : List Dimensions}
    {r r' : List (Array Goldilocks)} {h : Nat} (d : Digest)
    (he : Merkle.groupRows ds r h = Merkle.groupRows ds r' h) :
    Merkle.inject H ds r h d = Merkle.inject H ds r' h d := by
  unfold Merkle.inject Merkle.groupDigest
  rw [he]

theorem parent_even {H : MerkleHasher Goldilocks Digest} {i : Nat} (hi : i % 2 = 0)
    (d s : Digest) : Merkle.parent H i d s = H.compress d s := by
  simp [Merkle.parent, hi]

theorem parent_odd {H : MerkleHasher Goldilocks Digest} {i : Nat} (hi : i % 2 = 1)
    (d s : Digest) : Merkle.parent H i d s = H.compress s d := by
  simp [Merkle.parent, hi]

/-! ## The steps of `Pruned.ascend` -/

theorem ascend_single (ds : List Dimensions) (h : Nat) (n : PNode) (s : Digest)
    (sup : List Digest) :
    Pruned.ascend v6Hasher ds h [n] (s :: sup) = some ([n.parent v6Hasher ds h s []], sup) := by
  simp [Pruned.ascend]

theorem ascend_pair (ds : List Dimensions) (h : Nat) (n n2 : PNode) (ns : List PNode)
    (sup : List Digest) (hp : n.index / 2 = n2.index / 2) {N : List PNode} {S : List Digest}
    (hasc : Pruned.ascend v6Hasher ds h ns sup = some (N, S)) :
    Pruned.ascend v6Hasher ds h (n :: n2 :: ns) sup =
      some (n.parent v6Hasher ds h n2.digest (Pruned.addSibling n.digest n2.below) :: N, S) := by
  cases sup with
  | nil =>
    rw [Pruned.ascend.eq_3 _ _ _ _ _ _ _ (by simp), ite_eq_left_of_eq_true _ _ (eq_true hp)]
    simp only [hasc]
    rfl
  | cons s sup =>
    rw [Pruned.ascend.eq_2, ite_eq_left_of_eq_true _ _ (eq_true hp)]
    simp only [hasc]
    rfl

theorem ascend_unpaired (ds : List Dimensions) (h : Nat) (n n2 : PNode) (ns : List PNode)
    (s : Digest) (sup : List Digest) (hp : ¬ n.index / 2 = n2.index / 2) {N : List PNode}
    {S : List Digest} (hasc : Pruned.ascend v6Hasher ds h (n2 :: ns) sup = some (N, S)) :
    Pruned.ascend v6Hasher ds h (n :: n2 :: ns) (s :: sup) =
      some (n.parent v6Hasher ds h s [] :: N, S) := by
  rw [Pruned.ascend.eq_2, ite_eq_right_of_eq_false _ _ (eq_false hp)]
  simp only [hasc]
  rfl

/-! ## Relations -/

/-- A node of the mirror's frontier and a node of CertiFRI's: the same index, the digest's bytes,
and rows that are the opened rows `r` of a query, which the mirror's rows encode. -/
def PNodeRel (opened : Array (Array (Array Goldilocks))) (m : FrontierNode) (n : PNode) : Prop :=
  m.idx = n.index ∧ m.digest = digestBytesOf n.digest ∧
    ∃ r ∈ opened.toList, n.rows = r.toList ∧ RowsRel m.rows r

/-- An entry `e = (index, path)` below the node `n` of the layer of log-height `g`, in a tree of
depth `top`: `path` holds one sibling per level climbed, the latest first; `index` lies below
`n`; and some query at `index` climbs from its leaf along `path`, injecting its own rows, to the
digest of `n`, and agrees with the rows of `n` on every height below `g`. -/
def BelowOk (ds : List Dimensions) (idxs : Array Nat) (opened : Array (Array (Array Goldilocks)))
    (top g : Nat) (n : PNode) (e : Nat × List Digest) : Prop :=
  e.2.length = top - g ∧ e.1 >>> (top - g) = n.index ∧
    ∃ (t : Nat) (ht : t < idxs.size) (ho : t < opened.size), idxs[t] = e.1 ∧
      Merkle.climb v6Hasher ds opened[t].toList top e.1
        (Merkle.groupDigest v6Hasher ds opened[t].toList top) e.2.reverse = n.digest ∧
      ∀ h', h' < g → Merkle.groupRows ds opened[t].toList h' = Merkle.groupRows ds n.rows h'

/-- One level up: an entry below `n` in the layer `h + 1`, extended by the sibling `s`, lies
below the parent `P`, when `P`'s digest injects `P`'s rows into the parent of `n` and `s`, and
the rows of `P` agree with those of `n` on every height up to `h`. -/
theorem belowOk_parent {ds : List Dimensions} {idxs : Array Nat}
    {opened : Array (Array (Array Goldilocks))} {top h : Nat} {n P : PNode}
    {e : Nat × List Digest} {s : Digest} (htop : h + 1 ≤ top)
    (he : BelowOk ds idxs opened top (h + 1) n e) (hidx : P.index = n.index / 2)
    (hdig : P.digest = Merkle.inject v6Hasher ds P.rows h (Merkle.parent v6Hasher n.index n.digest s))
    (hrows : ∀ h', h' ≤ h → Merkle.groupRows ds n.rows h' = Merkle.groupRows ds P.rows h') :
    BelowOk ds idxs opened top h P (e.1, s :: e.2) := by
  obtain ⟨hlen, hi, t, ht, ho, hit, hcl, hgr⟩ := he
  refine ⟨?_, ?_, t, ht, ho, hit, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · show e.1 >>> (top - h) = P.index
    rw [show top - h = (top - (h + 1)) + 1 by omega, Nat.shiftRight_add, hi,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, hidx]
  · show Merkle.climb v6Hasher ds opened[t].toList top e.1
      (Merkle.groupDigest v6Hasher ds opened[t].toList top) (s :: e.2).reverse = P.digest
    rw [List.reverse_cons, climb_append, List.length_reverse, hcl, hlen,
      show top - (top - (h + 1)) = h + 1 by omega, hi]
    simp only [Merkle.climb, Nat.add_sub_cancel]
    rw [hdig, inject_congr _ ((hgr h (Nat.lt_succ_self h)).trans (hrows h (Nat.le_refl h)))]
  · intro h' hh'
    exact (hgr h' (by omega)).trans (hrows h' (by omega))

/-- Rows that the mirror selects alike at a height are CertiFRI rows of that height alike. -/
theorem groupRows_eq_of_selectRows {lhs : NatList} {ds : List Dimensions} (hl : HeightsRel lhs ds)
    {q q' : U64ListList} {r r' : Array (Array Goldilocks)} (hq : RowsRel q r) (hq' : RowsRel q' r')
    {h : Nat} (he : selectRows q lhs h = selectRows q' lhs h) :
    Merkle.groupRows ds r.toList h = Merkle.groupRows ds r'.toList h := by
  have h1 := selectRows_groupRows (h := h) q r.toList lhs ds hq hl
  have h2 := selectRows_groupRows (h := h) q' r'.toList lhs ds hq' hl
  rw [← he] at h2
  exact LRel.unique WRel.unique h1 h2

/-! ## One level -/

theorem pNodeRel_parent {lhs : NatList} {ds : List Dimensions} (hl : HeightsRel lhs ds)
    {opened : Array (Array (Array Goldilocks))}
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    {a : FrontierNode} {n : PNode} (hna : PNodeRel opened a n) (h : Nat) (X : Digest)
    (pidx : Nat) (pbits : BitList) (hpidx : pidx = n.index / 2) (C : DigestBytes)
    (hC : C = digestBytesOf X) :
    (injectMaybe a.rows lhs h C).ok = 1 ∧
    PNodeRel opened (FrontierNode.mk pidx pbits a.rows (injectMaybe a.rows lhs h C).digest)
      (Pruned.Node.mk (n.index / 2) (Merkle.inject v6Hasher ds n.rows h X) n.rows []) := by
  obtain ⟨-, -, r, hr, hnr, hrr⟩ := hna
  obtain ⟨hok, hdig⟩ := injectMaybe_eq hrr hl (hB r hr) h X
  subst hC
  refine ⟨hok, hpidx, ?_, r, hr, hnr, hrr⟩
  rw [hdig, hnr]

theorem ascend_sim (lhs : NatList) (ds : List Dimensions)
    (opened : Array (Array (Array Goldilocks))) (idxs : Array Nat) (top h : Nat)
    (hl : HeightsRel lhs ds)
    (hW : ∀ r ∈ opened.toList, Merkle.widthsMatch ds r.toList = true)
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (htop : h + 1 ≤ top) :
    ∀ (fuel : Nat) (M : FrontierList) (N : List PNode) (proof : DigestBytesList)
      (sup : List Digest),
      FrontierAllWF (h + 1) M → FrontierStrictlySorted M →
      LRel (PNodeRel opened) (frontierToList M) N →
      (∀ n ∈ N, ∀ e ∈ n.below, BelowOk ds idxs opened top (h + 1) n e) →
      LRel DigestRel (digestBytesListToList proof) sup →
      (frontierLevelFuel fuel M proof lhs h).ok = 1 →
      ∃ N' sup', Pruned.ascend v6Hasher ds h N sup = some (N', sup') ∧
        LRel (PNodeRel opened) (frontierToList (frontierLevelFuel fuel M proof lhs h).nodes) N' ∧
        LRel DigestRel (digestBytesListToList (frontierLevelFuel fuel M proof lhs h).proof) sup' ∧
        (∀ n ∈ N', ∀ e ∈ n.below, BelowOk ds idxs opened top h n e) ∧
        (∀ n ∈ N, ∀ e ∈ n.below, ∃ n' ∈ N', ∃ e' ∈ n'.below, e'.1 = e.1)
  | 0, _, _, _, _, _, _, _, _, _, hok => by simp [frontierLevelFuel] at hok
  | fuel + 1, .nil, N, proof, sup, _, _, hR, _, hP, _ => by
    cases N with
    | cons _ _ => exact hR.elim
    | nil =>
      refine ⟨[], sup, by simp [Pruned.ascend], ?_, ?_, by simp, by simp⟩
      · simp [frontierLevelFuel, frontierToList, LRel]
      · simpa [frontierLevelFuel] using hP
  | fuel + 1, .cons a rest, N, proof, sup, ⟨hwa, hwr⟩, hsort, hR, hbel, hP, hok => by
    cases N with
    | nil => exact hR.elim
    | cons n ns =>
    obtain ⟨hna, hRs⟩ := hR
    rcases haBits : a.bits with _ | ⟨abit, aPB⟩
    · have := hwa.2.1; rw [haBits] at this; simp [bitListLen] at this
    have hab01 : abit = 0 ∨ abit = 1 := by
      have := hwa.1; rw [haBits] at this; exact this.1
    have haPWF : ValidBits aPB ∧ bitListLen aPB = h := by
      have h1 := hwa.1; have h2 := hwa.2.1
      rw [haBits] at h1 h2; simp only [ValidBits, bitListLen] at h1 h2
      exact ⟨h1.2, by omega⟩
    have haIdx : a.idx = bitsToNum (.cons abit aPB) := by rw [← haBits]; exact hwa.2.2
    have haDiv : bitsToNum aPB = n.index / 2 := by
      rw [← hna.1, haIdx]; simp only [bitsToNum]; rcases hab01 with rfl | rfl <;> omega
    have hnIdx : bitsToNum (.cons abit aPB) = n.index := by rw [← haIdx, hna.1]
    cases rest with
    | nil =>
      cases ns with
      | cons _ _ => exact hRs.elim
      | nil =>
      cases proof with
      | nil =>
        unfold frontierLevelFuel at hok; dsimp only at hok; rw [haBits] at hok; simp at hok
      | cons sib prest =>
        cases sup with
        | nil => exact hP.elim
        | cons s sup' =>
        obtain ⟨hsib, hPs⟩ := hP
        unfold frontierLevelFuel
        dsimp only
        rw [haBits]
        dsimp only
        have hC : compressOrdered abit a.digest sib =
            digestBytesOf (Merkle.parent v6Hasher n.index n.digest s) := by
          rw [hna.2.1, hsib, compressOrdered_eq hab01, digestBytesToP3_digestBytesOf, hnIdx]
        obtain ⟨-, hpr⟩ := pNodeRel_parent hl hB hna h _ (bitsToNum aPB) aPB haDiv _ hC
        refine ⟨[n.parent v6Hasher ds h s []], sup', ascend_single ds h n s sup', ?_, hPs, ?_, ?_⟩
        · exact ⟨hpr, trivial⟩
        · intro p hp e he
          simp only [List.mem_singleton] at hp
          subst hp
          simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map] at he
          obtain ⟨e0, he0, rfl⟩ := he
          exact belowOk_parent htop (hbel n List.mem_cons_self e0 he0) rfl rfl
            (fun _ _ => rfl)
        · intro m hm e he
          simp only [List.mem_singleton] at hm
          subst hm
          refine ⟨_, List.mem_singleton_self _, (e.1, s :: e.2), ?_, rfl⟩
          simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map]
          exact ⟨e, he, rfl⟩
    | cons b brest =>
      cases ns with
      | nil => exact hRs.elim
      | cons n2 ns' =>
      obtain ⟨hnb, hRs'⟩ := hRs
      rcases hwr with ⟨hwb, hwbr⟩
      rcases hbBits : b.bits with _ | ⟨bbit, bPB⟩
      · have := hwb.2.1; rw [hbBits] at this; simp [bitListLen] at this
      have hbb01 : bbit = 0 ∨ bbit = 1 := by
        have := hwb.1; rw [hbBits] at this; exact this.1
      have hbIdx : b.idx = bitsToNum (.cons bbit bPB) := by rw [← hbBits]; exact hwb.2.2
      have hbDiv : bitsToNum bPB = n2.index / 2 := by
        rw [← hnb.1, hbIdx]; simp only [bitsToNum]; rcases hbb01 with rfl | rfl <;> omega
      have hablt : n.index < n2.index := by rw [← hna.1, ← hnb.1]; exact hsort.1
      unfold frontierLevelFuel at hok ⊢
      dsimp only at hok ⊢
      rw [haBits, hbBits] at hok ⊢
      dsimp only at hok ⊢
      by_cases hpar : bitsToNum aPB = bitsToNum bPB
      · rw [ite_eq_left (beq_iff_eq.mpr hpar)] at hok ⊢
        dsimp only at hok ⊢
        have hpar' : n.index / 2 = n2.index / 2 := by rw [← haDiv, ← hbDiv, hpar]
        have hev : n.index % 2 = 0 := by omega
        have hod : n2.index % 2 = 1 := by omega
        generalize htailEq : frontierLevelFuel fuel brest proof lhs h = tail at hok ⊢
        have hfl : assertSameClaims (selectRowsLe a.rows lhs h) (selectRowsLe b.rows lhs h) = 1 ∧
            tail.ok = 1 := by
          by_cases h1 : assertSameClaims (selectRowsLe a.rows lhs h)
              (selectRowsLe b.rows lhs h) = 1
          · by_cases h3 : tail.ok = 1
            · exact ⟨h1, h3⟩
            · have h3f : (tail.ok == 1) = false := beq_false_of_ne h3; simp [h3f] at hok
          · have h1f : (assertSameClaims (selectRowsLe a.rows lhs h)
                (selectRowsLe b.rows lhs h) == 1) = false := beq_false_of_ne h1
            simp [h1f] at hok
        have hsel := (assertSameClaims_eq_one_iff _ _).mp hfl.1
        obtain ⟨ihN, ihS, ihAsc, ihR, ihP, ihB, ihC⟩ := ascend_sim lhs ds opened idxs top h hl hW hB
          htop fuel brest ns' proof sup hwbr
          (frontierStrictlySorted_tail (frontierStrictlySorted_tail hsort)) hRs'
          (fun m hm e he => hbel m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) e he) hP
          (htailEq ▸ hfl.2)
        rw [htailEq] at ihR ihP
        have hC : v6MerkleCompress a.digest b.digest =
            digestBytesOf (Merkle.parent v6Hasher n.index n.digest n2.digest) := by
          rw [hna.2.1, hnb.2.1, v6MerkleCompress_digestBytesOf, parent_even hev]
        obtain ⟨-, hpr⟩ := pNodeRel_parent hl hB hna h _ (bitsToNum aPB) aPB haDiv _ hC
        -- rows of the two paired nodes agree up to height `h`
        obtain ⟨-, -, ra, hra, hnra, hrra⟩ := hna
        obtain ⟨-, -, rb, hrb, hnrb, hrrb⟩ := hnb
        have hgr : ∀ h', h' ≤ h → Merkle.groupRows ds n2.rows h' = Merkle.groupRows ds n.rows h' := by
          intro h' hh'
          have hsr := selectRows_eq_of_selectRowsLe (ds.map (·.width)) a.rows b.rows lhs
            (rowsShape_of hrra (hW ra hra)) (rowsShape_of hrrb (hW rb hrb)) hsel h' hh'
          rw [hnra, hnrb]
          exact (groupRows_eq_of_selectRows hl hrra hrrb hsr).symm
        have hasc := ascend_pair ds h n n2 ns' sup hpar' ihAsc
        refine ⟨_, ihS, hasc, ⟨hpr, ihR⟩, ihP, ?_, ?_⟩
        · intro p hp e he
          rcases List.mem_cons.mp hp with rfl | hp
          · simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map] at he
            rcases he with ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩
            · exact belowOk_parent htop (hbel n List.mem_cons_self e0 he0) rfl rfl
                (fun _ _ => rfl)
            · refine belowOk_parent htop
                (hbel n2 (List.mem_cons_of_mem _ List.mem_cons_self) e0 he0) hpar' ?_ hgr
              show Merkle.inject v6Hasher ds n.rows h (Merkle.parent v6Hasher n.index n.digest
                  n2.digest) = Merkle.inject v6Hasher ds n.rows h
                  (Merkle.parent v6Hasher n2.index n2.digest n.digest)
              rw [parent_even hev, parent_odd hod]
          · exact ihB p hp e he
        · intro m hm e he
          rcases List.mem_cons.mp hm with rfl | hm
          · refine ⟨_, List.mem_cons_self, (e.1, n2.digest :: e.2), ?_, rfl⟩
            simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map]
            exact Or.inl ⟨e, he, rfl⟩
          · rcases List.mem_cons.mp hm with rfl | hm
            · refine ⟨_, List.mem_cons_self, (e.1, n.digest :: e.2), ?_, rfl⟩
              simp only [Pruned.Node.parent, Pruned.addSibling, List.mem_append, List.mem_map]
              exact Or.inr ⟨e, he, rfl⟩
            · obtain ⟨n', hn', e', he', hee⟩ := ihC m hm e he
              exact ⟨n', List.mem_cons_of_mem _ hn', e', he', hee⟩
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact hpar)] at hok ⊢
        have hpar' : ¬ n.index / 2 = n2.index / 2 := by rw [← haDiv, ← hbDiv]; exact hpar
        cases proof with
        | nil => simp at hok
        | cons sib prest =>
          cases sup with
          | nil => exact hP.elim
          | cons s sup' =>
          obtain ⟨hsib, hPs⟩ := hP
          dsimp only at hok ⊢
          generalize htailEq : frontierLevelFuel fuel (.cons b brest) prest lhs h = tail at hok ⊢
          have hfl : tail.ok = 1 := by
            by_cases h2 : tail.ok = 1
            · exact h2
            · have h2f : (tail.ok == 1) = false := beq_false_of_ne h2; simp [h2f] at hok
          obtain ⟨ihN, ihS, ihAsc, ihR, ihP, ihB, ihC⟩ := ascend_sim lhs ds opened idxs top h hl hW
            hB htop fuel (.cons b brest) (n2 :: ns') prest sup' ⟨hwb, hwbr⟩ hsort.2
            ⟨hnb, hRs'⟩ (fun m hm e he => hbel m (List.mem_cons_of_mem _ hm) e he) hPs
            (htailEq ▸ hfl)
          rw [htailEq] at ihR ihP
          have hC : compressOrdered abit a.digest sib =
              digestBytesOf (Merkle.parent v6Hasher n.index n.digest s) := by
            rw [hna.2.1, hsib, compressOrdered_eq hab01, digestBytesToP3_digestBytesOf, hnIdx]
          obtain ⟨-, hpr⟩ := pNodeRel_parent hl hB hna h _ (bitsToNum aPB) aPB haDiv _ hC
          have hasc := ascend_unpaired ds h n n2 ns' s sup' hpar' ihAsc
          refine ⟨_, ihS, hasc, ⟨hpr, ihR⟩, ihP, ?_, ?_⟩
          · intro p hp e he
            rcases List.mem_cons.mp hp with rfl | hp
            · simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil,
                List.mem_map] at he
              obtain ⟨e0, he0, rfl⟩ := he
              exact belowOk_parent htop (hbel n List.mem_cons_self e0 he0) rfl rfl
                (fun _ _ => rfl)
            · exact ihB p hp e he
          · intro m hm e he
            rcases List.mem_cons.mp hm with rfl | hm
            · refine ⟨_, List.mem_cons_self, (e.1, s :: e.2), ?_, rfl⟩
              simp only [Pruned.Node.parent, Pruned.addSibling, List.append_nil, List.mem_map]
              exact ⟨e, he, rfl⟩
            · obtain ⟨n', hn', e', he', hee⟩ := ihC m hm e he
              exact ⟨n', List.mem_cons_of_mem _ hn', e', he', hee⟩

/-! ## The walk -/

theorem walk_sim (lhs : NatList) (ds : List Dimensions)
    (opened : Array (Array (Array Goldilocks))) (idxs : Array Nat) (top : Nat)
    (hl : HeightsRel lhs ds)
    (hW : ∀ r ∈ opened.toList, Merkle.widthsMatch ds r.toList = true)
    (hB : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64) :
    ∀ (g : Nat) (M : FrontierList) (N : List PNode) (proof : DigestBytesList)
      (sup : List Digest), g ≤ top →
      FrontierAllWF g M → FrontierStrictlySorted M →
      LRel (PNodeRel opened) (frontierToList M) N →
      (∀ n ∈ N, ∀ e ∈ n.below, BelowOk ds idxs opened top g n e) →
      LRel DigestRel (digestBytesListToList proof) sup →
      (frontierFold M proof lhs g).ok = 1 →
      ∃ N' sup', Pruned.walk v6Hasher ds g N sup = some (N', sup') ∧
        LRel (PNodeRel opened) (frontierToList (frontierFold M proof lhs g).nodes) N' ∧
        LRel DigestRel (digestBytesListToList (frontierFold M proof lhs g).proof) sup' ∧
        (∀ n ∈ N', ∀ e ∈ n.below, BelowOk ds idxs opened top 0 n e) ∧
        (∀ n ∈ N, ∀ e ∈ n.below, ∃ n' ∈ N', ∃ e' ∈ n'.below, e'.1 = e.1)
  | 0, M, N, proof, sup, _, _, _, hR, hbel, hP, _ =>
    ⟨N, sup, rfl, by simpa [frontierFold] using hR, by simpa [frontierFold] using hP, hbel,
      fun n hn e he => ⟨n, hn, e, he, rfl⟩⟩
  | g + 1, M, N, proof, sup, htop, hwf, hsort, hR, hbel, hP, hok => by
    unfold frontierFold at hok ⊢
    dsimp only at hok ⊢
    have hst01 := frontierLevelFuel_ok_zero_or_one lhs g (frontierLen M + 1) M proof
    have hlev := frontierLevelFuel_sound lhs g (frontierLen M + 1) M proof hwf hsort
    have hasc0 := ascend_sim lhs ds opened idxs top g hl hW hB htop (frontierLen M + 1) M N proof
      sup hwf hsort hR hbel hP
    generalize hstEq : frontierLevelFuel (frontierLen M + 1) M proof lhs g = st
      at hok hst01 hlev hasc0 ⊢
    rcases hst01 with hst0 | hst1
    · simp [hst0] at hok
    · have hstf : (st.ok == 0) = false := by rw [hst1]; rfl
      simp only [hstf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      obtain ⟨N1, S1, hasc, hR1, hP1, hB1, hC1⟩ := hasc0 hst1
      obtain ⟨hwf1, hs1, -, -⟩ := hlev hst1
      obtain ⟨N2, S2, hwalk, hR2, hP2, hB2, hC2⟩ :=
        walk_sim lhs ds opened idxs top hl hW hB g st.nodes N1 st.proof S1 (by omega) hwf1 hs1
          hR1 hB1 hP1 hok
      refine ⟨N2, S2, ?_, hR2, hP2, hB2, ?_⟩
      · simp [Pruned.walk, hasc, hwalk]
      · intro n hn e he
        obtain ⟨n1, hn1, e1, he1, h1⟩ := hC1 n hn e he
        obtain ⟨n2, hn2, e2, he2, h2⟩ := hC2 n1 hn1 e1 he1
        exact ⟨n2, hn2, e2, he2, h2.trans h1⟩

end WireBridge
