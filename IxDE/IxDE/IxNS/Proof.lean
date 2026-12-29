import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth
import IxDE.IxNS.Resolve
import IxDE.IxNS.EnvHash
import IxDE.IxNS.Notary
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDE.IxNS.Proof` — Kernel-Proved Soundness Theorems & Hygiene Fences for Gate G3 (`IxNS`)

Proves all 11 headline Gate G3 security & correctness theorems strictly under standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`,
0 `bv_decide`, 0 `partial`, 0 `unsafe`, ZERO JSON):

1. `hcbpt_inclusion_sound` & `hcbpt_non_inclusion_disjoint` (+ eager-pruning canonicality)
2. `governanceClawback_blocks_unilateral_and_early_overwrite` & `irrevocable_blocks_ancestor_overwrite`
3. `prerotation_blocks_hijack` & `policySeq_monotonic_blocks_rollback`
4. `delegation_prefix_confined` & `subtreePredicate_monotonic`
5. `notary_rejects_rollback_and_detects_equivocation`
6. `rename_preserves_ixon_addresses` & `merge_surfaces_simp_and_instance_conflicts`
-/

set_option autoImplicit false

namespace IxDE.IxNS.Proof

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512
open Ix.Crypto.Hcbpt512
open IxDE.IxNS
open IxDE.IxNS.Wire

/-! ## 0. Pure Lawful `BEq` Helper Lemmas -/

private theorem digest64_beq_iff (a b : Digest64) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp [BEq.beq, Cryptix.CertiBlake2b.instBEqDigest64.beq]

private theorem digest64_beq_self (a : Digest64) : (a == a) = true :=
  (digest64_beq_iff a a).mpr rfl

private theorem digest64_bne_iff (a b : Digest64) : (a != b) = true ↔ a ≠ b := by
  simp only [bne, Bool.not_eq_true']
  constructor
  · intro h heq; subst heq; rw [digest64_beq_self] at h; cases h
  · intro hne
    cases hb : (a == b) with
    | false => rfl
    | true => exact False.elim (hne ((digest64_beq_iff a b).mp hb))

private theorem addr_beq_iff (a b : Address) : (a == b) = true ↔ a = b := by
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  simp only [BEq.beq, instBEqAddress.beq, ByteArray.beq, Address.mk.injEq, ByteArray.mk.injEq,
    Array.isEqv_eq_decide]
  simp [Array.ext_iff]
  exact ⟨fun ⟨h, f⟩ => ⟨h, fun i hi _ => f i hi⟩, fun ⟨h, f⟩ => ⟨h, fun i hi => f i hi (h ▸ hi)⟩⟩

private theorem addr_beq_self (a : Address) : (a == a) = true :=
  (addr_beq_iff a a).mpr rfl

private theorem addr_beq_false_of_ne {a b : Address} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h ((addr_beq_iff a b).mp hb))

private theorem addr_bne_self (a : Address) : (a != a) = false := by
  simp [bne, addr_beq_self]

private theorem addr_bne_of_ne {a b : Address} (h : a ≠ b) : (a != b) = true := by
  simp [bne, addr_beq_false_of_ne h]

private theorem nameSeg_beq_iff (a b : NameSegment) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqNameSegment.beq]

private theorem nameSeg_list_beq_iff (xs ys : List NameSegment) : (xs == ys) = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [BEq.beq]
  | cons x rest ih =>
    cases ys with
    | nil => simp [BEq.beq]
    | cons y rest2 =>
      simp only [BEq.beq, List.beq, Bool.and_eq_true, List.cons.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(nameSeg_beq_iff x y).mp h1, (ih rest2).mp h2⟩,
             fun ⟨h1, h2⟩ => ⟨(nameSeg_beq_iff x y).mpr h1, (ih rest2).mpr h2⟩⟩

private theorem nsName_beq_iff (a b : NsName) : (a == b) = true ↔ a = b := by
  cases a with | mk sa =>
  cases b with | mk sb =>
  simp only [BEq.beq, instBEqNsName.beq, NsName.mk.injEq]
  exact nameSeg_list_beq_iff sa sb

private theorem nsName_beq_self (a : NsName) : (a == a) = true :=
  (nsName_beq_iff a a).mpr rfl

private theorem simpRule_beq_iff (a b : SimpRuleEntry) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqSimpRuleEntry.beq, Bool.and_eq_true, SimpRuleEntry.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ =>
      ⟨(nsName_beq_iff _ _).mp h1, (nsName_beq_iff _ _).mp h2, (addr_beq_iff _ _).mp h3, beq_iff_eq.mp h4⟩,
    fun ⟨h1, h2, h3, h4⟩ =>
      ⟨(nsName_beq_iff _ _).mpr h1, (nsName_beq_iff _ _).mpr h2, (addr_beq_iff _ _).mpr h3, beq_iff_eq.mpr h4⟩⟩

private theorem simpRule_bne_of_ne {a b : SimpRuleEntry} (h : a ≠ b) : (a != b) = true := by
  simp only [bne, Bool.not_eq_true']
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h ((simpRule_beq_iff a b).mp hb))

private theorem instEntry_beq_iff (a b : InstanceEntry) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqInstanceEntry.beq, Bool.and_eq_true, InstanceEntry.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ =>
      ⟨(nsName_beq_iff _ _).mp h1, (nsName_beq_iff _ _).mp h2, (addr_beq_iff _ _).mp h3, beq_iff_eq.mp h4⟩,
    fun ⟨h1, h2, h3, h4⟩ =>
      ⟨(nsName_beq_iff _ _).mpr h1, (nsName_beq_iff _ _).mpr h2, (addr_beq_iff _ _).mpr h3, beq_iff_eq.mpr h4⟩⟩

private theorem instEntry_bne_of_ne {a b : InstanceEntry} (h : a ≠ b) : (a != b) = true := by
  simp only [bne, Bool.not_eq_true']
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h ((instEntry_beq_iff a b).mp hb))

/-! ## 1. 512-Bit `H-CBPT` Soundness (`hcbpt_inclusion_sound` & `hcbpt_non_inclusion_disjoint`) -/

/-- Collision-resistance assumption on domain-separated RFC 7693 `BLAKE2b-512` (`hashWithPersonal`):
    distinct `(personal, msg)` pairs never collide to the same 512-bit `Digest64`. -/
def HashInjective : Prop :=
  ∀ p1 p2 m1 m2, hashWithPersonal p1 m1 = hashWithPersonal p2 m2 → p1 = p2 ∧ m1 = m2

private theorem personal_node_ne_leaf :
    DomainTag.ixNsNode.personal ≠ DomainTag.ixNsChildLeaf.personal := by
  intro h
  have h0 := congrArg (fun ba => ba.data.toList) h
  simp [DomainTag.personal, DomainTag.personalList] at h0

private theorem personal_node_ne_branch :
    DomainTag.ixNsNode.personal ≠ DomainTag.ixNsChildBranch.personal := by
  intro h
  have h0 := congrArg (fun ba => ba.data.toList) h
  simp [DomainTag.personal, DomainTag.personalList] at h0

private theorem personal_leaf_ne_branch :
    DomainTag.ixNsChildLeaf.personal ≠ DomainTag.ixNsChildBranch.personal := by
  intro h
  have h0 := congrArg (fun ba => ba.data.toList) h
  simp [DomainTag.personal, DomainTag.personalList] at h0

private theorem emptyHash_ne_leafHash (hInj : HashInjective) (k v : Digest64) :
    emptyHash ≠ leafHash k v := by
  intro h
  exact personal_node_ne_leaf (hInj _ _ _ _ h).1

private theorem emptyHash_ne_branchHash (hInj : HashInjective)
    (p : List Bool) (lh rh : Digest64) :
    emptyHash ≠ branchHash p lh rh := by
  intro h
  exact personal_node_ne_branch (hInj _ _ _ _ h).1

private theorem leafHash_ne_branchHash (hInj : HashInjective)
    (k v : Digest64) (p : List Bool) (lh rh : Digest64) :
    leafHash k v ≠ branchHash p lh rh := by
  intro h
  exact personal_leaf_ne_branch (hInj _ _ _ _ h).1

private theorem leafHash_inj (hInj : HashInjective) {k1 v1 k2 v2 : Digest64}
    (h : leafHash k1 v1 = leafHash k2 v2) : k1 = k2 ∧ v1 = v2 := by
  have hm := (hInj _ _ _ _ h).2
  have henc : encodeInclusionProof ⟨k1, v1, []⟩ = encodeInclusionProof ⟨k2, v2, []⟩ := by
    unfold encodeInclusionProof
    simpa [ByteArray.append_assoc] using
      congrArg (fun x => inclusionHeader ++ x ++ encodeSteps []) hm
  have hdec := congrArg decodeInclusionProof? henc
  rw [decodeInclusionProof_encodeInclusionProof ⟨k1, v1, []⟩ (by simp) (by simp),
      decodeInclusionProof_encodeInclusionProof ⟨k2, v2, []⟩ (by simp) (by simp)] at hdec
  cases hdec
  exact ⟨rfl, rfl⟩

private theorem branchHash_inj (hInj : HashInjective) {p1 p2 : List Bool} {l1 r1 l2 r2 : Digest64}
    (hp1 : p1.length ≤ 512) (hp2 : p2.length ≤ 512)
    (h : branchHash p1 l1 r1 = branchHash p2 l2 r2) :
    p1 = p2 ∧ l1 = l2 ∧ r1 = r2 := by
  have hm := (hInj _ _ _ _ h).2
  have henc :
      encodeNonInclusionProof ⟨Digest64.zero, [], .divergedBranch p1 l1 r1⟩ =
      encodeNonInclusionProof ⟨Digest64.zero, [], .divergedBranch p2 l2 r2⟩ := by
    unfold encodeNonInclusionProof encodeNonInclusionWitness
    simpa [ByteArray.append_assoc] using
      congrArg (fun x =>
        nonInclusionHeader ++ Digest64.zero.toBytes ++ encodeSteps [] ++ ByteArray.mk #[0x01] ++ x) hm
  have hdec := congrArg decodeNonInclusionProof? henc
  rw [decodeNonInclusionProof_encodeNonInclusionProof
        ⟨Digest64.zero, [], .divergedBranch p1 l1 r1⟩ (by simp) (by simp) hp1,
      decodeNonInclusionProof_encodeNonInclusionProof
        ⟨Digest64.zero, [], .divergedBranch p2 l2 r2⟩ (by simp) (by simp) hp2] at hdec
  cases hdec
  exact ⟨rfl, rfl, rfl⟩

private theorem isPrefixOf_append_left {α : Type} [BEq α] [LawfulBEq α]
    (a b c : List α) (h : (a ++ b).isPrefixOf c = true) :
    a.isPrefixOf c = true := by
  induction a generalizing c with
  | nil => simp
  | cons x xs ih =>
    cases c with
    | nil => simp at h
    | cons y ys =>
      simp only [List.cons_append, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨h.1, ih ys h.2⟩

private theorem isPrefixOf_elem_eq {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (h : xs.isPrefixOf ys = true) (i : Nat) (hi : i < xs.length) :
    ∃ (hiy : i < ys.length), xs[i]'hi = ys[i]'hiy := by
  induction xs generalizing ys i with
  | nil => cases hi
  | cons x rest ih =>
    cases ys with
    | nil => simp at h
    | cons y ys' =>
      simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
      cases i with
      | zero => exact ⟨by simp, h.1⟩
      | succ j =>
        obtain ⟨hjy, heq⟩ := ih h.2 j (by simpa using hi)
        exact ⟨by simpa using Nat.succ_lt_succ hjy, heq⟩

private theorem getElem_append_head {α : Type} (xs ys : List α) (b : α) :
    (xs ++ (b :: ys))[xs.length]'(by simp) = b := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem isPrefixOf_elem_at_split {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (b : α) (ys zs : List α)
    (hpre : (xs ++ (b :: ys)).isPrefixOf zs = true) :
    ∃ (hz : xs.length < zs.length), zs[xs.length]'hz = b := by
  obtain ⟨hz, heq⟩ := isPrefixOf_elem_eq hpre xs.length (by simp)
  rw [getElem_append_head] at heq
  exact ⟨hz, heq.symm⟩

private theorem matchPrefixAt_of_isPrefixOf (pref p rest : List Bool) (k : Digest64)
    (hlt : pref.length + p.length < 512)
    (hpre : (pref ++ p ++ rest).isPrefixOf (keyBits k) = true) :
    matchPrefixAt p k pref.length = true := by
  induction p generalizing pref with
  | nil => rfl
  | cons b ps ih =>
    unfold matchPrefixAt
    have h1 : pref.length < 512 := by simp at hlt; omega
    have hpre1 : (pref ++ (b :: (ps ++ rest))).isPrefixOf (keyBits k) = true := by
      simpa [List.append_assoc] using hpre
    obtain ⟨_, heq⟩ := isPrefixOf_elem_at_split pref b (ps ++ rest) (keyBits k) hpre1
    have hkb : keyBit k pref.length = b := by
      rw [keyBits_getElem k pref.length h1] at heq
      exact heq
    simp only [h1, hkb, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
    have hpre' : ((pref ++ [b]) ++ ps ++ rest).isPrefixOf (keyBits k) = true := by
      simpa [List.append_assoc] using hpre
    have hlt' : (pref ++ [b]).length + ps.length < 512 := by simp at hlt ⊢; omega
    have := ih (pref ++ [b]) hlt' hpre'
    simpa using this

private theorem keyBit_of_isPrefixOf_step (pref p rest : List Bool) (b : Bool) (k : Digest64)
    (hlt : pref.length + p.length < 512)
    (hpre : (pref ++ p ++ [b] ++ rest).isPrefixOf (keyBits k) = true) :
    keyBit k (pref.length + p.length) = b := by
  have hpre1 : ((pref ++ p) ++ (b :: rest)).isPrefixOf (keyBits k) = true := by
    simpa [List.append_assoc] using hpre
  obtain ⟨_, heq⟩ := isPrefixOf_elem_at_split (pref ++ p) b rest (keyBits k) hpre1
  have hlen : (pref ++ p).length = pref.length + p.length := List.length_append
  rw [keyBits_getElem k (pref ++ p).length (by omega)] at heq
  simpa [hlen] using heq

private theorem hcbpt_inclusion_sound_aux (hInj : HashInjective) :
    ∀ (steps : List ProofStep) (pref : List Bool) (n : Node) (k v : Digest64),
      WFSub pref n →
      validSteps steps = true →
      (pref ++ pathBits steps).isPrefixOf (keyBits k) = true →
      computePath steps (leafHash k v) = nodeHash n →
      getAt pref.length n k = some v
  | [], pref, n, k, v, hwf, _, _, hcmp => by
    cases n with
    | empty => exact False.elim hwf
    | leaf ek ev =>
      simp only [computePath, nodeHash] at hcmp
      obtain ⟨hk, hv⟩ := leafHash_inj hInj hcmp
      subst hk; subst hv
      simp [getAt, digest64_beq_self]
    | branch p l r =>
      simp only [computePath, nodeHash] at hcmp
      exact False.elim (leafHash_ne_branchHash hInj k v p (nodeHash l) (nodeHash r) hcmp)
  | s :: rest, pref, n, k, v, hwf, hval, hpre, hcmp => by
    cases n with
    | empty => exact False.elim hwf
    | leaf ek ev =>
      simp only [computePath, nodeHash] at hcmp
      cases hw : s.wentRight <;> simp [hw] at hcmp
      · exact False.elim (leafHash_ne_branchHash hInj ek ev s.prefixBits _ s.sibling hcmp.symm)
      · exact False.elim (leafHash_ne_branchHash hInj ek ev s.prefixBits s.sibling _ hcmp.symm)
    | branch p l r =>
      obtain ⟨hlt, hl, hr⟩ := hwf
      simp only [validSteps, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨hsLen, hvalRest⟩ := hval
      simp only [computePath, nodeHash] at hcmp
      have hplen : p.length ≤ 512 := by omega
      have hslen' : s.prefixBits.length ≤ 512 := by omega
      cases hwr : s.wentRight with
      | false =>
        simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hcmp
        obtain ⟨hpEq, hlEq, _⟩ := branchHash_inj hInj hslen' hplen hcmp
        subst hpEq
        have hpre' : (pref ++ s.prefixBits ++ [false] ++ pathBits rest).isPrefixOf (keyBits k) = true := by
          simpa [pathBits, hwr, List.append_assoc] using hpre
        have hmp := matchPrefixAt_of_isPrefixOf pref s.prefixBits ([false] ++ pathBits rest) k hlt
          (by simpa [List.append_assoc] using hpre')
        have hkb := keyBit_of_isPrefixOf_step pref s.prefixBits (pathBits rest) false k hlt hpre'
        unfold getAt
        simp only [hlt, hmp, decide_true, Bool.and_self, ↓reduceIte, hkb, Bool.false_eq_true]
        have hlen : (pref ++ s.prefixBits ++ [false]).length = pref.length + s.prefixBits.length + 1 := by
          simp [Nat.add_assoc]
        rw [← hlen]
        exact hcbpt_inclusion_sound_aux hInj rest (pref ++ s.prefixBits ++ [false]) l k v
          hl hvalRest (by simpa [List.append_assoc] using hpre') hlEq
      | true =>
        simp only [hwr, ↓reduceIte] at hcmp
        obtain ⟨hpEq, _, hrEq⟩ := branchHash_inj hInj hslen' hplen hcmp
        subst hpEq
        have hpre' : (pref ++ s.prefixBits ++ [true] ++ pathBits rest).isPrefixOf (keyBits k) = true := by
          simpa [pathBits, hwr, List.append_assoc] using hpre
        have hmp := matchPrefixAt_of_isPrefixOf pref s.prefixBits ([true] ++ pathBits rest) k hlt
          (by simpa [List.append_assoc] using hpre')
        have hkb := keyBit_of_isPrefixOf_step pref s.prefixBits (pathBits rest) true k hlt hpre'
        unfold getAt
        simp only [hlt, hmp, decide_true, Bool.and_self, ↓reduceIte, hkb]
        have hlen : (pref ++ s.prefixBits ++ [true]).length = pref.length + s.prefixBits.length + 1 := by
          simp [Nat.add_assoc]
        rw [← hlen]
        exact hcbpt_inclusion_sound_aux hInj rest (pref ++ s.prefixBits ++ [true]) r k v
          hr hvalRest (by simpa [List.append_assoc] using hpre') hrEq

/-- **Theorem 1a (`hcbpt_inclusion_sound`):**
    Under collision-free `BLAKE2b-512` (`HashInjective`), any `F8 40` `InclusionProof` verified
    against the root of a well-formed 512-bit `H-CBPT` trie `n` proves exact membership
    `get n p.key = some p.value`! -/
theorem hcbpt_inclusion_sound (hInj : HashInjective) {n : Node} (hn : WF n)
    {p : InclusionProof} (hver : verifyInclusion (root n) p = true) :
    get n p.key = some p.value := by
  unfold verifyInclusion at hver
  simp only [Bool.and_eq_true] at hver
  obtain ⟨⟨hval, hpre⟩, hcmpB⟩ := hver
  have hcmp : computePath p.steps (leafHash p.key p.value) = root n :=
    (digest64_beq_iff _ _).mp hcmpB
  rcases hn with rfl | hsub
  · cases hs : p.steps with
    | nil =>
      rw [hs] at hcmp
      exact False.elim (emptyHash_ne_leafHash hInj p.key p.value hcmp.symm)
    | cons s rest =>
      rw [hs] at hcmp
      simp only [computePath, root, nodeHash] at hcmp
      cases hw : s.wentRight <;> simp [hw] at hcmp
      · exact False.elim (emptyHash_ne_branchHash hInj s.prefixBits _ s.sibling hcmp.symm)
      · exact False.elim (emptyHash_ne_branchHash hInj s.prefixBits s.sibling _ hcmp.symm)
  · exact hcbpt_inclusion_sound_aux hInj p.steps [] n p.key p.value hsub hval
      (by simpa using hpre) hcmp

private theorem computePath_leaf_ne_nonInc_aux (hInj : HashInjective) :
    ∀ (steps1 steps2 : List ProofStep) (pref : List Bool) (k v : Digest64) (w : NonInclusionWitness),
      validSteps steps1 = true →
      validSteps steps2 = true →
      (pref ++ pathBits steps1).isPrefixOf (keyBits k) = true →
      (match w with
       | .emptyTrie => steps2 = [] ∧ computePath steps1 (leafHash k v) = emptyHash
       | .divergedBranch rem lh rh =>
         (pref ++ pathBits steps2).isPrefixOf (keyBits k) = true ∧
         rem ≠ [] ∧ (pref ++ pathBits steps2).length + rem.length < 512 ∧
         ((pref ++ pathBits steps2) ++ rem).isPrefixOf (keyBits k) = false ∧
         computePath steps1 (leafHash k v) = computePath steps2 (branchHash rem lh rh)
       | .differentLeaf ek ev =>
         (pref ++ pathBits steps2).isPrefixOf (keyBits k) = true ∧
         (pref ++ pathBits steps2).isPrefixOf (keyBits ek) = true ∧
         ek ≠ k ∧
         computePath steps1 (leafHash k v) = computePath steps2 (leafHash ek ev)) →
      False
  | [], [], _, k, v, w, _, _, _, hw => by
    cases w with
    | emptyTrie => exact emptyHash_ne_leafHash hInj k v hw.2.symm
    | divergedBranch rem lh rh =>
      exact leafHash_ne_branchHash hInj k v rem lh rh hw.2.2.2.2
    | differentLeaf ek ev =>
      obtain ⟨_, _, hne, heq⟩ := hw
      exact hne (leafHash_inj hInj heq).1.symm
  | [], s2 :: _, _, k, v, w, _, _, _, hw => by
    cases w with
    | emptyTrie => cases hw.1
    | divergedBranch _ _ _ =>
      have hcmp := hw.2.2.2.2
      simp only [computePath] at hcmp
      cases hwr : s2.wentRight <;> simp [hwr] at hcmp
      · exact leafHash_ne_branchHash hInj k v s2.prefixBits _ s2.sibling hcmp
      · exact leafHash_ne_branchHash hInj k v s2.prefixBits s2.sibling _ hcmp
    | differentLeaf _ _ =>
      have hcmp := hw.2.2.2
      simp only [computePath] at hcmp
      cases hwr : s2.wentRight <;> simp [hwr] at hcmp
      · exact leafHash_ne_branchHash hInj k v s2.prefixBits _ s2.sibling hcmp
      · exact leafHash_ne_branchHash hInj k v s2.prefixBits s2.sibling _ hcmp
  | s1 :: rest1, [], pref, k, v, w, hval1, _, hpre1, hw => by
    simp only [validSteps, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval1
    cases w with
    | emptyTrie =>
      have hcmp := hw.2
      simp only [computePath] at hcmp
      cases hwr : s1.wentRight <;> simp [hwr] at hcmp
      · exact emptyHash_ne_branchHash hInj s1.prefixBits _ s1.sibling hcmp.symm
      · exact emptyHash_ne_branchHash hInj s1.prefixBits s1.sibling _ hcmp.symm
    | differentLeaf ek ev =>
      have hcmp := hw.2.2.2
      simp only [computePath] at hcmp
      cases hwr : s1.wentRight <;> simp [hwr] at hcmp
      · exact leafHash_ne_branchHash hInj ek ev s1.prefixBits _ s1.sibling hcmp.symm
      · exact leafHash_ne_branchHash hInj ek ev s1.prefixBits s1.sibling _ hcmp.symm
    | divergedBranch rem lh rh =>
      obtain ⟨_, _, hlt, hnoPre, hcmp⟩ := hw
      simp only [pathBits, List.append_nil] at hlt hnoPre
      simp only [computePath] at hcmp
      have hs1len : s1.prefixBits.length ≤ 512 := by omega
      have hremlen : rem.length ≤ 512 := by omega
      have hpEq : s1.prefixBits = rem := by
        cases hwr : s1.wentRight <;> simp [hwr] at hcmp
        · exact (branchHash_inj hInj hs1len hremlen hcmp).1
        · exact (branchHash_inj hInj hs1len hremlen hcmp).1
      subst hpEq
      have hgood : (pref ++ s1.prefixBits).isPrefixOf (keyBits k) = true :=
        isPrefixOf_append_left (pref ++ s1.prefixBits) ([s1.wentRight] ++ pathBits rest1) (keyBits k)
          (by simpa [pathBits, List.append_assoc] using hpre1)
      rw [hgood] at hnoPre
      cases hnoPre
  | s1 :: rest1, s2 :: rest2, pref, k, v, w, hval1, hval2, hpre1, hw => by
    simp only [validSteps, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval1 hval2
    obtain ⟨hs1len, hv1⟩ := hval1
    obtain ⟨hs2len, hv2⟩ := hval2
    cases w with
    | emptyTrie => cases hw.1
    | divergedBranch rem lh rh =>
      obtain ⟨hpre2, hremNe, hlt, hnoPre, hcmp⟩ := hw
      simp only [computePath] at hcmp
      have hpEq : s1.prefixBits = s2.prefixBits := by
        cases h1 : s1.wentRight <;> cases h2 : s2.wentRight <;> simp [h1, h2] at hcmp
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
      have hdirEq : s1.wentRight = s2.wentRight := by
        have h1' : ((pref ++ s1.prefixBits) ++ (s1.wentRight :: pathBits rest1)).isPrefixOf (keyBits k) = true := by
          simpa [pathBits, List.append_assoc] using hpre1
        have h2' : ((pref ++ s1.prefixBits) ++ (s2.wentRight :: pathBits rest2)).isPrefixOf (keyBits k) = true := by
          simpa [pathBits, hpEq, List.append_assoc] using hpre2
        obtain ⟨_, he1⟩ := isPrefixOf_elem_at_split (pref ++ s1.prefixBits) s1.wentRight (pathBits rest1) (keyBits k) h1'
        obtain ⟨_, he2⟩ := isPrefixOf_elem_at_split (pref ++ s1.prefixBits) s2.wentRight (pathBits rest2) (keyBits k) h2'
        exact he1.symm.trans he2
      have hrec : computePath rest1 (leafHash k v) = computePath rest2 (branchHash rem lh rh) := by
        cases h1 : s1.wentRight <;> rw [h1] at hdirEq <;> simp [h1, ← hdirEq] at hcmp
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).2.1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).2.2
      exact computePath_leaf_ne_nonInc_aux hInj rest1 rest2
        (pref ++ s1.prefixBits ++ [s1.wentRight]) k v (.divergedBranch rem lh rh)
        hv1 hv2 (by simpa [pathBits, List.append_assoc] using hpre1)
        ⟨by simpa [pathBits, hpEq, hdirEq, List.append_assoc] using hpre2,
         hremNe,
         by simpa [pathBits, hpEq, hdirEq, List.append_assoc] using hlt,
         by simpa [pathBits, hpEq, hdirEq, List.append_assoc] using hnoPre,
         hrec⟩
    | differentLeaf ek ev =>
      obtain ⟨hpre2, hpreEk, hne, hcmp⟩ := hw
      simp only [computePath] at hcmp
      have hpEq : s1.prefixBits = s2.prefixBits := by
        cases h1 : s1.wentRight <;> cases h2 : s2.wentRight <;> simp [h1, h2] at hcmp
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).1
      have hdirEq : s1.wentRight = s2.wentRight := by
        have h1' : ((pref ++ s1.prefixBits) ++ (s1.wentRight :: pathBits rest1)).isPrefixOf (keyBits k) = true := by
          simpa [pathBits, List.append_assoc] using hpre1
        have h2' : ((pref ++ s1.prefixBits) ++ (s2.wentRight :: pathBits rest2)).isPrefixOf (keyBits k) = true := by
          simpa [pathBits, hpEq, List.append_assoc] using hpre2
        obtain ⟨_, he1⟩ := isPrefixOf_elem_at_split (pref ++ s1.prefixBits) s1.wentRight (pathBits rest1) (keyBits k) h1'
        obtain ⟨_, he2⟩ := isPrefixOf_elem_at_split (pref ++ s1.prefixBits) s2.wentRight (pathBits rest2) (keyBits k) h2'
        exact he1.symm.trans he2
      have hrec : computePath rest1 (leafHash k v) = computePath rest2 (leafHash ek ev) := by
        cases h1 : s1.wentRight <;> rw [h1] at hdirEq <;> simp [h1, ← hdirEq] at hcmp
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).2.1
        · exact (branchHash_inj hInj (by omega) (by omega) hcmp).2.2
      exact computePath_leaf_ne_nonInc_aux hInj rest1 rest2
        (pref ++ s1.prefixBits ++ [s1.wentRight]) k v (.differentLeaf ek ev)
        hv1 hv2 (by simpa [pathBits, List.append_assoc] using hpre1)
        ⟨by simpa [pathBits, hpEq, hdirEq, List.append_assoc] using hpre2,
         by simpa [pathBits, hpEq, hdirEq, List.append_assoc] using hpreEk,
         hne, hrec⟩

/-- **Theorem 1b (`hcbpt_non_inclusion_disjoint`):**
    Under collision-free `BLAKE2b-512` (`HashInjective`), no key can simultaneously possess
    both a valid `F8 40` `InclusionProof` and a valid `F8 41` `NonInclusionProof` against the
    same 512-bit `H-CBPT` root! -/
theorem hcbpt_non_inclusion_disjoint (hInj : HashInjective) {r : Digest64}
    {pInc : InclusionProof} {pNon : NonInclusionProof}
    (hInc : verifyInclusion r pInc = true)
    (hNon : verifyNonInclusion r pNon = true) :
    pInc.key ≠ pNon.key := by
  intro hKey
  unfold verifyInclusion at hInc
  simp only [Bool.and_eq_true] at hInc
  obtain ⟨⟨hval1, hpre1⟩, hcmp1B⟩ := hInc
  have hcmp1 : computePath pInc.steps (leafHash pInc.key pInc.value) = r :=
    (digest64_beq_iff _ _).mp hcmp1B
  unfold verifyNonInclusion at hNon
  cases hv2 : validSteps pNon.steps with
  | false => simp [hv2] at hNon
  | true =>
    simp only [hv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hNon
    rw [← hKey] at hNon
    cases hw : pNon.witness with
    | emptyTrie =>
      rw [hw] at hNon
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hNon
      have hrEq : r = emptyHash := (digest64_beq_iff _ _).mp hNon.2
      exact computePath_leaf_ne_nonInc_aux hInj pInc.steps pNon.steps [] pInc.key pInc.value
        .emptyTrie hval1 hv2 (by simpa using hpre1) ⟨hNon.1, hcmp1.trans hrEq⟩
    | divergedBranch rem lh rh =>
      rw [hw] at hNon
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        decide_eq_true_eq] at hNon
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5B⟩ := hNon
      have h5 : computePath pNon.steps (branchHash rem lh rh) = r :=
        (digest64_beq_iff _ _).mp h5B
      exact computePath_leaf_ne_nonInc_aux hInj pInc.steps pNon.steps [] pInc.key pInc.value
        (.divergedBranch rem lh rh) hval1 hv2 (by simpa using hpre1)
        ⟨by simpa using h1, h2, by simpa using h3, by simpa using h4, hcmp1.trans h5.symm⟩
    | differentLeaf ek ev =>
      rw [hw] at hNon
      simp only [Bool.and_eq_true] at hNon
      obtain ⟨⟨⟨h1, h2⟩, h3B⟩, h4B⟩ := hNon
      have h3 : ek ≠ pInc.key := (digest64_bne_iff _ _).mp h3B
      have h4 : computePath pNon.steps (leafHash ek ev) = r :=
        (digest64_beq_iff _ _).mp h4B
      exact computePath_leaf_ne_nonInc_aux hInj pInc.steps pNon.steps [] pInc.key pInc.value
        (.differentLeaf ek ev) hval1 hv2 (by simpa using hpre1)
        ⟨by simpa using h1, by simpa using h2, h3, hcmp1.trans h4.symm⟩

/-- Eager-pruning canonicality on 512-bit `H-CBPT`: inserting then deleting a sole key returns
    exact `.empty` with `root = emptyHash` (history-independent!). -/
theorem hcbpt_delete_singleton_empty (k v : Digest64) :
    Ix.Crypto.Hcbpt512.delete (Ix.Crypto.Hcbpt512.insert Ix.Crypto.Hcbpt512.empty k v) k =
      Ix.Crypto.Hcbpt512.empty ∧
    Ix.Crypto.Hcbpt512.root (Ix.Crypto.Hcbpt512.delete
      (Ix.Crypto.Hcbpt512.insert Ix.Crypto.Hcbpt512.empty k v) k) =
      Ix.Crypto.Hcbpt512.emptyHash := by
  simp [Ix.Crypto.Hcbpt512.insert, Ix.Crypto.Hcbpt512.insertSub, Ix.Crypto.Hcbpt512.delete,
    Ix.Crypto.Hcbpt512.deleteAt, Ix.Crypto.Hcbpt512.empty, Ix.Crypto.Hcbpt512.root,
    Ix.Crypto.Hcbpt512.nodeHash, digest64_beq_self]

/-- **Theorem 1c (`ofLeanName_bijective_and_rejects_overflow`, `P1-7`):**
    1. `NsName.ofLeanName` rejects ANY `Lean.Name.num` component `k ≥ 2^64` fail-closed.
    2. Whenever `NsName.ofLeanName ln = .ok ns`, `ns.toLeanName = ln` (exact left-inverse / bijective!). -/
theorem ofLeanName_bijective_and_rejects_overflow :
    (∀ pre k, k ≥ UInt64.size → (NsName.ofLeanName (.num pre k)).isOk = false) ∧
    (∀ ln ns, NsName.ofLeanName ln = .ok ns → ns.toLeanName = ln) := by
  refine ⟨?_, ?_⟩
  · intro pre k hk
    unfold NsName.ofLeanName
    simp [hk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, Except.isOk, Except.toBool]
  · intro ln
    induction ln with
    | anonymous =>
      intro ns h
      unfold NsName.ofLeanName at h
      cases h; rfl
    | str pre s ih =>
      intro ns h
      unfold NsName.ofLeanName at h
      cases hp : NsName.ofLeanName pre with
      | error _ => rw [hp] at h; cases h
      | ok p =>
        rw [hp] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        unfold NsName.toLeanName NsName.str NsName.push
        rw [List.foldl_append]
        simpa [NsName.toLeanName] using congrArg (fun x => Lean.Name.str x s) (ih p hp)
    | num pre k ih =>
      intro ns h
      unfold NsName.ofLeanName at h
      by_cases hk : k ≥ UInt64.size
      · simp [hk, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [hk, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
        cases hp : NsName.ofLeanName pre with
        | error _ => rw [hp] at h; cases h
        | ok p =>
          rw [hp] at h
          simp only [Except.ok.injEq] at h
          subst h
          have hkLt : k < UInt64.size := by omega
          have hToNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hkLt]
          unfold NsName.toLeanName NsName.num NsName.push
          rw [List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, hToNat]
          exact congrArg (fun x => Lean.Name.num x k) (ih p hp)

/-! ## 2. `.governanceClawback` & `.irrevocable` Theorems -/

/-- **Theorem 2a (`governanceClawback_blocks_unilateral_and_early_overwrite`):**
    On any `.governanceClawback timelockEpochs` delegation:
    1. Any unilateral / hot-sequencer overwrite (`isClawbackExec = false`) is unconditionally rejected.
    2. Any governance claw-back execution attempted before `max (noticeEpoch + timelockEpochs) executeAfterEpoch`
       elapses (exact unbounded `Nat`, immune to `UInt64` wraparound!) is unconditionally rejected.
    3. Any claw-back where `governanceQuorumAid` collides with the hot operational `activeKeyAddr`
       is unconditionally rejected. -/
theorem governanceClawback_blocks_unilateral_and_early_overwrite
    (parentAuth : IxNSAuthClaim) (existing : IxNSDelegationClaim) (timelockEpochs : UInt64)
    (hMode : existing.covenant.governanceMode = .governanceClawback timelockEpochs)
    (currentEpoch newPolicySeq : UInt64) (qsig? : Option PqSignature) (verifyPq : PqSigVerifier) :
    (validateParentMutationOfChild parentAuth existing currentEpoch newPolicySeq false qsig? verifyPq).isOk = false ∧
    (∀ notice, existing.pendingClawback = some notice →
      currentEpoch.toNat < max (notice.noticeEpoch.toNat + timelockEpochs.toNat) notice.executeAfterEpoch.toNat →
      (validateParentMutationOfChild parentAuth existing currentEpoch newPolicySeq true qsig? verifyPq).isOk = false) ∧
    (parentAuth.governanceQuorumAid = some parentAuth.activeKeyAddr →
      (validateParentMutationOfChild parentAuth existing currentEpoch newPolicySeq true qsig? verifyPq).isOk = false) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold validateParentMutationOfChild
    split
    · rfl
    · rw [hMode]; rfl
  · intro notice hNotice hEarly
    unfold validateParentMutationOfChild
    split
    · rfl
    · rw [hMode]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotice]
      cases hGov : parentAuth.governanceQuorumAid with
      | none => rfl
      | some govAid =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · rfl
  · intro hSameKey
    unfold validateParentMutationOfChild
    split
    · rfl
    · rw [hMode]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases existing.pendingClawback with
      | none => rfl
      | some notice =>
        rw [hSameKey]
        dsimp only
        split
        · rfl
        · simp [addr_beq_self, Except.isOk, Except.toBool]

/-- **Theorem 2b (`irrevocable_blocks_ancestor_overwrite`):**
    On any `.irrevocable` alternate-root delegation, NO ancestor mutation (unilateral OR
    claw-back, at ANY epoch, with ANY policySeq or signature) can EVER succeed! -/
theorem irrevocable_blocks_ancestor_overwrite
    (parentAuth : IxNSAuthClaim) (existing : IxNSDelegationClaim)
    (hMode : existing.covenant.governanceMode = .irrevocable)
    (currentEpoch newPolicySeq : UInt64) (isClawbackExec : Bool)
    (qsig? : Option PqSignature) (verifyPq : PqSigVerifier) :
    (validateParentMutationOfChild parentAuth existing currentEpoch newPolicySeq
      isClawbackExec qsig? verifyPq).isOk = false := by
  unfold validateParentMutationOfChild
  split
  · rfl
  · rw [hMode]; rfl

private theorem nsName_bne_of_ne {a b : NsName} (h : a ≠ b) : (a != b) = true := by
  simp only [bne, Bool.not_eq_true']
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h ((nsName_beq_iff a b).mp hb))

private theorem checkProtectedStrictAncestorDelegation_err_of_mem
    (st : ZoneState) (target : NsName) (d : IxNSDelegationClaim)
    (hMem : d ∈ st.delegations)
    (hPre : d.prefix_.isPrefixOf target = true)
    (hStrict : d.prefix_ ≠ target)
    (hOther : d.delegateAid ≠ st.auth.aid)
    (hProt : d.covenant.governanceMode.isProtected = true) :
    ∃ err, checkProtectedStrictAncestorDelegation st target = .error err := by
  have hCov : d ∈ st.coveringDelegations target :=
    List.mem_filter.mpr ⟨hMem, hPre⟩
  let pred : IxNSDelegationClaim → Bool := fun x =>
    x.prefix_ != target && x.delegateAid != st.auth.aid && x.covenant.governanceMode.isProtected
  have hPredD : pred d = true := by
    simp only [pred, Bool.and_eq_true]
    exact ⟨⟨nsName_bne_of_ne hStrict, addr_bne_of_ne hOther⟩, hProt⟩
  unfold checkProtectedStrictAncestorDelegation
  cases hf : (st.coveringDelegations target).find? pred with
  | none =>
    have hNone := List.find?_eq_none.mp hf d hCov
    exact False.elim (hNone hPredD)
  | some existing =>
    have hEx : pred existing = true := List.find?_some hf
    simp only [pred, Bool.and_eq_true] at hEx
    dsimp only
    cases hgm : existing.covenant.governanceMode with
    | irrevocable => exact ⟨.irrevocableOverwriteBlocked existing.prefix_, rfl⟩
    | governanceClawback _ => exact ⟨.unilateralClawbackBlocked existing.prefix_, rfl⟩
    | parentRevocable => rw [hgm] at hEx; cases hEx.2

private theorem applySingleOp_setDelegation_err_of_protected_ancestor
    (st : ZoneState) (effectiveEpoch : UInt64)
    (allowedPrefix : NsName) (isRootSigner : Bool)
    (verifyPq : PqSigVerifier) (verifyClaimKind : ClaimKindVerifier)
    (claim : IxNSDelegationClaim) (err : AuthError)
    (hChk : checkProtectedStrictAncestorDelegation st claim.prefix_ = .error err) :
    ∃ err', applySingleOp st effectiveEpoch allowedPrefix isRootSigner verifyPq verifyClaimKind
      (.setDelegation claim) = .error err' := by
  unfold applySingleOp
  dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure,
    opTargetPrefix]
  cases (!allowedPrefix.isPrefixOf claim.prefix_) with
  | true => exact ⟨_, rfl⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases (!isRootSigner) with
    | true => exact ⟨_, rfl⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases claim.prefix_.isAnonymous with
      | true => exact ⟨_, rfl⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases (claim.parentAid != st.auth.aid) with
        | true => exact ⟨_, rfl⟩
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases (claim.covenant.governanceMode.isProtected && claim.covenant.allowLocalTombstone) with
          | true => exact ⟨_, rfl⟩
          | false =>
            rw [ite_eq_right Bool.false_ne_true]
            cases hvu : claim.validUntil with
            | none =>
              dsimp only
              cases (!st.isLocalOverlay && claim.prefix_.isLocalIn) with
              | true => exact ⟨_, rfl⟩
              | false =>
                rw [ite_eq_right Bool.false_ne_true]
                rw [hChk]; exact ⟨err, rfl⟩
            | some vu =>
              dsimp only
              by_cases hlt : vu < claim.validFrom
              · rw [ite_eq_left hlt]; exact ⟨_, rfl⟩
              · rw [ite_eq_right hlt]
                cases (!st.isLocalOverlay && claim.prefix_.isLocalIn) with
                | true => exact ⟨_, rfl⟩
                | false =>
                  rw [ite_eq_right Bool.false_ne_true]
                  rw [hChk]; exact ⟨err, rfl⟩

/-- **Theorem 2c (`setDelegation_cannot_shadow_protected_zone`, `P1-1`):**
    If a zone state `st` contains ANY strict ancestor delegation `d ∈ st.delegations`
    (`d.prefix_.isPrefixOf claim.prefix_ = true`, `d.prefix_ ≠ claim.prefix_`) owned by
    another zone (`d.delegateAid ≠ st.auth.aid`) with protected governance mode
    (`.irrevocable` or `.governanceClawback _`), then:
    1. `checkProtectedStrictAncestorDelegation st claim.prefix_` fails closed (`isOk = false`).
    2. `applySingleOp` rejects `.setDelegation claim` unconditionally (`isOk = false`).
    3. End-to-end `applyUpdateEnvelope` rejects ANY envelope whose leading operation is
       `.setDelegation claim` — at ANY epoch, with ANY signer or key! -/
theorem setDelegation_cannot_shadow_protected_zone
    (st : ZoneState) (claim : IxNSDelegationClaim) (d : IxNSDelegationClaim)
    (hMem : d ∈ st.delegations)
    (hPre : d.prefix_.isPrefixOf claim.prefix_ = true)
    (hStrict : d.prefix_ ≠ claim.prefix_)
    (hOther : d.delegateAid ≠ st.auth.aid)
    (hProt : d.covenant.governanceMode.isProtected = true) :
    (checkProtectedStrictAncestorDelegation st claim.prefix_).isOk = false ∧
    (∀ (effectiveEpoch : UInt64) (allowedPrefix : NsName) (isRootSigner : Bool)
       (v : PqSigVerifier) (vc : ClaimKindVerifier),
      (applySingleOp st effectiveEpoch allowedPrefix isRootSigner v vc (.setDelegation claim)).isOk = false) ∧
    (∀ (env : IxNSUpdateEnvelope) (rest : List IxNSUpdateOp) (currentEpoch : UInt64)
       (v : PqSigVerifier) (vc : ClaimKindVerifier) (hist : Bool)
       (skew : UInt64) (zDel? : Option IxNSDelegationClaim),
      env.ops = (.setDelegation claim) :: rest →
      (applyUpdateEnvelope st env currentEpoch v vc hist skew zDel?).isOk = false) := by
  obtain ⟨err, hChk⟩ :=
    checkProtectedStrictAncestorDelegation_err_of_mem st claim.prefix_ d hMem hPre hStrict hOther hProt
  refine ⟨by rw [hChk]; rfl, ?_, ?_⟩
  · intro effectiveEpoch allowedPrefix isRootSigner v vc
    obtain ⟨err', hSingle⟩ :=
      applySingleOp_setDelegation_err_of_protected_ancestor st effectiveEpoch allowedPrefix
        isRootSigner v vc claim err hChk
    rw [hSingle]; rfl
  · intro env rest currentEpoch v vc hist skew zDel? hOps
    have hLoop : ∀ (eff : UInt64) (ap : NsName) (isR : Bool),
        (Except.bind
          (forIn ((.setDelegation claim) :: rest) st fun op r =>
            do
              if let some deleg := zDel? then
                validateDelegationWrite deleg (opTargetPrefix op) eff
                if let .rename _ newNm := op then
                  validateDelegationWrite deleg newNm eff
              let curSt ← applySingleOp r eff ap isR v vc op
              pure (ForInStep.yield curSt))
          (fun curSt => pure {
            curSt with
            epochSeq := curSt.epochSeq + 1
            auth := { curSt.auth with policySeq := max curSt.auth.policySeq env.policySeq }
          })).isOk = false := by
      intro eff ap isR
      obtain ⟨err', hSingle⟩ :=
        applySingleOp_setDelegation_err_of_protected_ancestor st eff ap isR v vc claim err hChk
      cases zDel? with
      | none =>
        dsimp only [forIn, forIn', List.forIn', List.forIn'.loop, bind, Except.bind, pure, Except.pure]
        rw [hSingle]; rfl
      | some deleg =>
        cases hvd : validateDelegationWrite deleg claim.prefix_ eff with
        | error e =>
          dsimp only [forIn, forIn', List.forIn', List.forIn'.loop, bind, Except.bind, pure, Except.pure, opTargetPrefix]
          rw [hvd]; rfl
        | ok _ =>
          dsimp only [forIn, forIn', List.forIn', List.forIn'.loop, bind, Except.bind, pure, Except.pure, opTargetPrefix]
          rw [hvd]
          dsimp only [bind, Except.bind, pure, Except.pure]
          rw [hSingle]; rfl
    unfold applyUpdateEnvelope
    dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    cases (env.zoneAid != st.auth.aid) with
    | true => rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases (env.expectedEpochSeq != st.epochSeq) with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases (st.epochSeq == AUTH_UINT64_MAX) with
        | true => rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases validatePolicySeq st.auth.policySeq env.policySeq with
          | error _ => rfl
          | ok _ =>
            dsimp only
            by_cases h4 : env.citedEpoch > currentEpoch
            · rw [ite_eq_left h4]; rfl
            · rw [ite_eq_right h4]
              by_cases h5 : (!hist && decide (currentEpoch.toNat - env.citedEpoch.toNat > skew.toNat)) = true
              · rw [ite_eq_left h5]; rfl
              · rw [ite_eq_right h5]
                cases env.signingDigest with
                | error _ => rfl
                | ok envDig =>
                  dsimp only
                  cases env.signerCertAddr? with
                  | none =>
                    dsimp only
                    cases (env.sig.signerKeyAddr != st.auth.activeKeyAddr) with
                    | true => rfl
                    | false =>
                      rw [ite_eq_right Bool.false_ne_true]
                      cases (env.sig.alg != st.auth.activeSigAlg) with
                      | true => rfl
                      | false =>
                        rw [ite_eq_right Bool.false_ne_true]
                        cases (!v env.sig.alg st.auth.activeKeyAddr envDig env.sig.sigBytes) with
                        | true => rfl
                        | false =>
                          rw [ite_eq_right Bool.false_ne_true]
                          rw [hOps]
                          exact hLoop _ NsName.anonymous true
                  | some certAddr =>
                    dsimp only
                    cases st.findDeviceCert? certAddr with
                    | none => rfl
                    | some cert =>
                      dsimp only
                      cases (env.sig.signerKeyAddr != cert.deviceKeyAddr) with
                      | true => rfl
                      | false =>
                        rw [ite_eq_right Bool.false_ne_true]
                        cases (env.sig.alg != cert.deviceSigAlg) with
                        | true => rfl
                        | false =>
                          rw [ite_eq_right Bool.false_ne_true]
                          cases (env.subspaceId != cert.subspaceId) with
                          | true => rfl
                          | false =>
                            rw [ite_eq_right Bool.false_ne_true]
                            cases verifyDeviceCertAtEpoch st.auth st.drl cert
                              (if hist then env.citedEpoch else currentEpoch) cert.allowedPrefix v hist with
                            | error _ => rfl
                            | ok _ =>
                              dsimp only
                              cases (!v env.sig.alg cert.deviceKeyAddr envDig env.sig.sigBytes) with
                              | true => rfl
                              | false =>
                                rw [ite_eq_right Bool.false_ne_true]
                                rw [hOps]
                                exact hLoop _ cert.allowedPrefix false

/-! ## 3. KERI Pre-Rotation, Strictly Monotonic `policySeq`, & End-to-End `applyUpdateEnvelope` (`P0-2`, `P2-6`) -/

/-- **Theorem 3a (`prerotation_blocks_hijack`):**
    KERI pre-rotation unconditionally rejects key rotation when:
    1. `auth.nextKeyDigest = some expected` and `Address.b2m16Pure newKeyBytes ≠ expected`, OR
    2. `auth.nextKeyDigest = none` (unprecommitted rotation refused). -/
theorem prerotation_blocks_hijack
    (auth : IxNSAuthClaim) (newKeyBytes : ByteArray) (newSigAlg : SigAlg)
    (newNextKeyDigest : Option Address) (newPolicySeq : UInt64)
    (newKeyPoPSig : PqSignature) (verifyPq : PqSigVerifier) :
    (∀ expected, auth.nextKeyDigest = some expected →
      Address.b2m16Pure newKeyBytes ≠ expected →
      (validateKeyRotation auth newKeyBytes newSigAlg newNextKeyDigest newPolicySeq newKeyPoPSig verifyPq).isOk = false) ∧
    (auth.nextKeyDigest = none →
      (validateKeyRotation auth newKeyBytes newSigAlg newNextKeyDigest newPolicySeq newKeyPoPSig verifyPq).isOk = false) := by
  refine ⟨?_, ?_⟩
  · intro expected hDig hNe
    unfold validateKeyRotation
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [hDig]
          have hbne : (Address.b2m16Pure newKeyBytes != expected) = true := addr_bne_of_ne hNe
          simp [hbne, Except.isOk, Except.toBool]
  · intro hNone
    unfold validateKeyRotation
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [hNone]; rfl

/-- **Theorem 3b (`policySeq_monotonic_blocks_rollback`):**
    Any policy update or envelope carrying `proposed ≤ current` (`CVE-2026-44544`) is
    unconditionally rejected by `validatePolicySeq` and `applyUpdateEnvelope`! -/
theorem policySeq_monotonic_blocks_rollback
    (current proposed : UInt64) (hle : proposed ≤ current) :
    validatePolicySeq current proposed = .error (.policySeqRollback current proposed) ∧
    (∀ (st : ZoneState) (env : IxNSUpdateEnvelope) (currentEpoch : UInt64)
       (v : PqSigVerifier) (vc : ClaimKindVerifier) (hist : Bool)
       (skew : UInt64) (zDel? : Option IxNSDelegationClaim),
      st.auth.policySeq = current → env.policySeq = proposed →
      (applyUpdateEnvelope st env currentEpoch v vc hist skew zDel?).isOk = false) := by
  have hnotgt : ¬ (proposed > current) := by
    intro hgt
    have := UInt64.lt_iff_toNat_lt.mp hgt
    have := UInt64.le_iff_toNat_le.mp hle
    omega
  have hvp : validatePolicySeq current proposed = .error (.policySeqRollback current proposed) := by
    unfold validatePolicySeq; simp [hnotgt]
  refine ⟨hvp, ?_⟩
  intro st env currentEpoch v vc hist skew zDel? hCur hProp
  unfold applyUpdateEnvelope
  dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  cases (env.zoneAid != st.auth.aid) with
  | true => rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases (env.expectedEpochSeq != st.epochSeq) with
    | true => rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases (st.epochSeq == AUTH_UINT64_MAX) with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        rw [hCur, hProp, hvp]; rfl

/-- **Theorem 3c (`applyUpdateEnvelope_enforces_currentEpoch_and_drl`, `P0-2` + `P2-6`):**
    End-to-end soundness over `applyUpdateEnvelope` with trusted `currentEpoch`:
    1. Any envelope with `env.citedEpoch > currentEpoch` is unconditionally rejected.
    2. On live transitions (`isHistoricalReplay = false`), ANY `EA 00` `DeviceCertV1` that is
       expired at `currentEpoch` (`currentEpoch > cert.validUntil`) OR revoked in `st.drl` at
       `currentEpoch` (`drl.revokedAt? cert.deviceKeyAddr = some revAt`, `currentEpoch ≥ revAt`)
       is unconditionally rejected — **regardless of attacker-chosen `env.citedEpoch` or `maxCitedEpochSkew`!**
    3. Backdated `.governanceClawback` notices (`notice.noticeEpoch < currentEpoch`) are
       unconditionally rejected by `validateInitiateClawback`! -/
theorem applyUpdateEnvelope_enforces_currentEpoch_and_drl :
    (∀ (st : ZoneState) (env : IxNSUpdateEnvelope) (currentEpoch : UInt64)
       (v : PqSigVerifier) (vc : ClaimKindVerifier) (hist : Bool)
       (skew : UInt64) (zDel? : Option IxNSDelegationClaim),
      env.citedEpoch > currentEpoch →
      (applyUpdateEnvelope st env currentEpoch v vc hist skew zDel?).isOk = false) ∧
    (∀ (st : ZoneState) (env : IxNSUpdateEnvelope) (currentEpoch : UInt64)
       (v : PqSigVerifier) (vc : ClaimKindVerifier) (skew : UInt64)
       (zDel? : Option IxNSDelegationClaim) (certAddr : Address) (cert : DeviceCertV1),
      env.signerCertAddr? = some certAddr →
      st.findDeviceCert? certAddr = some cert →
      (currentEpoch > cert.validUntil ∨
        (∃ drl revAt, st.drl = some drl ∧ drl.revokedAt? cert.deviceKeyAddr = some revAt ∧ currentEpoch ≥ revAt)) →
      (applyUpdateEnvelope st env currentEpoch v vc false skew zDel?).isOk = false) ∧
    (∀ (parentAuth : IxNSAuthClaim) (existing : IxNSDelegationClaim) (currentEpoch : UInt64)
       (notice : PendingClawback) (v : PqSigVerifier),
      notice.noticeEpoch < currentEpoch →
      (validateInitiateClawback parentAuth existing currentEpoch notice v).isOk = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st env currentEpoch v vc hist skew zDel? hGt
    unfold applyUpdateEnvelope
    dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    cases (env.zoneAid != st.auth.aid) with
    | true => rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases (env.expectedEpochSeq != st.epochSeq) with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases (st.epochSeq == AUTH_UINT64_MAX) with
        | true => rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases validatePolicySeq st.auth.policySeq env.policySeq with
          | error _ => rfl
          | ok _ =>
            dsimp only
            rw [ite_eq_left hGt]; rfl
  · intro st env currentEpoch v vc skew zDel? certAddr cert hCertAddr hFind hBad
    have hVcert : (verifyDeviceCertAtEpoch st.auth st.drl cert currentEpoch cert.allowedPrefix v false).isOk = false := by
      unfold verifyDeviceCertAtEpoch
      cases (cert.ownerAid != st.auth.aid) with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases (!cert.ownerSig.alg.isSovereignHashOnly) with
        | true => rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases (cert.ownerSig.signerKeyAddr != st.auth.activeKeyAddr) with
          | true => rfl
          | false =>
            rw [ite_eq_right Bool.false_ne_true]
            cases cert.signingDigest with
            | error _ => rfl
            | ok certDig =>
              dsimp only
              cases (!v cert.ownerSig.alg st.auth.activeKeyAddr certDig cert.ownerSig.sigBytes) with
              | true => rfl
              | false =>
                rw [ite_eq_right Bool.false_ne_true]
                by_cases h6 : currentEpoch < cert.issuedAtEpoch
                · rw [ite_eq_left h6]; rfl
                · rw [ite_eq_right h6]
                  by_cases h7 : currentEpoch > cert.validUntil
                  · rw [ite_eq_left h7]; rfl
                  · rw [ite_eq_right h7]
                    cases (!cert.allowedPrefix.isPrefixOf cert.allowedPrefix) with
                    | true => rfl
                    | false =>
                      rw [ite_eq_right Bool.false_ne_true]
                      by_cases h9 : (!false && decide (cert.minRevocationEpoch < st.auth.deviceRevocationEpoch)) = true
                      · rw [ite_eq_left h9]; rfl
                      · rw [ite_eq_right h9]
                        rcases hBad with hExp | ⟨drl, revAt, hDrl, hRev, hGe⟩
                        · exact False.elim (h7 hExp)
                        · rw [hDrl]
                          dsimp only
                          cases (drl.ownerAid != st.auth.aid) with
                          | true => rfl
                          | false =>
                            rw [ite_eq_right Bool.false_ne_true]
                            cases (!drl.ownerSig.alg.isSovereignHashOnly ||
                                   drl.ownerSig.signerKeyAddr != st.auth.activeKeyAddr) with
                            | true => rfl
                            | false =>
                              rw [ite_eq_right Bool.false_ne_true]
                              cases drl.signingDigest with
                              | error _ => rfl
                              | ok drlDig =>
                                dsimp only
                                cases (!v drl.ownerSig.alg st.auth.activeKeyAddr drlDig drl.ownerSig.sigBytes) with
                                | true => rfl
                                | false =>
                                  rw [ite_eq_right Bool.false_ne_true]
                                  rw [hRev]
                                  dsimp only
                                  rw [ite_eq_left hGe]; rfl
    have hVcertErr : ∃ e, verifyDeviceCertAtEpoch st.auth st.drl cert currentEpoch cert.allowedPrefix v false = .error e := by
      cases hvc : verifyDeviceCertAtEpoch st.auth st.drl cert currentEpoch cert.allowedPrefix v false with
      | error e => exact ⟨e, rfl⟩
      | ok _ => rw [hvc] at hVcert; cases hVcert
    obtain ⟨errV, hErrV⟩ := hVcertErr
    unfold applyUpdateEnvelope
    dsimp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    cases (env.zoneAid != st.auth.aid) with
    | true => rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      cases (env.expectedEpochSeq != st.epochSeq) with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases (st.epochSeq == AUTH_UINT64_MAX) with
        | true => rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases validatePolicySeq st.auth.policySeq env.policySeq with
          | error _ => rfl
          | ok _ =>
            dsimp only
            by_cases h4 : env.citedEpoch > currentEpoch
            · rw [ite_eq_left h4]; rfl
            · rw [ite_eq_right h4]
              by_cases h5 : (!false && decide (currentEpoch.toNat - env.citedEpoch.toNat > skew.toNat)) = true
              · rw [ite_eq_left h5]; rfl
              · rw [ite_eq_right h5]
                cases env.signingDigest with
                | error _ => rfl
                | ok _ =>
                  dsimp only
                  rw [hCertAddr]
                  dsimp only
                  rw [hFind]
                  dsimp only
                  cases (env.sig.signerKeyAddr != cert.deviceKeyAddr) with
                  | true => rfl
                  | false =>
                    rw [ite_eq_right Bool.false_ne_true]
                    cases (env.sig.alg != cert.deviceSigAlg) with
                    | true => rfl
                    | false =>
                      rw [ite_eq_right Bool.false_ne_true]
                      cases (env.subspaceId != cert.subspaceId) with
                      | true => rfl
                      | false =>
                        rw [ite_eq_right Bool.false_ne_true]
                        rw [ite_eq_right Bool.false_ne_true]
                        rw [hErrV]; rfl
  · intro parentAuth existing currentEpoch notice v hBack
    unfold validateInitiateClawback
    cases hMode : existing.covenant.governanceMode with
    | irrevocable => rfl
    | parentRevocable => rfl
    | governanceClawback tl =>
      dsimp only
      cases existing.pendingClawback.isSome with
      | true => rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        rw [ite_eq_left hBack]; rfl

/-! ## 4. Prefix Confinement & Monotonic `SubtreePredicate` Theorems -/

/-- **Theorem 4a (`delegation_prefix_confined`):**
    Any delegated writer targeting a `Lean.Name` outside its `E8 21` `deleg.prefix_` is
    unconditionally rejected with `AuthError.prefixOutOfScope`! -/
theorem delegation_prefix_confined
    (deleg : IxNSDelegationClaim) (target : NsName) (citedEpoch : UInt64)
    (hOut : deleg.prefix_.isPrefixOf target = false) :
    validateDelegationWrite deleg target citedEpoch = .error (.prefixOutOfScope deleg.prefix_ target) := by
  unfold validateDelegationWrite
  simp [hOut]

/-- **Theorem 4b (`subtreePredicate_monotonic`):**
    1. If `parent.subsumes child = true`, EVERY claim satisfying `child` MUST also satisfy `parent`
       (sub-delegations can only strengthen, never weaken, ancestor registrar predicates!).
    2. Under `.mathlib.*`'s `requireCheck (zeroSorry := true) (uncond := true) .qrom128HashOnly`,
       ANY `sorry`-tainted theorem (`zeroSorry = false`) is unconditionally rejected! -/
theorem subtreePredicate_monotonic :
    (∀ parent child claim,
      SubtreePredicate.subsumes parent child = true →
      SubtreePredicate.satisfiedBy child claim = true →
      SubtreePredicate.satisfiedBy parent claim = true) ∧
    (∀ unc sec,
      (SubtreePredicate.requireCheck true true .qrom128HashOnly).satisfiedBy
        (.checkClaim false unc sec) = false) := by
  refine ⟨?_, ?_⟩
  · intro parent child claim hSub hSat
    cases parent with
    | any => rfl
    | requireCheck pZs pUnc pSec =>
      cases child with
      | requireCheck cZs cUnc cSec =>
        cases claim with
        | checkClaim zs unc sec =>
          simp only [SubtreePredicate.subsumes, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_true', decide_eq_true_eq] at hSub
          simp only [SubtreePredicate.satisfiedBy, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_true', decide_eq_true_eq] at hSat ⊢
          obtain ⟨⟨hZsSub, hUncSub⟩, hSecSub⟩ := hSub
          obtain ⟨⟨⟨hZsSat, hUncSat⟩, hSecSat⟩, hProd⟩ := hSat
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hProd⟩
          · rcases hZsSub with h | h
            · exact Or.inl h
            · rcases hZsSat with h' | h'
              · rw [h] at h'; cases h'
              · exact Or.inr h'
          · rcases hUncSub with h | h
            · exact Or.inl h
            · rcases hUncSat with h' | h'
              · rw [h] at h'; cases h'
              · exact Or.inr h'
          · omega
        | _ => simp [SubtreePredicate.satisfiedBy] at hSat
      | _ => simp [SubtreePredicate.subsumes] at hSub
    | requireEval pD =>
      cases pD with
      | none =>
        cases child with
        | requireEval cD =>
          cases claim with
          | evalClaim _ => rfl
          | _ => cases cD <;> simp [SubtreePredicate.satisfiedBy] at hSat
        | _ => simp [SubtreePredicate.subsumes] at hSub
      | some d1 =>
        cases child with
        | requireEval cD =>
          cases cD with
          | none => simp [SubtreePredicate.subsumes] at hSub
          | some d2 =>
            simp only [SubtreePredicate.subsumes] at hSub
            have heq : d1 = d2 := (addr_beq_iff d1 d2).mp hSub
            subst heq
            exact hSat
        | _ => simp [SubtreePredicate.subsumes] at hSub
    | requireCompile pS =>
      cases child with
      | requireCompile cS =>
        cases claim with
        | compileClaim vs =>
          cases pS <;> cases cS <;> cases vs <;>
            simp_all [SubtreePredicate.subsumes, SubtreePredicate.satisfiedBy]
        | _ => simp [SubtreePredicate.satisfiedBy] at hSat
      | _ => simp [SubtreePredicate.subsumes] at hSub
    | requireAuthorityOnly =>
      cases child with
      | requireAuthorityOnly => exact hSat
      | _ => simp [SubtreePredicate.subsumes] at hSub
    | requireCustom a1 =>
      cases child with
      | requireCustom a2 =>
        simp only [SubtreePredicate.subsumes] at hSub
        have heq : a1 = a2 := (addr_beq_iff a1 a2).mp hSub
        subst heq
        exact hSat
      | _ => simp [SubtreePredicate.subsumes] at hSub
  · intro unc sec
    rfl

/-! ## 5. Stage-0b Blind Notary Anti-Rollback, Pinned-Notary HWM & Equivocation Detection (`P1-3`, `P2-6`) -/

/-- **Theorem 5a (`notary_rejects_rollback_and_detects_equivocation`):**
    1. Authenticated blind `ixde-notary` refuses any checkpoint with `proposed.epochSeq ≤ latest.latestEpochSeq`,
       leaving its state unchanged and returning `.conflict409 latest.latestCheckpoint`!
    2. Client HWM rejects any valid checkpoint from the pinned notary with `cp.epochSeq < prev.seenEpoch`
       as `.rejectedRollback`!
    3. If the pinned notary signs two checkpoints at the exact same `(zoneAid, epochSeq)` with
       distinct `stateRoot`s, client HWM emits `.equivocationDetected fp` with `fp.verify verifyPq = true`! -/
theorem notary_rejects_rollback_and_detects_equivocation :
    (∀ (st : NotaryState) (proposed : EpochCheckpointV1) (verifyZone : PqSigVerifier)
       (signFn : NotarySigner) (latest : NotaryRow) (propDig : Address) (allowGen : Bool),
      st.hasValidNotaryIdentity = true →
      (proposed.version = 0x0006 ∨ proposed.version = 0x0100) →
      st.verifyZoneSubmissionAuth proposed verifyZone = .ok () →
      proposed.signingDigest = .ok propDig →
      st.findRow? proposed.zoneAid = some latest →
      proposed.epochSeq ≤ latest.latestEpochSeq →
      ∃ reason, st.submitCheckpoint proposed verifyZone signFn allowGen =
        (st, .conflict409 latest.latestCheckpoint reason)) ∧
    (∀ (tbl : ClientHwmTable) (cp : EpochCheckpointV1) (verifyPq : PqSigVerifier)
       (notaryAid cpAddr : Address) (prev : ClientHwmEntry),
      EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp = some notaryAid →
      cp.address = .ok cpAddr →
      tbl.find? cp.zoneAid = some prev →
      notaryAid = prev.notaryAid →
      cp.epochSeq < prev.seenEpoch →
      tbl.checkAndAdvance cp verifyPq = .rejectedRollback prev.seenEpoch cp.epochSeq) ∧
    (∀ (tbl : ClientHwmTable) (cp : EpochCheckpointV1) (verifyPq : PqSigVerifier)
       (notaryAid cpAddr : Address) (prev : ClientHwmEntry),
      EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp = some notaryAid →
      EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq prev.checkpoint = some notaryAid →
      cp.address = .ok cpAddr →
      tbl.find? cp.zoneAid = some prev →
      notaryAid = prev.notaryAid →
      prev.checkpoint.zoneAid = cp.zoneAid →
      prev.checkpoint.epochSeq = prev.seenEpoch →
      cp.epochSeq = prev.seenEpoch →
      cp.stateRoot ≠ prev.checkpoint.stateRoot →
      tbl.checkAndAdvance cp verifyPq = .equivocationDetected { cp1 := prev.checkpoint, cp2 := cp } ∧
      ({ cp1 := prev.checkpoint, cp2 := cp } : EquivocationFraudProof).verify verifyPq = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st proposed verifyZone signFn latest propDig allowGen hId hVer hAuth hDig hRow hLe
    unfold NotaryState.submitCheckpoint
    rcases hVer with hv | hv <;> simp [hId, hv, hAuth, hDig, hRow, hLe]
  · intro tbl cp verifyPq notaryAid cpAddr prev hSig hAddr hPrev hSameN hLt
    unfold ClientHwmTable.checkAndAdvance ClientHwmTable.checkAndAdvanceBody
    simp [hSig, hAddr, hPrev, hSameN, addr_bne_self, hLt]
  · intro tbl cp verifyPq notaryAid cpAddr prev hSig1 hSigPrev hAddr hPrev hSameN hZone hPrevEp hEqEp hDiffRoot
    have hNeRoot : (cp.stateRoot == prev.checkpoint.stateRoot) = false :=
      addr_beq_false_of_ne hDiffRoot
    have hNeRootSym : (prev.checkpoint.stateRoot == cp.stateRoot) = false :=
      addr_beq_false_of_ne (Ne.symm hDiffRoot)
    refine ⟨?_, ?_⟩
    · unfold ClientHwmTable.checkAndAdvance ClientHwmTable.checkAndAdvanceBody
      simp [hSig1, hAddr, hPrev, hSameN, addr_bne_self, hEqEp, hNeRoot, hSigPrev, addr_beq_self]
    · unfold EquivocationFraudProof.verify
      simp [hZone, hPrevEp, hEqEp, hNeRootSym, hSigPrev, hSig1, addr_bne_self, addr_beq_self]

/-- **Theorem 5b (`hwm_rejects_rogue_notary_and_broken_chain`, `P1-3` + `P2-6`):**
    Pinned-notary hash-chain enforcement in `ClientHwmTable.checkAndAdvance`:
    1. A rogue sovereign notary (`notaryAid ≠ prev.notaryAid`) is unconditionally rejected with
       `.rejectedUntrustedNotary` — EVEN WHEN `cp.epochSeq > prev.seenEpoch`!
    2. A sequential advance (`cp.epochSeq.toNat = prev.seenEpoch.toNat + 1`) whose
       `cp.prevCheckpoint` does not match `some prev.checkpointAddr` is unconditionally rejected
       with `.rejectedBrokenChain`! -/
theorem hwm_rejects_rogue_notary_and_broken_chain :
    (∀ (tbl : ClientHwmTable) (cp : EpochCheckpointV1) (verifyPq : PqSigVerifier)
       (notaryAid cpAddr : Address) (prev : ClientHwmEntry) (allowGap : Bool),
      EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp = some notaryAid →
      cp.address = .ok cpAddr →
      tbl.find? cp.zoneAid = some prev →
      notaryAid ≠ prev.notaryAid →
      tbl.checkAndAdvance cp verifyPq none allowGap = .rejectedUntrustedNotary prev.notaryAid notaryAid) ∧
    (∀ (tbl : ClientHwmTable) (cp : EpochCheckpointV1) (verifyPq : PqSigVerifier)
       (notaryAid cpAddr : Address) (prev : ClientHwmEntry) (allowGap : Bool),
      EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp = some notaryAid →
      cp.address = .ok cpAddr →
      tbl.find? cp.zoneAid = some prev →
      notaryAid = prev.notaryAid →
      cp.genesisStateRoot = prev.checkpoint.genesisStateRoot →
      cp.epochSeq.toNat = prev.seenEpoch.toNat + 1 →
      cp.prevCheckpoint ≠ some prev.checkpointAddr →
      ∃ reason, tbl.checkAndAdvance cp verifyPq none allowGap = .rejectedBrokenChain reason) := by
  refine ⟨?_, ?_⟩
  · intro tbl cp verifyPq notaryAid cpAddr prev allowGap hSig hAddr hPrev hRogue
    have hBne : (notaryAid != prev.notaryAid) = true := addr_bne_of_ne hRogue
    unfold ClientHwmTable.checkAndAdvance ClientHwmTable.checkAndAdvanceBody
    simp [hSig, hAddr, hPrev, hBne]
  · intro tbl cp verifyPq notaryAid cpAddr prev allowGap hSig hAddr hPrev hSameN hGen hSeq hBadPrev
    have hNotLt : ¬ (cp.epochSeq < prev.seenEpoch) := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    have hNotEq : (cp.epochSeq == prev.seenEpoch) = false := by
      cases hb : (cp.epochSeq == prev.seenEpoch) with
      | false => rfl
      | true =>
        have heq := beq_iff_eq.mp hb
        have := congrArg UInt64.toNat heq
        omega
    have hPrevNe : (cp.prevCheckpoint != some prev.checkpointAddr) = true := by
      simp only [bne, Bool.not_eq_true']
      cases hcp : cp.prevCheckpoint with
      | none => rfl
      | some a =>
        simp only [BEq.beq, instBEqOption.beq]
        cases hb : (a == prev.checkpointAddr) with
        | false => exact hb
        | true =>
          have ha : a = prev.checkpointAddr := (addr_beq_iff a prev.checkpointAddr).mp hb
          exact False.elim (hBadPrev (by rw [hcp, ha]))
    unfold ClientHwmTable.checkAndAdvance ClientHwmTable.checkAndAdvanceBody
    simp [hSig, hAddr, hPrev, hSameN, addr_bne_self, hNotLt, hNotEq, hGen, hSeq, hPrevNe]

/-! ## 6. Zero-Recheck Global Rename & Conflict-Surfacing Merge Theorems (`P1-8`) -/

/-- **Theorem 6a (`rename_preserves_ixon_addresses`):**
    Renaming `oldName → newName` via `renameInNameMap` / `renameInFrozenEnv` preserves the
    EXACT ordered list of `ConstantV6` `64 B` `B2M16` `Address`es (`0` address changes,
    `0` kernel re-checks, `0` `IxCC` recompilations)! -/
theorem rename_preserves_ixon_addresses
    (env : FrozenEnvInputs) (oldName newName : NsName) :
    (renameInNameMap env.nameMap oldName newName).map Prod.snd = env.nameMap.map Prod.snd ∧
    (renameInFrozenEnv env oldName newName).nameMap.map Prod.snd = env.nameMap.map Prod.snd := by
  have h : (renameInNameMap env.nameMap oldName newName).map Prod.snd = env.nameMap.map Prod.snd := by
    unfold renameInNameMap
    rw [List.map_map]
    rfl
  exact ⟨h, h⟩

/-- **Theorem 6b (`merge_surfaces_simp_and_instance_conflicts`):**
    3-way semantic merge (`mergeFrozenEnvs`) NEVER silently unions:
    1. Competing new `@[simp]` rules targeting the same `targetHead` across `left` and `right` →
       surfaces `EnvConflict.simpConflict` (`isClean = false`)!
    2. Competing new equal-priority typeclass instances for the same `className` across `left`
       and `right` → surfaces `EnvConflict.instanceConflict` (`isClean = false`)! -/
theorem merge_surfaces_simp_and_instance_conflicts (base left right : FrozenEnvInputs) :
    (∀ rL rR,
      rL ∈ left.simpTable → rR ∈ right.simpTable →
      base.simpTable.contains rL = false → base.simpTable.contains rR = false →
      rL ≠ rR → rL.targetHead = rR.targetHead →
      EnvConflict.simpConflict rL.targetHead rL rR ∈ (mergeFrozenEnvs base left right).conflicts ∧
      (mergeFrozenEnvs base left right).isClean = false) ∧
    (∀ iL iR,
      iL ∈ left.instanceTable → iR ∈ right.instanceTable →
      base.instanceTable.contains iL = false → base.instanceTable.contains iR = false →
      iL ≠ iR → iL.className = iR.className → iL.priority = iR.priority →
      EnvConflict.instanceConflict iL.className iL.priority iL iR ∈
        (mergeFrozenEnvs base left right).conflicts ∧
      (mergeFrozenEnvs base left right).isClean = false) := by
  refine ⟨?_, ?_⟩
  · intro rL rR hL hR hNotBL hNotBR hNe hHead
    have hMemSimp : EnvConflict.simpConflict rL.targetHead rL rR ∈
        detectSimpConflicts base.simpTable left.simpTable right.simpTable := by
      unfold detectSimpConflicts
      rw [List.mem_flatMap]
      refine ⟨rL, List.mem_filter.mpr ⟨hL, by simp [hNotBL]⟩, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨rR, List.mem_filter.mpr ⟨hR, by simp [hNotBR]⟩, ?_⟩
      have hbne : (rL != rR) = true := simpRule_bne_of_ne hNe
      simp [hbne, hHead, nsName_beq_self]
    have hMem : EnvConflict.simpConflict rL.targetHead rL rR ∈
        (mergeFrozenEnvs base left right).conflicts := by
      unfold mergeFrozenEnvs
      dsimp only
      exact List.mem_append_left _ (List.mem_append_right _ hMemSimp)
    refine ⟨hMem, ?_⟩
    unfold EnvMergeResult.isClean
    cases hc : (mergeFrozenEnvs base left right).conflicts with
    | nil => rw [hc] at hMem; cases hMem
    | cons _ _ => rfl
  · intro iL iR hL hR hNotBL hNotBR hNe hCls hPrio
    have hMemInst : EnvConflict.instanceConflict iL.className iL.priority iL iR ∈
        detectInstanceConflicts base.instanceTable left.instanceTable right.instanceTable := by
      unfold detectInstanceConflicts
      rw [List.mem_flatMap]
      refine ⟨iL, List.mem_filter.mpr ⟨hL, by simp [hNotBL]⟩, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨iR, List.mem_filter.mpr ⟨hR, by simp [hNotBR]⟩, ?_⟩
      have hbne : (iL != iR) = true := instEntry_bne_of_ne hNe
      simp [hbne, hCls, hPrio, nsName_beq_self]
    have hMem : EnvConflict.instanceConflict iL.className iL.priority iL iR ∈
        (mergeFrozenEnvs base left right).conflicts := by
      unfold mergeFrozenEnvs
      dsimp only
      exact List.mem_append_right _ hMemInst
    refine ⟨hMem, ?_⟩
    unfold EnvMergeResult.isClean
    cases hc : (mergeFrozenEnvs base left right).conflicts with
    | nil => rw [hc] at hMem; cases hMem
    | cons _ _ => rfl

private theorem delegPin_beq_iff (a b : DelegatedPin) : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqDelegatedPin.beq, Bool.and_eq_true, DelegatedPin.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ =>
      ⟨(nsName_beq_iff _ _).mp h1, (addr_beq_iff _ _).mp h2, beq_iff_eq.mp h3, (addr_beq_iff _ _).mp h4⟩,
    fun ⟨h1, h2, h3, h4⟩ =>
      ⟨(nsName_beq_iff _ _).mpr h1, (addr_beq_iff _ _).mpr h2, beq_iff_eq.mpr h3, (addr_beq_iff _ _).mpr h4⟩⟩

private theorem optDelegPin_beq_false_of_ne {a b : Option DelegatedPin} (h : a ≠ b) :
    (a == b) = false := by
  cases a <;> cases b
  · exact False.elim (h rfl)
  · rfl
  · rfl
  · rename_i x y
    simp only [BEq.beq, instBEqOption.beq]
    cases hb : (x == y) with
    | false => exact hb
    | true => exact False.elim (h (congrArg some ((delegPin_beq_iff x y).mp hb)))

private theorem mem_insertSortedNsName (x : NsName) (l : List NsName) (z : NsName) :
    (z = x ∨ z ∈ l) → z ∈ insertSortedNsName x l := by
  induction l with
  | nil =>
    intro h; rcases h with rfl | hm
    · exact List.mem_cons_self
    · cases hm
  | cons y rest ih =>
    intro h
    unfold insertSortedNsName
    by_cases hxy : (x == y) = true
    · simp only [hxy, ↓reduceIte]
      rcases h with rfl | hm
      · rw [(nsName_beq_iff z y).mp hxy]; exact List.mem_cons_self
      · exact hm
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
      split
      · rcases h with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hm
      · rcases h with rfl | hm
        · exact List.mem_cons_of_mem _ (ih (Or.inl rfl))
        · rcases List.mem_cons.mp hm with rfl | hmr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (Or.inr hmr))

private theorem mem_foldl_insertSortedNsName (xs acc : List NsName) (z : NsName) :
    (z ∈ acc ∨ z ∈ xs) → z ∈ xs.foldl (fun a n => insertSortedNsName n a) acc := by
  induction xs generalizing acc with
  | nil => intro h; exact h.resolve_right (by simp)
  | cons hd tl ih =>
    intro h
    simp only [List.foldl_cons]
    rcases h with hAcc | hMem
    · exact ih _ (Or.inl (mem_insertSortedNsName hd acc z (Or.inr hAcc)))
    · rcases List.mem_cons.mp hMem with rfl | hTl
      · exact ih _ (Or.inl (mem_insertSortedNsName z acc z (Or.inl rfl)))
      · exact ih _ (Or.inr hTl)

/-- **Theorem 6c (`merge_surfaces_delegated_pin_conflicts`, `P1-8`):**
    If `left` and `right` diverge on `delegatedPins` for the same `prefix_` (distinct from
    each other and from `base`), `mergeFrozenEnvs` NEVER silently unions both pins — it emits
    `EnvConflict.delegatedPinConflict` and sets `isClean = false`! -/
theorem merge_surfaces_delegated_pin_conflicts (base left right : FrozenEnvInputs)
    (pfx : NsName) (pL pR : DelegatedPin)
    (hBase : base.delegatedPins.find? (fun p => p.prefix_ == pfx) ≠ some pL)
    (hBaseR : base.delegatedPins.find? (fun p => p.prefix_ == pfx) ≠ some pR)
    (hLeft : left.delegatedPins.find? (fun p => p.prefix_ == pfx) = some pL)
    (hRight : right.delegatedPins.find? (fun p => p.prefix_ == pfx) = some pR)
    (hLMem : pfx ∈ left.delegatedPins.map (·.prefix_))
    (hNe : pL ≠ pR) :
    EnvConflict.delegatedPinConflict pfx
      (base.delegatedPins.find? (fun p => p.prefix_ == pfx)) (some pL) (some pR) ∈
      (mergeFrozenEnvs base left right).conflicts ∧
    (mergeFrozenEnvs base left right).isClean = false := by
  have hMemPinConfs :
      EnvConflict.delegatedPinConflict pfx
        (base.delegatedPins.find? (fun p => p.prefix_ == pfx)) (some pL) (some pR) ∈
        (mergeDelegatedPins base.delegatedPins left.delegatedPins right.delegatedPins).2 := by
    unfold mergeDelegatedPins
    have hPfxIn : pfx ∈ (base.delegatedPins.map (·.prefix_) ++ left.delegatedPins.map (·.prefix_) ++
        right.delegatedPins.map (·.prefix_)) :=
      List.mem_append_left _ (List.mem_append_right _ hLMem)
    have hPfxInSorted : pfx ∈
        (base.delegatedPins.map (·.prefix_) ++ left.delegatedPins.map (·.prefix_) ++
          right.delegatedPins.map (·.prefix_)).foldl
          (fun acc p => insertSortedNsName p acc) [] :=
      mem_foldl_insertSortedNsName _ [] pfx (Or.inr hPfxIn)
    let target : EnvConflict := EnvConflict.delegatedPinConflict pfx
      (base.delegatedPins.find? (fun p => p.prefix_ == pfx)) (some pL) (some pR)
    let step : List DelegatedPin × List EnvConflict → NsName → List DelegatedPin × List EnvConflict :=
      fun (accPins, accConfs) p =>
        let b := lookupDelegPin base.delegatedPins p
        let l := lookupDelegPin left.delegatedPins p
        let r := lookupDelegPin right.delegatedPins p
        if l == r then
          match l with | some x => (accPins ++ [x], accConfs) | none => (accPins, accConfs)
        else if l == b then
          match r with | some x => (accPins ++ [x], accConfs) | none => (accPins, accConfs)
        else if r == b then
          match l with | some x => (accPins ++ [x], accConfs) | none => (accPins, accConfs)
        else
          (accPins, accConfs ++ [.delegatedPinConflict p b l r])
    have hStepMono : ∀ (hd : NsName) (accP : List DelegatedPin) (accC : List EnvConflict),
        target ∈ accC → target ∈ (step (accP, accC) hd).2 := by
      intro hd accP accC hc
      dsimp only [step]
      by_cases h1 : (lookupDelegPin left.delegatedPins hd == lookupDelegPin right.delegatedPins hd) = true
      · simp only [h1, ↓reduceIte]; cases lookupDelegPin left.delegatedPins hd <;> exact hc
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (lookupDelegPin left.delegatedPins hd == lookupDelegPin base.delegatedPins hd) = true
        · simp only [h2, ↓reduceIte]; cases lookupDelegPin right.delegatedPins hd <;> exact hc
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (lookupDelegPin right.delegatedPins hd == lookupDelegPin base.delegatedPins hd) = true
          · simp only [h3, ↓reduceIte]; cases lookupDelegPin left.delegatedPins hd <;> exact hc
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact List.mem_append_left _ hc
    have hStepFold : ∀ (pfxs : List NsName) (accP : List DelegatedPin) (accC : List EnvConflict),
        (pfx ∈ pfxs ∨ target ∈ accC) → target ∈ (pfxs.foldl step (accP, accC)).2 := by
      intro pfxs
      induction pfxs with
      | nil =>
        intro accP accC h; exact h.resolve_left (by simp)
      | cons hd tl ih =>
        intro accP accC h
        simp only [List.foldl_cons]
        by_cases hEq : hd = pfx
        · subst hEq
          have hLR : (some pL == some pR) = false :=
            optDelegPin_beq_false_of_ne (by intro he; cases he; exact hNe rfl)
          have hLB : (some pL == base.delegatedPins.find? (fun q => q.prefix_ == hd)) = false :=
            optDelegPin_beq_false_of_ne (fun he => hBase he.symm)
          have hRB : (some pR == base.delegatedPins.find? (fun q => q.prefix_ == hd)) = false :=
            optDelegPin_beq_false_of_ne (fun he => hBaseR he.symm)
          have hNext : target ∈ (step (accP, accC) hd).2 := by
            dsimp only [step, lookupDelegPin]
            simp only [hLeft, hRight, hLR, hLB, hRB, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_append_right _ List.mem_cons_self
          exact ih _ _ (Or.inr hNext)
        · rcases h with hMem | hAcc
          · rcases List.mem_cons.mp hMem with rfl | htl
            · exact False.elim (hEq rfl)
            · exact ih _ _ (Or.inl htl)
          · exact ih _ _ (Or.inr (hStepMono hd accP accC hAcc))
    exact hStepFold _ [] [] (Or.inl hPfxInSorted)
  have hMem : EnvConflict.delegatedPinConflict pfx
      (base.delegatedPins.find? (fun p => p.prefix_ == pfx)) (some pL) (some pR) ∈
      (mergeFrozenEnvs base left right).conflicts := by
    unfold mergeFrozenEnvs
    dsimp only
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hMemPinConfs))
  refine ⟨hMem, ?_⟩
  unfold EnvMergeResult.isClean
  cases hc : (mergeFrozenEnvs base left right).conflicts with
  | nil => rw [hc] at hMem; cases hMem
  | cons _ _ => rfl

/-! ## 7. Compile-Time Axiom Audit & Zero-JSON Import Fences -/

#guard_module_axioms_under IxDE.IxNS

/-- info: 'IxDE.IxNS.Proof.hcbpt_inclusion_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hcbpt_inclusion_sound

/-- info: 'IxDE.IxNS.Proof.hcbpt_non_inclusion_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hcbpt_non_inclusion_disjoint

/--
info: 'IxDE.IxNS.Proof.ofLeanName_bijective_and_rejects_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms ofLeanName_bijective_and_rejects_overflow

/--
info: 'IxDE.IxNS.Proof.governanceClawback_blocks_unilateral_and_early_overwrite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms governanceClawback_blocks_unilateral_and_early_overwrite

/-- info: 'IxDE.IxNS.Proof.irrevocable_blocks_ancestor_overwrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms irrevocable_blocks_ancestor_overwrite

/-- info: 'IxDE.IxNS.Proof.setDelegation_cannot_shadow_protected_zone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setDelegation_cannot_shadow_protected_zone

/-- info: 'IxDE.IxNS.Proof.prerotation_blocks_hijack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prerotation_blocks_hijack

/-- info: 'IxDE.IxNS.Proof.policySeq_monotonic_blocks_rollback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms policySeq_monotonic_blocks_rollback

/--
info: 'IxDE.IxNS.Proof.applyUpdateEnvelope_enforces_currentEpoch_and_drl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms applyUpdateEnvelope_enforces_currentEpoch_and_drl

/-- info: 'IxDE.IxNS.Proof.delegation_prefix_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delegation_prefix_confined

/-- info: 'IxDE.IxNS.Proof.subtreePredicate_monotonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subtreePredicate_monotonic

/--
info: 'IxDE.IxNS.Proof.notary_rejects_rollback_and_detects_equivocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms notary_rejects_rollback_and_detects_equivocation

/--
info: 'IxDE.IxNS.Proof.hwm_rejects_rogue_notary_and_broken_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms hwm_rejects_rogue_notary_and_broken_chain

/-- info: 'IxDE.IxNS.Proof.rename_preserves_ixon_addresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rename_preserves_ixon_addresses

/-- info: 'IxDE.IxNS.Proof.merge_surfaces_simp_and_instance_conflicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms merge_surfaces_simp_and_instance_conflicts

/--
info: 'IxDE.IxNS.Proof.merge_surfaces_delegated_pin_conflicts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms merge_surfaces_delegated_pin_conflicts

-- Compile-time Zero-JSON Import Fence across EVERY `IxDE.IxNS*` module!
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m =>
    `IxDE.IxNS == m || (`IxDE.IxNS).isPrefixOf m
  if mods.size < 6 then
    throwError m!"IxNS zero-JSON fence: expected >= 6 IxDE.IxNS modules, got {mods.size}"
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"IxNS zero-JSON fence: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"IxNS zero-JSON fence: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"IxNS zero-JSON fence: forbidden JSON import `{imp.module}` in `{modName}`"

end IxDE.IxNS.Proof
