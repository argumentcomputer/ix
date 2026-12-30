import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth
import IxDE.IxNS.Transition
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
              cases (!st.isLocalOverlay && claim.prefix_.isReservedLocal) with
              | true => exact ⟨_, rfl⟩
              | false =>
                rw [ite_eq_right Bool.false_ne_true]
                rw [hChk]; exact ⟨err, rfl⟩
            | some vu =>
              dsimp only
              by_cases hlt : vu < claim.validFrom
              · rw [ite_eq_left hlt]; exact ⟨_, rfl⟩
              · rw [ite_eq_right hlt]
                cases (!st.isLocalOverlay && claim.prefix_.isReservedLocal) with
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

/-! ## 7. Phase-2 Programmable `ZoneTransitionFn` & Valus Sequencing Bridge Theorems -/

private theorem except_bind_ok_inv {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem uint64_bne_of_ne {a b : UInt64} (h : a ≠ b) : (a != b) = true := by
  simp only [bne, Bool.not_eq_true']
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h (beq_iff_eq.mp hb))

private theorem validateAncestorMonotonicity_err_of_ctx
    (ancestors : List IxNSDelegationClaim) (deleg : IxNSDelegationClaim)
    (ctxPred : SubtreePredicate) (anc : IxNSDelegationClaim)
    (hMem : anc ∈ ancestors)
    (hPre : anc.prefix_.isPrefixOf deleg.prefix_ = true)
    (hWeak : anc.covenant.subtreePredicate.subsumes ctxPred = false) :
    ∃ e, validateAncestorMonotonicity ancestors deleg ctxPred = .error e := by
  induction ancestors with
  | nil => cases hMem
  | cons a rest ih =>
    unfold validateAncestorMonotonicity
    dsimp only [validateAncestorMonotonicity.go]
    rcases List.mem_cons.mp hMem with rfl | hRest
    · simp only [hPre, ↓reduceIte, hWeak, Bool.not_false]
      exact ⟨_, rfl⟩
    · cases ha : a.prefix_.isPrefixOf deleg.prefix_ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hRest
      | true =>
        simp only [↓reduceIte]
        cases h1 : a.covenant.subtreePredicate.subsumes ctxPred with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨_, rfl⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases h2 : a.covenant.subtreePredicate.subsumes deleg.covenant.subtreePredicate with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨_, rfl⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hNePfx : (a.prefix_ != deleg.prefix_) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hRest
            | true =>
              simp only [↓reduceIte]
              cases hTtl : a.covenant.maxTtlEpochs with
              | none => dsimp only; exact ih hRest
              | some ancMax =>
                dsimp only
                cases hChk : checkMaxTtlMonotonic ancMax deleg with
                | error e => dsimp only; exact ⟨e, rfl⟩
                | ok u => cases u; dsimp only; exact ih hRest

private theorem validateAncestorMonotonicity_err_of_deleg
    (ancestors : List IxNSDelegationClaim) (deleg : IxNSDelegationClaim)
    (ctxPred : SubtreePredicate) (anc : IxNSDelegationClaim)
    (hMem : anc ∈ ancestors)
    (hPre : anc.prefix_.isPrefixOf deleg.prefix_ = true)
    (hWeak : anc.covenant.subtreePredicate.subsumes deleg.covenant.subtreePredicate = false) :
    ∃ e, validateAncestorMonotonicity ancestors deleg ctxPred = .error e := by
  induction ancestors with
  | nil => cases hMem
  | cons a rest ih =>
    unfold validateAncestorMonotonicity
    dsimp only [validateAncestorMonotonicity.go]
    rcases List.mem_cons.mp hMem with rfl | hRest
    · simp only [hPre, ↓reduceIte]
      cases h1 : anc.covenant.subtreePredicate.subsumes ctxPred with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨_, rfl⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWeak, Bool.not_false]
        exact ⟨_, rfl⟩
    · cases ha : a.prefix_.isPrefixOf deleg.prefix_ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hRest
      | true =>
        simp only [↓reduceIte]
        cases h1 : a.covenant.subtreePredicate.subsumes ctxPred with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact ⟨_, rfl⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases h2 : a.covenant.subtreePredicate.subsumes deleg.covenant.subtreePredicate with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact ⟨_, rfl⟩
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hNePfx : (a.prefix_ != deleg.prefix_) with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hRest
            | true =>
              simp only [↓reduceIte]
              cases hTtl : a.covenant.maxTtlEpochs with
              | none => dsimp only; exact ih hRest
              | some ancMax =>
                dsimp only
                cases hChk : checkMaxTtlMonotonic ancMax deleg with
                | error e => dsimp only; exact ⟨e, rfl⟩
                | ok u => cases u; dsimp only; exact ih hRest

private theorem checkAncestorsSatisfiedBy_ok_mem
    (ancestors : List IxNSDelegationClaim) (zonePrefix : IxNsName) (ck : ClaimKindSummary)
    (hOk : checkAncestorsSatisfiedBy ancestors zonePrefix ck = .ok ()) :
    ∀ anc ∈ ancestors, anc.prefix_.isPrefixOf zonePrefix = true →
      anc.covenant.subtreePredicate.satisfiedBy ck = true := by
  induction ancestors with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    unfold checkAncestorsSatisfiedBy at hOk
    dsimp only [checkAncestorsSatisfiedBy.go] at hOk
    intro anc hm hPre
    rcases List.mem_cons.mp hm with rfl | hRest
    · simp only [hPre, ↓reduceIte] at hOk
      cases hs : anc.covenant.subtreePredicate.satisfiedBy ck with
      | true => rfl
      | false => rw [hs] at hOk; cases hOk
    · cases ha : a.prefix_.isPrefixOf zonePrefix with
      | false =>
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at hOk
        exact ih hOk anc hRest hPre
      | true =>
        simp only [ha, ↓reduceIte] at hOk
        cases hs : a.covenant.subtreePredicate.satisfiedBy ck with
        | false => rw [hs] at hOk; cases hOk
        | true =>
          simp only [hs, ↓reduceIte] at hOk
          exact ih hOk anc hRest hPre

private theorem checkAncestorsSubsume_ok_mem
    (ancestors : List IxNSDelegationClaim) (zonePrefix : IxNsName) (subPred : SubtreePredicate)
    (hOk : checkAncestorsSubsume ancestors zonePrefix subPred = .ok ()) :
    ∀ anc ∈ ancestors, anc.prefix_.isPrefixOf zonePrefix = true →
      anc.covenant.subtreePredicate.subsumes subPred = true := by
  induction ancestors with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    unfold checkAncestorsSubsume at hOk
    dsimp only [checkAncestorsSubsume.go] at hOk
    intro anc hm hPre
    rcases List.mem_cons.mp hm with rfl | hRest
    · simp only [hPre, ↓reduceIte] at hOk
      cases hs : anc.covenant.subtreePredicate.subsumes subPred with
      | true => rfl
      | false => rw [hs] at hOk; cases hOk
    · cases ha : a.prefix_.isPrefixOf zonePrefix with
      | false =>
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at hOk
        exact ih hOk anc hRest hPre
      | true =>
        simp only [ha, ↓reduceIte] at hOk
        cases hs : a.covenant.subtreePredicate.subsumes subPred with
        | false => rw [hs] at hOk; cases hOk
        | true =>
          simp only [hs, ↓reduceIte] at hOk
          exact ih hOk anc hRest hPre

private theorem insertBindingSorted_mem_ne (nm k : NsName) (addr v : Address)
    (bs : List (NsName × Address)) (hNe : k ≠ nm) :
    (k, v) ∈ NsTrie.insertBindingSorted nm addr bs ↔ (k, v) ∈ bs := by
  induction bs with
  | nil =>
    simp only [NsTrie.insertBindingSorted, List.mem_singleton, List.not_mem_nil, iff_false]
    intro h
    exact hNe (congrArg Prod.fst h)
  | cons hd tl ih =>
    rcases hd with ⟨hk, hv⟩
    unfold NsTrie.insertBindingSorted
    cases hEq : (nm == hk) with
    | true =>
      have hNmHk : nm = hk := (nsName_beq_iff nm hk).mp hEq
      subst hNmHk
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact False.elim (hNe (congrArg Prod.fst h1))
        · exact Or.inr h2
      · intro h
        rcases h with h1 | h2
        · exact False.elim (hNe (congrArg Prod.fst h1))
        · exact Or.inr h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hLt : NsName.lt nm hk with
      | true =>
        simp only [↓reduceIte, List.mem_cons]
        constructor
        · intro h
          rcases h with h1 | h2
          · exact False.elim (hNe (congrArg Prod.fst h1))
          · exact h2
        · intro h
          exact Or.inr h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem deleteBindingSorted_mem_ne (nm k : NsName) (v : Address)
    (bs : List (NsName × Address)) (hNe : k ≠ nm) :
    (k, v) ∈ NsTrie.deleteBindingSorted nm bs ↔ (k, v) ∈ bs := by
  induction bs with
  | nil => simp [NsTrie.deleteBindingSorted]
  | cons hd tl ih =>
    rcases hd with ⟨hk, hv⟩
    unfold NsTrie.deleteBindingSorted
    cases hEq : (nm == hk) with
    | true =>
      have hNmHk : nm = hk := (nsName_beq_iff nm hk).mp hEq
      subst hNmHk
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h
        rcases h with h1 | h2
        · exact False.elim (hNe (congrArg Prod.fst h1))
        · exact h2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

private theorem applyProposedMutation_preserves_outside_prefix
    (pfx : NsName) (curTrie nextTrie : NsTrie)
    (curSubs nextSubs : List IxNSDelegationClaim) (m : ProposedZoneMutation)
    (hIn : pfx.isPrefixOf m.targetPrefix = true)
    (hApp : applyProposedMutation curTrie curSubs m = .ok (nextTrie, nextSubs)) :
    (∀ k v, pfx.isPrefixOf k = false → ((k, v) ∈ nextTrie.bindings ↔ (k, v) ∈ curTrie.bindings)) ∧
    (∀ d, pfx.isPrefixOf d.prefix_ = false → (d ∈ nextSubs ↔ d ∈ curSubs)) := by
  cases m with
  | bind nm proofAddr ck =>
    dsimp only [ProposedZoneMutation.targetPrefix] at hIn
    unfold applyProposedMutation at hApp; dsimp only at hApp
    cases hIns : curTrie.insert nm proofAddr with
    | error _ => rw [hIns] at hApp; cases hApp
    | ok t' =>
      rw [hIns] at hApp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hApp
      rcases hApp with ⟨rfl, rfl⟩
      refine ⟨?_, fun _ _ => Iff.rfl⟩
      intro k v hOut
      have hNe : k ≠ nm := fun hEq => by subst hEq; rw [hIn] at hOut; cases hOut
      unfold NsTrie.insert at hIns
      obtain ⟨hk, _, h1⟩ := except_bind_ok_inv hIns
      obtain ⟨hv, _, h2⟩ := except_bind_ok_inv h1
      simp only [pure, Except.pure, Except.ok.injEq] at h2
      subst h2
      exact insertBindingSorted_mem_ne nm k proofAddr v curTrie.bindings hNe
  | unbind nm =>
    dsimp only [ProposedZoneMutation.targetPrefix] at hIn
    unfold applyProposedMutation at hApp; dsimp only at hApp
    cases hGet : curTrie.get nm with
    | none => rw [hGet] at hApp; cases hApp
    | some _ =>
      rw [hGet] at hApp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hApp
      rcases hApp with ⟨rfl, rfl⟩
      refine ⟨?_, fun _ _ => Iff.rfl⟩
      intro k v hOut
      have hNe : k ≠ nm := fun hEq => by subst hEq; rw [hIn] at hOut; cases hOut
      unfold NsTrie.delete
      cases hHk : nm.hashKey with
      | error _ => exact Iff.rfl
      | ok _ => exact deleteBindingSorted_mem_ne nm k v curTrie.bindings hNe
  | setSubDelegation sub =>
    dsimp only [ProposedZoneMutation.targetPrefix] at hIn
    unfold applyProposedMutation at hApp; dsimp only at hApp
    cases hAddr : sub.address with
    | error _ => rw [hAddr] at hApp; cases hApp
    | ok subAddr =>
      rw [hAddr] at hApp; dsimp only at hApp
      cases hIns : curTrie.insert sub.prefix_ subAddr with
      | error _ => rw [hIns] at hApp; cases hApp
      | ok t' =>
        rw [hIns] at hApp
        simp only [Except.ok.injEq, Prod.mk.injEq] at hApp
        rcases hApp with ⟨rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · intro k v hOut
          have hNe : k ≠ sub.prefix_ := fun hEq => by subst hEq; rw [hIn] at hOut; cases hOut
          unfold NsTrie.insert at hIns
          obtain ⟨_, _, h1⟩ := except_bind_ok_inv hIns
          obtain ⟨_, _, h2⟩ := except_bind_ok_inv h1
          simp only [pure, Except.pure, Except.ok.injEq] at h2
          subst h2
          exact insertBindingSorted_mem_ne sub.prefix_ k subAddr v curTrie.bindings hNe
        · intro d hOut
          have hNePfx : d.prefix_ ≠ sub.prefix_ := fun hEq => by rw [hEq, hIn] at hOut; cases hOut
          have hNeD : d ≠ sub := fun hEq => hNePfx (congrArg IxNSDelegationClaim.prefix_ hEq)
          have hBne : (d.prefix_ != sub.prefix_) = true := nsName_bne_of_ne hNePfx
          simp [List.mem_cons, List.mem_filter, hNeD, hBne]
  | revokeSubDelegation pfxRev revEp newSeq =>
    dsimp only [ProposedZoneMutation.targetPrefix] at hIn
    unfold applyProposedMutation at hApp; dsimp only at hApp
    cases hFind : curSubs.find? (fun d => d.prefix_ == pfxRev) with
    | none => rw [hFind] at hApp; cases hApp
    | some existing =>
      rw [hFind] at hApp; dsimp only at hApp
      let updated : IxNSDelegationClaim :=
        { existing with policySeq := newSeq, revokedAtEpoch := some revEp }
      have hExPfx : existing.prefix_ = pfxRev :=
        (nsName_beq_iff existing.prefix_ pfxRev).mp (by simpa using List.find?_some hFind)
      cases hAddr : updated.address with
      | error _ => rw [hAddr] at hApp; cases hApp
      | ok updAddr =>
        rw [hAddr] at hApp; dsimp only at hApp
        cases hIns : curTrie.insert pfxRev updAddr with
        | error _ => rw [hIns] at hApp; cases hApp
        | ok t' =>
          rw [hIns] at hApp
          simp only [Except.ok.injEq, Prod.mk.injEq] at hApp
          rcases hApp with ⟨rfl, rfl⟩
          refine ⟨?_, ?_⟩
          · intro k v hOut
            have hNe : k ≠ pfxRev := fun hEq => by subst hEq; rw [hIn] at hOut; cases hOut
            unfold NsTrie.insert at hIns
            obtain ⟨_, _, h1⟩ := except_bind_ok_inv hIns
            obtain ⟨_, _, h2⟩ := except_bind_ok_inv h1
            simp only [pure, Except.pure, Except.ok.injEq] at h2
            subst h2
            exact insertBindingSorted_mem_ne pfxRev k updAddr v curTrie.bindings hNe
          · intro d hOut
            have hNePfx : d.prefix_ ≠ pfxRev := fun hEq => by rw [hEq, hIn] at hOut; cases hOut
            have hUpdPfx : updated.prefix_ = pfxRev := hExPfx
            have hNeD : d ≠ updated := fun hEq => by
              have := congrArg IxNSDelegationClaim.prefix_ hEq
              rw [hUpdPfx] at this; exact hNePfx this
            have hBne : (d.prefix_ != pfxRev) = true := nsName_bne_of_ne hNePfx
            simp only [List.mem_cons, List.mem_filter, hBne, and_true]
            exact ⟨fun h => h.elim (fun hEq => False.elim (hNeD hEq)) id, Or.inr⟩

private theorem validateAndApplyProposedMutations_ok_mem
    (ancestors : List IxNSDelegationClaim) (deleg : IxNSDelegationClaim)
    (ctxPred : SubtreePredicate) (isLocalOverlay : Bool) (verifyClaimKind : ClaimKindVerifier)
    (curTrie newTrie : NsTrie) (curSubs newSubs : List IxNSDelegationClaim)
    (mutations : List ProposedZoneMutation)
    (hOk : validateAndApplyProposedMutations ancestors deleg ctxPred isLocalOverlay
      verifyClaimKind curTrie curSubs mutations = .ok (newTrie, newSubs)) :
    (∀ m ∈ mutations, ∃ subsM,
      validateProposedMutation ancestors deleg subsM ctxPred isLocalOverlay verifyClaimKind m = .ok ()) ∧
    (∀ k v, deleg.prefix_.isPrefixOf k = false → ((k, v) ∈ newTrie.bindings ↔ (k, v) ∈ curTrie.bindings)) ∧
    (∀ d, deleg.prefix_.isPrefixOf d.prefix_ = false → (d ∈ newSubs ↔ d ∈ curSubs)) := by
  induction mutations generalizing curTrie curSubs with
  | nil =>
    simp only [validateAndApplyProposedMutations, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    exact ⟨(fun _ hm => by cases hm), (fun _ _ _ => Iff.rfl), (fun _ _ => Iff.rfl)⟩
  | cons hd tl ih =>
    unfold validateAndApplyProposedMutations at hOk
    cases hHd : validateProposedMutation ancestors deleg curSubs ctxPred isLocalOverlay
        verifyClaimKind hd with
    | error _ => rw [hHd] at hOk; cases hOk
    | ok u =>
      cases u; rw [hHd] at hOk; dsimp only at hOk
      cases hApp : applyProposedMutation curTrie curSubs hd with
      | error _ => rw [hApp] at hOk; cases hOk
      | ok nxt =>
        rcases nxt with ⟨nextTrie, nextSubs⟩
        rw [hApp] at hOk; dsimp only at hOk
        obtain ⟨hMemTl, hTrieTl, hSubsTl⟩ := ih nextTrie nextSubs hOk
        have hHdIn : deleg.prefix_.isPrefixOf hd.targetPrefix = true := by
          unfold validateProposedMutation at hHd
          cases hAnon : hd.targetPrefix.isAnonymous with
          | true => simp [hAnon] at hHd
          | false =>
            simp only [hAnon, Bool.false_eq_true, ↓reduceIte] at hHd
            cases hPre : deleg.prefix_.isPrefixOf hd.targetPrefix with
            | false => simp [hPre] at hHd
            | true => rfl
        obtain ⟨hTrieHd, hSubsHd⟩ := applyProposedMutation_preserves_outside_prefix
          deleg.prefix_ curTrie nextTrie curSubs nextSubs hd hHdIn hApp
        refine ⟨?_, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hTl
          · exact ⟨curSubs, hHd⟩
          · exact hMemTl m hTl
        · intro k v hOut
          exact (hTrieTl k v hOut).trans (hTrieHd k v hOut)
        · intro d hOut
          exact (hSubsTl d hOut).trans (hSubsHd d hOut)

private theorem validateCustomTransition_elim
    {parentCp : EpochCheckpointV1} {ancestors : List IxNSDelegationClaim}
    {deleg : IxNSDelegationClaim} {oldTrie : NsTrie}
    {oldSubs : List IxNSDelegationClaim} {evidence : ZoneTransitionEvidence}
    {mutations : List ProposedZoneMutation} {isLocalOverlay : Bool}
    {verifier : TransitionProofVerifier} {verifyClaimKind : ClaimKindVerifier}
    {fq? : Option Address} {newTrie : NsTrie} {newSubs : List IxNSDelegationClaim}
    (hOk : validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
      evidence mutations isLocalOverlay verifier verifyClaimKind fq? = .ok (newTrie, newSubs)) :
    ∃ fnAddr mode,
      deleg.covenant.transitionPolicy = .custom fnAddr mode ∧
      evidence.fnAddr = fnAddr ∧
      validateParentBinding parentCp deleg.prefix_ evidence.ctx fq? = .ok () ∧
      oldTrie.rootAddress = evidence.oldState ∧
      validateAncestorMonotonicity ancestors deleg evidence.ctx.inheritedPredicate = .ok () ∧
      validateAndApplyProposedMutations ancestors deleg evidence.ctx.inheritedPredicate
        isLocalOverlay verifyClaimKind oldTrie oldSubs mutations = .ok (newTrie, newSubs) ∧
      newTrie.rootAddress = evidence.newState ∧
      verifyProofModeAndEnvelope mode isLocalOverlay deleg.prefix_ evidence verifier = .ok () := by
  unfold validateCustomTransition at hOk
  cases hPol : deleg.covenant.transitionPolicy with
  | builtinAuth => rw [hPol] at hOk; cases hOk
  | custom fnAddr mode =>
    rw [hPol] at hOk
    dsimp only at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk
    · cases hOk
    · rename_i hFnNe
      have hFnEq : evidence.fnAddr = fnAddr := by
        cases hEq : (evidence.fnAddr == fnAddr) with
        | true => exact (addr_beq_iff _ _).mp hEq
        | false =>
          have hb : (evidence.fnAddr != fnAddr) = true := by simp [bne, hEq]
          exact False.elim (hFnNe hb)
      split at hOk; · cases hOk
      have hDw : validateDelegationWrite deleg deleg.prefix_ parentCp.epochSeq = .ok () := by
        cases h : validateDelegationWrite deleg deleg.prefix_ parentCp.epochSeq with
        | error _ => rw [h] at hOk; cases hOk
        | ok u => cases u; rfl
      rw [hDw] at hOk; dsimp only at hOk
      have hPb : validateParentBinding parentCp deleg.prefix_ evidence.ctx fq? = .ok () := by
        cases h : validateParentBinding parentCp deleg.prefix_ evidence.ctx fq? with
        | error _ => rw [h] at hOk; cases hOk
        | ok u => cases u; rfl
      rw [hPb] at hOk; dsimp only at hOk
      have hOldEq : oldTrie.rootAddress = evidence.oldState := by
        cases hEq : (oldTrie.rootAddress == evidence.oldState) with
        | true => exact (addr_beq_iff _ _).mp hEq
        | false =>
          have hb : (oldTrie.rootAddress != evidence.oldState) = true := by simp [bne, hEq]
          rw [hb, ite_eq_left rfl] at hOk; cases hOk
      have hOldBne : (oldTrie.rootAddress != evidence.oldState) = false := by
        rw [hOldEq]; exact addr_bne_self _
      rw [hOldBne, ite_eq_right Bool.false_ne_true] at hOk
      have hAm : validateAncestorMonotonicity ancestors deleg evidence.ctx.inheritedPredicate = .ok () := by
        cases h : validateAncestorMonotonicity ancestors deleg evidence.ctx.inheritedPredicate with
        | error _ => rw [h] at hOk; cases hOk
        | ok u => cases u; rfl
      rw [hAm] at hOk; dsimp only at hOk
      cases hPm : validateAndApplyProposedMutations ancestors deleg evidence.ctx.inheritedPredicate
          isLocalOverlay verifyClaimKind oldTrie oldSubs mutations with
      | error _ => rw [hPm] at hOk; cases hOk
      | ok res =>
        rcases res with ⟨expTrie, expSubs⟩
        rw [hPm] at hOk; dsimp only at hOk
        have hNewEq : expTrie.rootAddress = evidence.newState := by
          cases hEq : (expTrie.rootAddress == evidence.newState) with
          | true => exact (addr_beq_iff _ _).mp hEq
          | false =>
            have hb : (expTrie.rootAddress != evidence.newState) = true := by simp [bne, hEq]
            rw [hb, ite_eq_left rfl] at hOk; cases hOk
        have hNewBne : (expTrie.rootAddress != evidence.newState) = false := by
          rw [hNewEq]; exact addr_bne_self _
        rw [hNewBne, ite_eq_right Bool.false_ne_true] at hOk
        cases hPrf : verifyProofModeAndEnvelope mode isLocalOverlay deleg.prefix_ evidence verifier with
        | error _ => rw [hPrf] at hOk; cases hOk
        | ok u =>
          cases u; rw [hPrf] at hOk
          simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
          rcases hOk with ⟨rfl, rfl⟩
          exact ⟨fnAddr, mode, rfl, hFnEq, hPb, hOldEq, hAm, rfl, hNewEq, hPrf⟩

private theorem isOk_false_of_not_ok {ε : Type} (x : Except ε Unit)
    (h : x ≠ .ok ()) : x.isOk = false := by
  cases x with
  | error _ => rfl
  | ok u => cases u; exact False.elim (h rfl)

private theorem isOk_false_of_forall_not_ok {ε α : Type} (x : Except ε α)
    (h : ∀ v, x ≠ .ok v) : x.isOk = false := by
  cases x with
  | error _ => rfl
  | ok v => exact False.elim (h v rfl)

private theorem verifyDelegatedZoneTransition_elim
    {parentSnap : ZoneSnapshot} {parentCp : EpochCheckpointV1}
    {deleg : IxNSDelegationClaim} {oldChildSnap newChildSnap : ZoneSnapshot}
    {evidence : ZoneTransitionEvidence} {mutations : List ProposedZoneMutation}
    {isLocalOverlay : Bool} {verifier : TransitionProofVerifier}
    {verifyClaimKind : ClaimKindVerifier} {fq? : Option Address}
    (hOk : verifyDelegatedZoneTransition parentSnap parentCp deleg oldChildSnap newChildSnap
      evidence mutations isLocalOverlay verifier verifyClaimKind fq? = .ok ()) :
    parentSnap.epochSeq = parentCp.epochSeq ∧
    parentSnap.delegations.contains deleg = true ∧
    oldChildSnap.stateRoot = evidence.oldState ∧
    newChildSnap.stateRoot = evidence.newState ∧
    ∃ expectedNewTrie expectedNewSubs,
      validateCustomTransition parentCp parentSnap.delegations deleg oldChildSnap.trie
        oldChildSnap.delegations evidence mutations isLocalOverlay verifier verifyClaimKind fq? =
        .ok (expectedNewTrie, expectedNewSubs) ∧
      (newChildSnap == {
        oldChildSnap with
        epochSeq := newChildSnap.epochSeq
        rootProofAddr := newChildSnap.rootProofAddr
        trie := expectedNewTrie
        delegations := expectedNewSubs
      }) = true := by
  unfold verifyDelegatedZoneTransition at hOk
  split at hOk; · cases hOk
  have hEpEq : parentSnap.epochSeq = parentCp.epochSeq := by
    cases hEq : (parentSnap.epochSeq == parentCp.epochSeq) with
    | true => exact beq_iff_eq.mp hEq
    | false =>
      have hb : (parentSnap.epochSeq != parentCp.epochSeq) = true := by simp [bne, hEq]
      rw [hb, ite_eq_left rfl] at hOk; cases hOk
  have hEpBne : (parentSnap.epochSeq != parentCp.epochSeq) = false := by
    simp [bne, hEpEq]
  rw [hEpBne, ite_eq_right Bool.false_ne_true] at hOk
  have hDelMem : parentSnap.delegations.contains deleg = true := by
    cases hC : parentSnap.delegations.contains deleg with
    | true => rfl
    | false => simp [hC] at hOk
  rw [hDelMem] at hOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  split at hOk; · cases hOk
  have hOldEq : oldChildSnap.stateRoot = evidence.oldState := by
    cases hEq : (oldChildSnap.stateRoot == evidence.oldState) with
    | true => exact (addr_beq_iff _ _).mp hEq
    | false =>
      have hb : (oldChildSnap.stateRoot != evidence.oldState) = true := by simp [bne, hEq]
      rw [hb, ite_eq_left rfl] at hOk; cases hOk
  have hOldBne : (oldChildSnap.stateRoot != evidence.oldState) = false := by
    rw [hOldEq]; exact addr_bne_self _
  rw [hOldBne, ite_eq_right Bool.false_ne_true] at hOk
  cases hVal : validateCustomTransition parentCp parentSnap.delegations deleg
      oldChildSnap.trie oldChildSnap.delegations evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? with
  | error _ => rw [hVal] at hOk; cases hOk
  | ok res =>
    rcases res with ⟨expTrie, expSubs⟩
    rw [hVal] at hOk; dsimp only at hOk
    let expSnap : ZoneSnapshot := {
      oldChildSnap with
      epochSeq := newChildSnap.epochSeq
      rootProofAddr := newChildSnap.rootProofAddr
      trie := expTrie
      delegations := expSubs
    }
    have hSnapEq : (newChildSnap == expSnap) = true := by
      cases hEq : (newChildSnap == expSnap) with
      | true => rfl
      | false =>
        have hb : (newChildSnap != expSnap) = true := by simp [bne, hEq]
        change (if (newChildSnap != expSnap) = true then _ else _) = (Except.ok () : Except TransitionError Unit) at hOk
        rw [hb, ite_eq_left rfl] at hOk; cases hOk
    have hSnapBne : (newChildSnap != expSnap) = false := by simp [bne, hSnapEq]
    change (if (newChildSnap != expSnap) = true then _ else
            if (expSnap.stateRoot != evidence.newState) = true then _ else
            if (newChildSnap.stateRoot != evidence.newState) = true then _ else
              (Except.ok () : Except TransitionError Unit)) = Except.ok () at hOk
    rw [hSnapBne, ite_eq_right Bool.false_ne_true] at hOk
    cases hExpNew : (expSnap.stateRoot != evidence.newState) with
    | true => rw [hExpNew, ite_eq_left rfl] at hOk; cases hOk
    | false =>
      rw [hExpNew, ite_eq_right Bool.false_ne_true] at hOk
      have hNewEq : newChildSnap.stateRoot = evidence.newState := by
        cases hEq : (newChildSnap.stateRoot == evidence.newState) with
        | true => exact (addr_beq_iff _ _).mp hEq
        | false =>
          have hb : (newChildSnap.stateRoot != evidence.newState) = true := by simp [bne, hEq]
          rw [hb, ite_eq_left rfl] at hOk; cases hOk
      exact ⟨hEpEq, hDelMem, hOldEq, hNewEq, expTrie, expSubs, rfl, hSnapEq⟩

/-- **Theorem 7a (`custom_transition_preserves_inherited_predicate`):**
    Even under `.custom fnAddr proofMode`, NO programmable child zone can weaken an ancestor's
    `SubtreePredicate` OR smuggle an unlinked state advance (`P1-1`):
    1. Any covering ancestor `anc` whose `SubtreePredicate` does not subsume `evidence.ctx.inheritedPredicate`
       causes `validateCustomTransition` to fail closed.
    2. Any covering ancestor `anc` whose `SubtreePredicate` does not subsume `deleg.covenant.subtreePredicate`
       causes `validateCustomTransition` to fail closed.
    3. Whenever `validateCustomTransition` succeeds (`.ok (newTrie, newSubs)`):
       - `oldTrie.rootAddress = evidence.oldState` AND `newTrie.rootAddress = evidence.newState`,
       - `(newTrie, newSubs)` is the exact deterministic result of applying `mutations`,
       - EVERY proposed `.bind` leaf satisfies `evidence.ctx.inheritedPredicate`,
         `deleg.covenant.subtreePredicate`, AND EVERY covering ancestor's `SubtreePredicate`,
       - EVERY proposed `.setSubDelegation` is monotonically subsumed by EVERY covering ancestor!
    4. **Deterministic `oldChildSnap → newChildSnap` linkage (`P1-1` & `P2-7`):**
       - Passing `mutations := []` with `evidence.newState ≠ oldTrie.rootAddress` ALWAYS fails closed!
       - Whenever `verifyDelegatedZoneTransition` returns `.ok ()`, `parentSnap.epochSeq = parentCp.epochSeq`,
         `deleg ∈ parentSnap.delegations`, `oldChildSnap.stateRoot = evidence.oldState`,
         `newChildSnap.stateRoot = evidence.newState`, and `newChildSnap` matches the exact deterministic
         snapshot produced by applying `mutations` to `oldChildSnap`! Passing `mutations := []` with a
         tampered `newChildSnap` (modified `trie` or `delegations`) ALWAYS fails closed! -/
theorem custom_transition_preserves_inherited_predicate :
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifier : TransitionProofVerifier)
       (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address) (anc : IxNSDelegationClaim),
      anc ∈ ancestors →
      anc.prefix_.isPrefixOf deleg.prefix_ = true →
      anc.covenant.subtreePredicate.subsumes evidence.ctx.inheritedPredicate = false →
      (validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay verifier verifyClaimKind fq?).isOk = false) ∧
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifier : TransitionProofVerifier)
       (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address) (anc : IxNSDelegationClaim),
      anc ∈ ancestors →
      anc.prefix_.isPrefixOf deleg.prefix_ = true →
      anc.covenant.subtreePredicate.subsumes deleg.covenant.subtreePredicate = false →
      (validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay verifier verifyClaimKind fq?).isOk = false) ∧
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifier : TransitionProofVerifier)
       (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address)
       (newTrie : NsTrie) (newSubs : List IxNSDelegationClaim),
      validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay verifier verifyClaimKind fq? = .ok (newTrie, newSubs) →
      oldTrie.rootAddress = evidence.oldState ∧
      newTrie.rootAddress = evidence.newState ∧
      (∀ nm proofAddr ck,
        .bind nm proofAddr ck ∈ mutations →
        evidence.ctx.inheritedPredicate.satisfiedBy ck = true ∧
        deleg.covenant.subtreePredicate.satisfiedBy ck = true ∧
        ∀ anc ∈ ancestors, anc.prefix_.isPrefixOf deleg.prefix_ = true →
          anc.covenant.subtreePredicate.satisfiedBy ck = true) ∧
      (∀ sub,
        .setSubDelegation sub ∈ mutations →
        evidence.ctx.inheritedPredicate.subsumes sub.covenant.subtreePredicate = true ∧
        deleg.covenant.subtreePredicate.subsumes sub.covenant.subtreePredicate = true ∧
        ∀ anc ∈ ancestors, anc.prefix_.isPrefixOf deleg.prefix_ = true →
          anc.covenant.subtreePredicate.subsumes sub.covenant.subtreePredicate = true)) ∧
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (isLocalOverlay : Bool)
       (verifier : TransitionProofVerifier) (verifyClaimKind : ClaimKindVerifier)
       (fq? : Option Address),
      evidence.newState ≠ oldTrie.rootAddress →
      (validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence [] isLocalOverlay verifier verifyClaimKind fq?).isOk = false) ∧
    (∀ (parentSnap : ZoneSnapshot) (parentCp : EpochCheckpointV1)
       (deleg : IxNSDelegationClaim) (oldChildSnap newChildSnap : ZoneSnapshot)
       (evidence : ZoneTransitionEvidence) (isLocalOverlay : Bool)
       (verifier : TransitionProofVerifier) (verifyClaimKind : ClaimKindVerifier)
       (fq? : Option Address),
      (newChildSnap != { oldChildSnap with epochSeq := newChildSnap.epochSeq, rootProofAddr := newChildSnap.rootProofAddr }) = true →
      (verifyDelegatedZoneTransition parentSnap parentCp deleg oldChildSnap newChildSnap
        evidence [] isLocalOverlay verifier verifyClaimKind fq?).isOk = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? anc hMem hPre hWeak
    apply isOk_false_of_forall_not_ok
    intro res hOk
    rcases res with ⟨nt, ns⟩
    obtain ⟨_, _, _, _, _, _, hAm, _, _, _⟩ := validateCustomTransition_elim hOk
    obtain ⟨e, hErr⟩ := validateAncestorMonotonicity_err_of_ctx ancestors deleg
      evidence.ctx.inheritedPredicate anc hMem hPre hWeak
    rw [hErr] at hAm; cases hAm
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? anc hMem hPre hWeak
    apply isOk_false_of_forall_not_ok
    intro res hOk
    rcases res with ⟨nt, ns⟩
    obtain ⟨_, _, _, _, _, _, hAm, _, _, _⟩ := validateCustomTransition_elim hOk
    obtain ⟨e, hErr⟩ := validateAncestorMonotonicity_err_of_deleg ancestors deleg
      evidence.ctx.inheritedPredicate anc hMem hPre hWeak
    rw [hErr] at hAm; cases hAm
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? newTrie newSubs hOk
    obtain ⟨_, _, _, _, _, hOldEq, _, hPm, hNewEq, _⟩ := validateCustomTransition_elim hOk
    obtain ⟨hMemAll, _, _⟩ := validateAndApplyProposedMutations_ok_mem ancestors deleg
      evidence.ctx.inheritedPredicate isLocalOverlay verifyClaimKind oldTrie newTrie
      oldSubs newSubs mutations hPm
    refine ⟨hOldEq, hNewEq, ?_, ?_⟩
    · intro nm proofAddr ck hMem
      obtain ⟨subsM, hM⟩ := hMemAll _ hMem
      unfold validateProposedMutation at hM
      dsimp only [ProposedZoneMutation.targetPrefix] at hM
      split at hM; · cases hM
      split at hM; · cases hM
      split at hM; · cases hM
      split at hM; · cases hM
      cases hProt : checkNotProtectedSubDelegation subsM deleg.delegateAid nm with
      | error _ => rw [hProt] at hM; cases hM
      | ok u =>
        cases u; rw [hProt] at hM; dsimp only at hM
        split at hM; · cases hM
        cases h1 : evidence.ctx.inheritedPredicate.satisfiedBy ck with
        | false => simp [h1] at hM
        | true =>
          simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
          cases h2 : deleg.covenant.subtreePredicate.satisfiedBy ck with
          | false => simp [h2] at hM
          | true =>
            simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
            exact ⟨rfl, rfl, checkAncestorsSatisfiedBy_ok_mem ancestors deleg.prefix_ ck hM⟩
    · intro sub hMem
      obtain ⟨subsM, hM⟩ := hMemAll _ hMem
      unfold validateProposedMutation at hM
      dsimp only [ProposedZoneMutation.targetPrefix] at hM
      cases hA : sub.prefix_.isAnonymous with
      | true => rw [hA, ite_eq_left rfl] at hM; cases hM
      | false =>
        rw [hA, ite_eq_right Bool.false_ne_true] at hM
        cases hB : (!deleg.prefix_.isPrefixOf sub.prefix_) with
        | true => rw [hB, ite_eq_left rfl] at hM; cases hM
        | false =>
          rw [hB, ite_eq_right Bool.false_ne_true] at hM
          cases hC : (!isLocalOverlay && sub.prefix_.isReservedLocal) with
          | true => rw [hC, ite_eq_left rfl] at hM; cases hM
          | false =>
            rw [hC, ite_eq_right Bool.false_ne_true] at hM
            cases hD : (sub.prefix_ == deleg.prefix_) with
            | true => rw [hD, ite_eq_left rfl] at hM; cases hM
            | false =>
              rw [hD, ite_eq_right Bool.false_ne_true] at hM
              cases hE : (sub.parentAid != deleg.delegateAid) with
              | true => rw [hE, ite_eq_left rfl] at hM; cases hM
              | false =>
                rw [hE, ite_eq_right Bool.false_ne_true] at hM
                cases hF : (sub.covenant.governanceMode.isProtected && sub.covenant.allowLocalTombstone) with
                | true => rw [hF, ite_eq_left rfl] at hM; cases hM
                | false =>
                  rw [hF, ite_eq_right Bool.false_ne_true] at hM
                  cases hG : sub.pendingClawback.isSome with
                  | true => rw [hG, ite_eq_left rfl] at hM; cases hM
                  | false =>
                    rw [hG, ite_eq_right Bool.false_ne_true] at hM
                    cases hH : (!deleg.covenant.allowSubDelegation ||
                        ancestors.any (fun a => a.prefix_.isPrefixOf deleg.prefix_ && !a.covenant.allowSubDelegation)) with
                    | true => rw [hH, ite_eq_left rfl] at hM; cases hM
                    | false =>
                      rw [hH, ite_eq_right Bool.false_ne_true] at hM
                      cases hProt : checkNotProtectedSubDelegation subsM deleg.delegateAid sub.prefix_ with
                      | error _ => rw [hProt] at hM; cases hM
                      | ok u =>
                        cases u; rw [hProt] at hM; dsimp only at hM
                        cases hProtAnc : checkNotStrictAncestorOfProtectedSubDelegation subsM sub.prefix_ with
                        | error _ => rw [hProtAnc] at hM; cases hM
                        | ok uAnc =>
                          cases uAnc; rw [hProtAnc] at hM; dsimp only at hM
                          cases h1 : evidence.ctx.inheritedPredicate.subsumes sub.covenant.subtreePredicate with
                          | false => simp [h1] at hM
                          | true =>
                            simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
                            cases h2 : deleg.covenant.subtreePredicate.subsumes sub.covenant.subtreePredicate with
                            | false => simp [h2] at hM
                            | true =>
                              simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hM
                              cases h3 : checkAncestorsSubsume ancestors deleg.prefix_ sub.covenant.subtreePredicate with
                              | error _ => rw [h3] at hM; cases hM
                              | ok u3 =>
                                cases u3
                                exact ⟨rfl, rfl, checkAncestorsSubsume_ok_mem ancestors deleg.prefix_
                                  sub.covenant.subtreePredicate h3⟩
  · intro parentCp ancestors deleg oldTrie oldSubs evidence isLocalOverlay
      verifier verifyClaimKind fq? hNe
    apply isOk_false_of_forall_not_ok
    intro res hOk
    rcases res with ⟨nt, ns⟩
    obtain ⟨_, _, _, _, _, _, _, hPm, hNewEq, _⟩ := validateCustomTransition_elim hOk
    unfold validateAndApplyProposedMutations at hPm
    simp only [Except.ok.injEq, Prod.mk.injEq] at hPm
    rcases hPm with ⟨rfl, rfl⟩
    exact hNe hNewEq.symm
  · intro parentSnap parentCp deleg oldChildSnap newChildSnap evidence isLocalOverlay
      verifier verifyClaimKind fq? hTamper
    apply isOk_false_of_not_ok
    intro hOk
    obtain ⟨_, _, _, _, expTrie, expSubs, hVal, hSnapEq⟩ := verifyDelegatedZoneTransition_elim hOk
    obtain ⟨_, _, _, _, _, _, _, hPm, _, _⟩ := validateCustomTransition_elim hVal
    unfold validateAndApplyProposedMutations at hPm
    simp only [Except.ok.injEq, Prod.mk.injEq] at hPm
    rcases hPm with ⟨rfl, rfl⟩
    have hEqFalse : (newChildSnap == { oldChildSnap with epochSeq := newChildSnap.epochSeq, rootProofAddr := newChildSnap.rootProofAddr }) = false := by
      cases h : (newChildSnap == { oldChildSnap with epochSeq := newChildSnap.epochSeq, rootProofAddr := newChildSnap.rootProofAddr }) with
      | false => rfl
      | true => simp [bne, h] at hTamper
    rw [hEqFalse] at hSnapEq; cases hSnapEq

/-- **Theorem 7b (`custom_transition_prefix_confined`):**
    Custom programmable zone transitions stay strictly confined to their delegated `Lean.Name`
    prefix `deleg.prefix_` on BOTH proposed mutations AND resulting `(newTrie, newSubs)` state (`P1-1`):
    1. Any proposed mutation targeting a name outside `deleg.prefix_` causes `validateCustomTransition`
       to fail closed.
    2. Whenever `validateCustomTransition` returns `.ok (newTrie, newSubs)`:
       - `evidence.ctx.zonePrefix = deleg.prefix_`,
       - every mutation targets a non-anonymous name strictly under `deleg.prefix_`,
       - every binding `(k, v)` outside `deleg.prefix_` is completely untouched in `newTrie.bindings`,
       - every sub-delegation `d` outside `deleg.prefix_` is completely untouched in `newSubs`! -/
theorem custom_transition_prefix_confined :
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifier : TransitionProofVerifier)
       (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address) (m : ProposedZoneMutation),
      m ∈ mutations →
      deleg.prefix_.isPrefixOf m.targetPrefix = false →
      (validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay verifier verifyClaimKind fq?).isOk = false) ∧
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifier : TransitionProofVerifier)
       (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address)
       (newTrie : NsTrie) (newSubs : List IxNSDelegationClaim),
      validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay verifier verifyClaimKind fq? = .ok (newTrie, newSubs) →
      evidence.ctx.zonePrefix = deleg.prefix_ ∧
      (∀ m ∈ mutations,
        m.targetPrefix.isAnonymous = false ∧
        deleg.prefix_.isPrefixOf m.targetPrefix = true) ∧
      (∀ k v, deleg.prefix_.isPrefixOf k = false →
        ((k, v) ∈ newTrie.bindings ↔ (k, v) ∈ oldTrie.bindings)) ∧
      (∀ d, deleg.prefix_.isPrefixOf d.prefix_ = false →
        (d ∈ newSubs ↔ d ∈ oldSubs))) := by
  refine ⟨?_, ?_⟩
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? m hMem hOut
    apply isOk_false_of_forall_not_ok
    intro res hOk
    rcases res with ⟨nt, ns⟩
    obtain ⟨_, _, _, _, _, _, _, hPm, _, _⟩ := validateCustomTransition_elim hOk
    obtain ⟨hMemAll, _, _⟩ := validateAndApplyProposedMutations_ok_mem ancestors deleg
      evidence.ctx.inheritedPredicate isLocalOverlay verifyClaimKind oldTrie nt
      oldSubs ns mutations hPm
    obtain ⟨subsM, hM⟩ := hMemAll m hMem
    unfold validateProposedMutation at hM
    dsimp only at hM
    cases hAnon : m.targetPrefix.isAnonymous with
    | true => simp [hAnon] at hM
    | false => simp [hAnon, hOut] at hM
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? newTrie newSubs hOk
    obtain ⟨_, _, _, _, hPb, _, _, hPm, _, _⟩ := validateCustomTransition_elim hOk
    have hPfx : evidence.ctx.zonePrefix = deleg.prefix_ := by
      unfold validateParentBinding at hPb
      cases hAddr : parentCp.address with
      | error _ => rw [hAddr] at hPb; cases hPb
      | ok a =>
        rw [hAddr] at hPb; dsimp only at hPb
        split at hPb; · cases hPb
        split at hPb; · cases hPb
        split at hPb; · cases hPb
        split at hPb; · cases hPb
        cases hEq : (evidence.ctx.zonePrefix == deleg.prefix_) with
        | true => exact (nsName_beq_iff _ _).mp hEq
        | false =>
          have hb : (evidence.ctx.zonePrefix != deleg.prefix_) = true := by simp [bne, hEq]
          simp [hb] at hPb
    obtain ⟨hMemAll, hTrieInv, hSubsInv⟩ := validateAndApplyProposedMutations_ok_mem ancestors deleg
      evidence.ctx.inheritedPredicate isLocalOverlay verifyClaimKind oldTrie newTrie
      oldSubs newSubs mutations hPm
    refine ⟨hPfx, ?_, hTrieInv, hSubsInv⟩
    intro m hMem
    obtain ⟨subsM, hM⟩ := hMemAll m hMem
    unfold validateProposedMutation at hM
    cases hAnon : m.targetPrefix.isAnonymous with
    | true => simp [hAnon] at hM
    | false =>
      simp only [hAnon, Bool.false_eq_true, ↓reduceIte] at hM
      cases hPre : deleg.prefix_.isPrefixOf m.targetPrefix with
      | false => simp [hPre] at hM
      | true => exact ⟨rfl, rfl⟩

private theorem optAddr_bne_of_ne {a b : Option Address} (h : a ≠ b) : (a != b) = true := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (h rfl)
    | some _ => rfl
  | some a' =>
    cases b with
    | none => rfl
    | some b' =>
      have hNe : a' ≠ b' := fun heq => h (congrArg some heq)
      have hb : (a' == b') = false := addr_beq_false_of_ne hNe
      change (!(a' == b')) = true
      simp [hb]

private theorem validateParentBinding_err_of_forged_zoneAid
    (parentCp : EpochCheckpointV1) (pfx : IxNsName) (ctx : TransitionCtx)
    (fq? : Option Address) (hNe : ctx.parentZoneAid ≠ parentCp.zoneAid) :
    ∃ e, validateParentBinding parentCp pfx ctx fq? = .error e := by
  unfold validateParentBinding
  cases parentCp.address with
  | error e => exact ⟨.wireEncodingError e, rfl⟩
  | ok authAddr =>
    dsimp only
    have hb : (ctx.parentZoneAid != parentCp.zoneAid) = true := addr_bne_of_ne hNe
    simp [hb]

private theorem validateParentBinding_err_of_forged_epoch
    (parentCp : EpochCheckpointV1) (pfx : IxNsName) (ctx : TransitionCtx)
    (fq? : Option Address) (hNe : ctx.parentEpoch ≠ parentCp.epochSeq) :
    ∃ e, validateParentBinding parentCp pfx ctx fq? = .error e := by
  unfold validateParentBinding
  cases parentCp.address with
  | error e => exact ⟨.wireEncodingError e, rfl⟩
  | ok authAddr =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · have hb : (ctx.parentEpoch != parentCp.epochSeq) = true := uint64_bne_of_ne hNe
      simp [hb]

private theorem validateParentBinding_err_of_forged_cpAddr
    (parentCp : EpochCheckpointV1) (authCpAddr : Address) (pfx : IxNsName)
    (ctx : TransitionCtx) (fq? : Option Address)
    (hAddr : parentCp.address = .ok authCpAddr)
    (hNe : ctx.parentCheckpointAddr ≠ authCpAddr) :
    ∃ e, validateParentBinding parentCp pfx ctx fq? = .error e := by
  unfold validateParentBinding
  rw [hAddr]
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · have hb : (ctx.parentCheckpointAddr != authCpAddr) = true := addr_bne_of_ne hNe
      simp [hb]

private theorem validateParentBinding_err_of_forged_fqRoot
    (parentCp : EpochCheckpointV1) (pfx : IxNsName) (ctx : TransitionCtx)
    (fq? : Option Address) (hNe : ctx.parentForcedQueueRoot ≠ expectedForcedQueueRoot parentCp fq?) :
    ∃ e, validateParentBinding parentCp pfx ctx fq? = .error e := by
  unfold validateParentBinding
  cases parentCp.address with
  | error e => exact ⟨.wireEncodingError e, rfl⟩
  | ok authAddr =>
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · have hb : (ctx.parentForcedQueueRoot != expectedForcedQueueRoot parentCp fq?) = true :=
            optAddr_bne_of_ne hNe
          simp [hb]

/-- **Theorem 7c (`custom_transition_rejects_forged_parent_epoch`):**
    ALL FOUR parent-binding forgery vectors (`parentEpoch`, `parentCheckpointAddr`, `parentZoneAid`,
    and `parentForcedQueueRoot`) not matching the authoritative parent `EA 07` checkpoint are
    unconditionally rejected by BOTH `validateCustomTransition` AND blind `verifyBlindNotaryTransition` (`P2-8`)! -/
theorem custom_transition_rejects_forged_parent_epoch :
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifier : TransitionProofVerifier)
       (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address),
      (evidence.ctx.parentEpoch ≠ parentCp.epochSeq ∨
       evidence.ctx.parentZoneAid ≠ parentCp.zoneAid ∨
       evidence.ctx.parentForcedQueueRoot ≠ expectedForcedQueueRoot parentCp fq? ∨
       ∃ authCpAddr, parentCp.address = .ok authCpAddr ∧
         evidence.ctx.parentCheckpointAddr ≠ authCpAddr) →
      (validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay verifier verifyClaimKind fq?).isOk = false) ∧
    (∀ (parentCp : EpochCheckpointV1) (expectedParentAid : Address) (zonePrefix : IxNsName)
       (boundPred : SubtreePredicate) (policy : TransitionPolicy) (isLocalOverlay : Bool)
       (oldSt newSt : Address) (evidence : ZoneTransitionEvidence)
       (verifier : TransitionProofVerifier) (fq? : Option Address),
      (evidence.ctx.parentEpoch ≠ parentCp.epochSeq ∨
       evidence.ctx.parentZoneAid ≠ parentCp.zoneAid ∨
       evidence.ctx.parentForcedQueueRoot ≠ expectedForcedQueueRoot parentCp fq? ∨
       ∃ authCpAddr, parentCp.address = .ok authCpAddr ∧
         evidence.ctx.parentCheckpointAddr ≠ authCpAddr) →
      (verifyBlindNotaryTransition parentCp expectedParentAid zonePrefix boundPred policy
        isLocalOverlay oldSt newSt evidence verifier fq?).isOk = false) := by
  refine ⟨?_, ?_⟩
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? hBad
    have hPbErr : ∃ e, validateParentBinding parentCp deleg.prefix_ evidence.ctx fq? = .error e := by
      rcases hBad with hEp | hZa | hFq | ⟨authAddr, hAddr, hCp⟩
      · exact validateParentBinding_err_of_forged_epoch parentCp deleg.prefix_ evidence.ctx fq? hEp
      · exact validateParentBinding_err_of_forged_zoneAid parentCp deleg.prefix_ evidence.ctx fq? hZa
      · exact validateParentBinding_err_of_forged_fqRoot parentCp deleg.prefix_ evidence.ctx fq? hFq
      · exact validateParentBinding_err_of_forged_cpAddr parentCp authAddr deleg.prefix_ evidence.ctx fq? hAddr hCp
    apply isOk_false_of_forall_not_ok
    intro res hOk
    rcases res with ⟨nt, ns⟩
    obtain ⟨_, _, _, _, hPb, _, _, _, _, _⟩ := validateCustomTransition_elim hOk
    obtain ⟨e, hErr⟩ := hPbErr
    rw [hErr] at hPb; cases hPb
  · intro parentCp expectedParentAid zonePrefix boundPred policy isLocalOverlay
      oldSt newSt evidence verifier fq? hBad
    have hPbErr : ∃ e, validateParentBinding parentCp zonePrefix evidence.ctx fq? = .error e := by
      rcases hBad with hEp | hZa | hFq | ⟨authAddr, hAddr, hCp⟩
      · exact validateParentBinding_err_of_forged_epoch parentCp zonePrefix evidence.ctx fq? hEp
      · exact validateParentBinding_err_of_forged_zoneAid parentCp zonePrefix evidence.ctx fq? hZa
      · exact validateParentBinding_err_of_forged_fqRoot parentCp zonePrefix evidence.ctx fq? hFq
      · exact validateParentBinding_err_of_forged_cpAddr parentCp authAddr zonePrefix evidence.ctx fq? hAddr hCp
    obtain ⟨errPb, hErrPb⟩ := hPbErr
    unfold verifyBlindNotaryTransition
    cases policy with
    | builtinAuth => rfl
    | custom expectedFnAddr expectedMode =>
      dsimp only
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      rw [hErrPb]; rfl

/-- **Theorem 7d (`custom_transition_rejects_invalid_proof`):**
    Fail-closed proof-mode enforcement & Option D2 v2 `BoundVerifier` soundness across all
    programmable transitions (`P0-1`, `P2-4`, `P2-6`):
    1. `.localFuelBounded` is unconditionally rejected outside `.in.<sub...>` (including bare `.in`!)
       OR when `isLocalOverlay = false` for ANY `verifier` and ANY `evidence`!
    2. Any mismatched `TransitionProofEnvelope` variant is unconditionally rejected!
    3. Under `failClosedTransitionProofVerifier`, NO custom transition EVER passes!
    4. Whenever `verifier` returns `false` on `(vk, stmtDig, proofBytes)` for `evalClaimStark`,
       `certiWhirF904`, or `certiWhirF905`, `verifyProofModeAndEnvelope` unconditionally rejects!
    5. Under production `defaultTransitionProofVerifier`:
       - `evalClaimStark` STILL fails closed unconditionally until the `EvalClaim` STARK circuit lands;
       - `certiWhirF904` (transparent) and `certiWhirF905` (ZK) acceptance cryptographically implies
         `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` accepted with exact pinned non-zero
         `vkDigest`, exact mode (`hdr.zk = false`/`true`), strict mode cap (`< 512,000 B` / `< 560,000 B`),
         and exact `transitionWhirClaimsBytes stmtDig` bound to `hdr.claimDigest64` (ZERO replay!), while
         unbound `v1` stubs, oversized envelopes, and unpinned VKs unconditionally fail closed!
    6. Zero verifying-key digest (`vkDigest = Address.zero`) on ANY succinct mode is unconditionally
       rejected for ANY `verifier` (`P2-4`)! -/
theorem custom_transition_rejects_invalid_proof :
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifier : TransitionProofVerifier)
       (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address)
       (fnAddr : Address) (maxFuel : Nat),
      deleg.covenant.transitionPolicy = .custom fnAddr (.localFuelBounded maxFuel) →
      (isLocalOverlay = false ∨ deleg.prefix_.isLocalIn = false) →
      (validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay verifier verifyClaimKind fq?).isOk = false) ∧
    (∀ (expectedMode : TransitionProofMode) (isLocalOverlay : Bool) (zonePrefix : IxNsName)
       (evidence : ZoneTransitionEvidence) (verifier : TransitionProofVerifier),
      TransitionProofEnvelope.matchesMode expectedMode evidence.proofEnvelope = false →
      (verifyProofModeAndEnvelope expectedMode isLocalOverlay zonePrefix evidence verifier).isOk = false) ∧
    (∀ (parentCp : EpochCheckpointV1) (ancestors : List IxNSDelegationClaim)
       (deleg : IxNSDelegationClaim) (oldTrie : NsTrie) (oldSubs : List IxNSDelegationClaim)
       (evidence : ZoneTransitionEvidence) (mutations : List ProposedZoneMutation)
       (isLocalOverlay : Bool) (verifyClaimKind : ClaimKindVerifier) (fq? : Option Address),
      (validateCustomTransition parentCp ancestors deleg oldTrie oldSubs
        evidence mutations isLocalOverlay failClosedTransitionProofVerifier verifyClaimKind fq?).isOk = false) ∧
    (∀ (expectedMode : TransitionProofMode) (isLocalOverlay : Bool) (zonePrefix : IxNsName)
       (evidence : ZoneTransitionEvidence) (verifier : TransitionProofVerifier)
       (vk stmtDig : Address) (bs : ByteArray),
      evidence.statementDigest = .ok stmtDig →
      ((expectedMode = .evalClaimStark vk ∧ evidence.proofEnvelope = .evalClaimStark bs ∧
          verifier.verifyEvalClaimStark vk stmtDig bs = false) ∨
       (expectedMode = .certiWhirF904 vk ∧ evidence.proofEnvelope = .certiWhirF904 bs ∧
          verifier.verifyCertiWhirF904 vk stmtDig bs = false) ∨
       (expectedMode = .certiWhirF905 vk ∧ evidence.proofEnvelope = .certiWhirF905 bs ∧
          verifier.verifyCertiWhirF905 vk stmtDig bs = false)) →
      (verifyProofModeAndEnvelope expectedMode isLocalOverlay zonePrefix evidence verifier).isOk = false) ∧
    ((∀ (vk : Address) (isLocalOverlay : Bool) (zonePrefix : IxNsName)
        (evidence : ZoneTransitionEvidence),
      (verifyProofModeAndEnvelope (.evalClaimStark vk) isLocalOverlay zonePrefix evidence
        defaultTransitionProofVerifier).isOk = false) ∧
     (∀ (expectZk : Bool) (vk : Address) (isLocalOverlay : Bool) (zonePrefix : IxNsName)
        (evidence : ZoneTransitionEvidence),
      verifyProofModeAndEnvelope
        (if expectZk then .certiWhirF905 vk else .certiWhirF904 vk)
        isLocalOverlay zonePrefix evidence defaultTransitionProofVerifier = .ok () →
      ∃ stmtDig envBytes claimsBytes hdr expectedVk clBytes expectedCl,
        evidence.proofEnvelope = (if expectZk then .certiWhirF905 envBytes else .certiWhirF904 envBytes) ∧
        evidence.statementDigest = .ok stmtDig ∧
        transitionWhirClaimsBytes stmtDig = .ok claimsBytes ∧
        Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes vk.hash claimsBytes envBytes = .ok hdr ∧
        hdr.zk = expectZk ∧
        envBytes.size < Ix.Cert.Whir.whirMaxEnvelopeBytesForMode expectZk ∧
        Ix.Cert.Whir.isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true ∧
        Ix.Crypto.Blake2b512.Digest64.ofBytes? vk.hash = some expectedVk ∧
        hdr.innerVkDigest64 = expectedVk ∧
        Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
        Ix.Crypto.Blake2b512.Digest64.ofBytes? clBytes = some expectedCl ∧
        hdr.claimDigest64 = expectedCl) ∧
     (∀ (expectZk : Bool) (vk : Address) (isLocalOverlay : Bool) (zonePrefix : IxNsName)
        (evidence : ZoneTransitionEvidence) (envBytes : ByteArray),
      evidence.proofEnvelope = (if expectZk then .certiWhirF905 envBytes else .certiWhirF904 envBytes) →
      (Ix.Cert.Whir.isWhirV1EnvelopePrefix envBytes = true ∨
       envBytes.size ≥ Ix.Cert.Whir.whirMaxEnvelopeBytes ∨
       (∀ d, Ix.Crypto.Blake2b512.Digest64.ofBytes? vk.hash = some d →
         Ix.Cert.Whir.isPinnedAggrV7Vk64 d = false)) →
      (verifyProofModeAndEnvelope
        (if expectZk then .certiWhirF905 vk else .certiWhirF904 vk)
        isLocalOverlay zonePrefix evidence defaultTransitionProofVerifier).isOk = false)) ∧
    (∀ (expectedMode : TransitionProofMode) (isLocalOverlay : Bool) (zonePrefix : IxNsName)
       (evidence : ZoneTransitionEvidence) (verifier : TransitionProofVerifier),
      expectedMode.vkDigest? = some Address.zero →
      (verifyProofModeAndEnvelope expectedMode isLocalOverlay zonePrefix evidence verifier).isOk = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifier verifyClaimKind fq? fnAddr maxFuel hPol hNotIn
    apply isOk_false_of_forall_not_ok
    intro res hOk
    rcases res with ⟨nt, ns⟩
    obtain ⟨fn', mode', hPol', _, _, _, _, _, _, hPrf⟩ := validateCustomTransition_elim hOk
    rw [hPol] at hPol'
    cases hPol'
    unfold verifyProofModeAndEnvelope at hPrf
    rcases hNotIn with hLoc | hIn
    · simp [hLoc] at hPrf
    · simp [hIn] at hPrf
  · intro expectedMode isLocalOverlay zonePrefix evidence verifier hMis
    unfold verifyProofModeAndEnvelope
    cases expectedMode <;> cases hEnv : evidence.proofEnvelope <;>
      simp [TransitionProofEnvelope.matchesMode, hEnv] at hMis ⊢
    all_goals (repeat split <;> rfl)
  · intro parentCp ancestors deleg oldTrie oldSubs evidence mutations
      isLocalOverlay verifyClaimKind fq?
    apply isOk_false_of_forall_not_ok
    intro res hOk
    rcases res with ⟨nt, ns⟩
    obtain ⟨_, mode, _, _, _, _, _, _, _, hPrf⟩ := validateCustomTransition_elim hOk
    unfold verifyProofModeAndEnvelope failClosedTransitionProofVerifier at hPrf
    cases mode with
    | localFuelBounded maxFuel =>
      dsimp only at hPrf
      split at hPrf; · cases hPrf
      cases hEnv : evidence.proofEnvelope with
      | localExecutionTrace w fu =>
        rw [hEnv] at hPrf; dsimp only at hPrf
        split at hPrf; · cases hPrf
        split at hPrf; · cases hPrf
        cases hPrf
      | _ => rw [hEnv] at hPrf; cases hPrf
    | evalClaimStark vk =>
      dsimp only at hPrf
      split at hPrf; · cases hPrf
      cases hEnv : evidence.proofEnvelope with
      | evalClaimStark bs =>
        rw [hEnv] at hPrf; dsimp only at hPrf
        split at hPrf; · cases hPrf
        cases hDig : evidence.statementDigest with
        | error _ => rw [hDig] at hPrf; cases hPrf
        | ok _ => rw [hDig] at hPrf; cases hPrf
      | _ => rw [hEnv] at hPrf; cases hPrf
    | certiWhirF904 vk =>
      dsimp only at hPrf
      split at hPrf; · cases hPrf
      cases hEnv : evidence.proofEnvelope with
      | certiWhirF904 bs =>
        rw [hEnv] at hPrf; dsimp only at hPrf
        split at hPrf; · cases hPrf
        cases hDig : evidence.statementDigest with
        | error _ => rw [hDig] at hPrf; cases hPrf
        | ok _ => rw [hDig] at hPrf; cases hPrf
      | _ => rw [hEnv] at hPrf; cases hPrf
    | certiWhirF905 vk =>
      dsimp only at hPrf
      split at hPrf; · cases hPrf
      cases hEnv : evidence.proofEnvelope with
      | certiWhirF905 bs =>
        rw [hEnv] at hPrf; dsimp only at hPrf
        split at hPrf; · cases hPrf
        cases hDig : evidence.statementDigest with
        | error _ => rw [hDig] at hPrf; cases hPrf
        | ok _ => rw [hDig] at hPrf; cases hPrf
      | _ => rw [hEnv] at hPrf; cases hPrf
  · intro expectedMode isLocalOverlay zonePrefix evidence verifier vk stmtDig bs hDig hCase
    rcases hCase with ⟨rfl, hEnv, hFalse⟩ | ⟨rfl, hEnv, hFalse⟩ | ⟨rfl, hEnv, hFalse⟩
    · unfold verifyProofModeAndEnvelope
      dsimp only
      split; · rfl
      · rw [hEnv]; dsimp only
        split; · rfl
        · rw [hDig]; simp [hFalse, Except.isOk, Except.toBool]
    · unfold verifyProofModeAndEnvelope
      dsimp only
      split; · rfl
      · rw [hEnv]; dsimp only
        split; · rfl
        · rw [hDig]; simp [hFalse, Except.isOk, Except.toBool]
    · unfold verifyProofModeAndEnvelope
      dsimp only
      split; · rfl
      · rw [hEnv]; dsimp only
        split; · rfl
        · rw [hDig]; simp [hFalse, Except.isOk, Except.toBool]
  · refine ⟨?_, ?_, ?_⟩
    · intro vk isLocalOverlay zonePrefix evidence
      unfold verifyProofModeAndEnvelope defaultTransitionProofVerifier
      dsimp only
      split; · rfl
      cases evidence.proofEnvelope with
      | evalClaimStark bs =>
        dsimp only
        split; · rfl
        cases evidence.statementDigest <;> rfl
      | _ => rfl
    · intro expectZk vk isLocalOverlay zonePrefix evidence hOk
      cases expectZk
      · simp only [Bool.false_eq_true, ↓reduceIte] at hOk ⊢
        unfold verifyProofModeAndEnvelope defaultTransitionProofVerifier at hOk
        dsimp only at hOk
        split at hOk; · cases hOk
        cases hEnv : evidence.proofEnvelope with
        | certiWhirF904 envBytes =>
          rw [hEnv] at hOk; dsimp only at hOk
          split at hOk; · cases hOk
          cases hDig : evidence.statementDigest with
          | error _ => rw [hDig] at hOk; cases hOk
          | ok stmtDig =>
            rw [hDig] at hOk; dsimp only at hOk
            split at hOk
            · rename_i hVer
              unfold verifyCertiWhirV2Transition at hVer
              split at hVer; · cases hVer
              cases hCl : transitionWhirClaimsBytes stmtDig with
              | error _ => rw [hCl] at hVer; cases hVer
              | ok claimsBytes =>
                rw [hCl] at hVer; dsimp only at hVer
                cases hBv : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
                    vk.hash claimsBytes envBytes with
                | error _ => rw [hBv] at hVer; cases hVer
                | ok hdr =>
                  rw [hBv] at hVer; dsimp only at hVer
                  have hzk : hdr.zk = false := beq_iff_eq.mp hVer
                  obtain ⟨hlt, hpin, ⟨expectedVk, hVkOpt, hVkEq⟩, ⟨clBytes, expectedCl, hClV7, hClOpt, hClEq⟩⟩ :=
                    Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_binds_vk_and_claim hBv
                  rw [hzk] at hlt
                  exact ⟨stmtDig, envBytes, claimsBytes, hdr, expectedVk, clBytes, expectedCl,
                    rfl, rfl, hCl, hBv, hzk, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩
            · cases hOk
        | _ => rw [hEnv] at hOk; cases hOk
      · simp only [↓reduceIte] at hOk ⊢
        unfold verifyProofModeAndEnvelope defaultTransitionProofVerifier at hOk
        dsimp only at hOk
        split at hOk; · cases hOk
        cases hEnv : evidence.proofEnvelope with
        | certiWhirF905 envBytes =>
          rw [hEnv] at hOk; dsimp only at hOk
          split at hOk; · cases hOk
          cases hDig : evidence.statementDigest with
          | error _ => rw [hDig] at hOk; cases hOk
          | ok stmtDig =>
            rw [hDig] at hOk; dsimp only at hOk
            split at hOk
            · rename_i hVer
              unfold verifyCertiWhirV2Transition at hVer
              split at hVer; · cases hVer
              cases hCl : transitionWhirClaimsBytes stmtDig with
              | error _ => rw [hCl] at hVer; cases hVer
              | ok claimsBytes =>
                rw [hCl] at hVer; dsimp only at hVer
                cases hBv : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
                    vk.hash claimsBytes envBytes with
                | error _ => rw [hBv] at hVer; cases hVer
                | ok hdr =>
                  rw [hBv] at hVer; dsimp only at hVer
                  have hzk : hdr.zk = true := beq_iff_eq.mp hVer
                  obtain ⟨hlt, hpin, ⟨expectedVk, hVkOpt, hVkEq⟩, ⟨clBytes, expectedCl, hClV7, hClOpt, hClEq⟩⟩ :=
                    Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_binds_vk_and_claim hBv
                  rw [hzk] at hlt
                  exact ⟨stmtDig, envBytes, claimsBytes, hdr, expectedVk, clBytes, expectedCl,
                    rfl, rfl, hCl, hBv, hzk, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩
            · cases hOk
        | _ => rw [hEnv] at hOk; cases hOk
    · intro expectZk vk isLocalOverlay zonePrefix evidence envBytes hEnv hBad
      apply isOk_false_of_forall_not_ok
      intro u hOk
      cases u
      have hVer : ∃ claimsBytes hdr expectedVk,
          Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes vk.hash claimsBytes envBytes = .ok hdr ∧
          Ix.Crypto.Blake2b512.Digest64.ofBytes? vk.hash = some expectedVk ∧
          hdr.innerVkDigest64 = expectedVk ∧
          Ix.Cert.Whir.isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true := by
        cases expectZk
        · simp only [Bool.false_eq_true, ↓reduceIte] at hOk hEnv
          unfold verifyProofModeAndEnvelope defaultTransitionProofVerifier at hOk
          dsimp only at hOk
          split at hOk; · cases hOk
          rw [hEnv] at hOk; dsimp only at hOk
          split at hOk; · cases hOk
          cases hDig : evidence.statementDigest with
          | error _ => rw [hDig] at hOk; cases hOk
          | ok stmtDig =>
            rw [hDig] at hOk; dsimp only at hOk
            split at hOk
            · rename_i hv
              unfold verifyCertiWhirV2Transition at hv
              split at hv; · cases hv
              cases hCl : transitionWhirClaimsBytes stmtDig with
              | error _ => rw [hCl] at hv; cases hv
              | ok claimsBytes =>
                rw [hCl] at hv; dsimp only at hv
                cases hBv : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
                    vk.hash claimsBytes envBytes with
                | error _ => rw [hBv] at hv; cases hv
                | ok hdr =>
                  obtain ⟨_, hpin, ⟨evk, hopt, heq⟩, _⟩ :=
                    Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_binds_vk_and_claim hBv
                  exact ⟨claimsBytes, hdr, evk, hBv, hopt, heq, hpin⟩
            · cases hOk
        · simp only [↓reduceIte] at hOk hEnv
          unfold verifyProofModeAndEnvelope defaultTransitionProofVerifier at hOk
          dsimp only at hOk
          split at hOk; · cases hOk
          rw [hEnv] at hOk; dsimp only at hOk
          split at hOk; · cases hOk
          cases hDig : evidence.statementDigest with
          | error _ => rw [hDig] at hOk; cases hOk
          | ok stmtDig =>
            rw [hDig] at hOk; dsimp only at hOk
            split at hOk
            · rename_i hv
              unfold verifyCertiWhirV2Transition at hv
              split at hv; · cases hv
              cases hCl : transitionWhirClaimsBytes stmtDig with
              | error _ => rw [hCl] at hv; cases hv
              | ok claimsBytes =>
                rw [hCl] at hv; dsimp only at hv
                cases hBv : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
                    vk.hash claimsBytes envBytes with
                | error _ => rw [hBv] at hv; cases hv
                | ok hdr =>
                  obtain ⟨_, hpin, ⟨evk, hopt, heq⟩, _⟩ :=
                    Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_binds_vk_and_claim hBv
                  exact ⟨claimsBytes, hdr, evk, hBv, hopt, heq, hpin⟩
            · cases hOk
      obtain ⟨claimsBytes, hdr, evk, hBv, hopt, heq, hpin⟩ := hVer
      rcases hBad with hv1 | hbig | hunpin
      · have hr := Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_rejects_v1_stub
          vk.hash claimsBytes envBytes hv1
        rw [hBv] at hr; cases hr
      · have hr := Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_rejects_oversized
          vk.hash claimsBytes envBytes hbig
        rw [hBv] at hr; cases hr
      · have hf := hunpin evk hopt
        rw [heq] at hpin; rw [hpin] at hf; cases hf
  · intro expectedMode isLocalOverlay zonePrefix evidence verifier hZero
    cases expectedMode with
    | localFuelBounded _ => simp [TransitionProofMode.vkDigest?] at hZero
    | evalClaimStark vk =>
      simp [TransitionProofMode.vkDigest?] at hZero; subst hZero
      unfold verifyProofModeAndEnvelope
      simp [addr_beq_self, Except.isOk, Except.toBool]
    | certiWhirF904 vk =>
      simp [TransitionProofMode.vkDigest?] at hZero; subst hZero
      unfold verifyProofModeAndEnvelope
      simp [addr_beq_self, Except.isOk, Except.toBool]
    | certiWhirF905 vk =>
      simp [TransitionProofMode.vkDigest?] at hZero; subst hZero
      unfold verifyProofModeAndEnvelope
      simp [addr_beq_self, Except.isOk, Except.toBool]

/-- **Theorem 7e (`notary_programmable_rejects_rollback_and_detects_equivocation`):**
    1. Blind `ixde-notary` refuses ANY rollback (`proposed.epochSeq ≤ latest.latestEpochSeq`)
       on a programmable `.custom` zone, leaving `st` unchanged and returning
       `.conflict409 latest.latestCheckpoint`!
    2. Missing `ZoneTransitionEvidence` (`none`) on a programmable `.custom` zone NEVER advances
       `NotaryState` and NEVER returns `.ok200`!
    3. Client HWM rejects rollback AND detects notary equivocation on programmable zone
       `EA 07` checkpoints with a self-verifying `EquivocationFraudProof` (`fp.verify verifyPq = true`)! -/
theorem notary_programmable_rejects_rollback_and_detects_equivocation :
    (∀ (st : NotaryState) (proposed : EpochCheckpointV1) (evidence? : Option ZoneTransitionEvidence)
       (verifyZone : PqSigVerifier) (proofVerifier : TransitionProofVerifier)
       (signFn : NotarySigner) (binding : ProgrammableZoneBinding)
       (fnAddr : Address) (mode : TransitionProofMode)
       (latest : NotaryRow) (propDig : Address) (allowGen : Bool) (fq? : Option Address),
      st.findZonePolicy? proposed.zoneAid = some binding →
      binding.transitionPolicy = .custom fnAddr mode →
      st.hasValidNotaryIdentity = true →
      (proposed.version = 0x0006 ∨ proposed.version = 0x0100) →
      st.verifyZoneSubmissionAuth proposed verifyZone = .ok () →
      proposed.signingDigest = .ok propDig →
      st.findRow? proposed.zoneAid = some latest →
      proposed.epochSeq ≤ latest.latestEpochSeq →
      ∃ reason, st.submitProgrammableCheckpoint proposed evidence? verifyZone proofVerifier
          signFn allowGen fq? = (st, .conflict409 latest.latestCheckpoint reason)) ∧
    (∀ (st : NotaryState) (proposed : EpochCheckpointV1)
       (verifyZone : PqSigVerifier) (proofVerifier : TransitionProofVerifier)
       (signFn : NotarySigner) (binding : ProgrammableZoneBinding)
       (fnAddr : Address) (mode : TransitionProofMode) (allowGen : Bool) (fq? : Option Address),
      st.findZonePolicy? proposed.zoneAid = some binding →
      binding.transitionPolicy = .custom fnAddr mode →
      (st.submitProgrammableCheckpoint proposed none verifyZone proofVerifier
          signFn allowGen fq?).1 = st ∧
      match (st.submitProgrammableCheckpoint proposed none verifyZone proofVerifier
          signFn allowGen fq?).2 with
      | .ok200 _ => False
      | _ => True) ∧
    (∀ (tbl : ClientHwmTable) (cp : EpochCheckpointV1) (verifyPq : PqSigVerifier)
       (notaryAid cpAddr : Address) (prev : ClientHwmEntry),
      EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp = some notaryAid →
      cp.address = .ok cpAddr →
      tbl.find? cp.zoneAid = some prev →
      notaryAid = prev.notaryAid →
      (cp.epochSeq < prev.seenEpoch →
        tbl.checkAndAdvance cp verifyPq = .rejectedRollback prev.seenEpoch cp.epochSeq) ∧
      (EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq prev.checkpoint = some notaryAid →
       prev.checkpoint.zoneAid = cp.zoneAid →
       prev.checkpoint.epochSeq = prev.seenEpoch →
       cp.epochSeq = prev.seenEpoch →
       cp.stateRoot ≠ prev.checkpoint.stateRoot →
       tbl.checkAndAdvance cp verifyPq = .equivocationDetected { cp1 := prev.checkpoint, cp2 := cp } ∧
       ({ cp1 := prev.checkpoint, cp2 := cp } : EquivocationFraudProof).verify verifyPq = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st proposed evidence? verifyZone proofVerifier signFn binding fnAddr mode
      latest propDig allowGen fq? hPol hCust hId hVer hAuth hDig hRow hLe
    unfold NotaryState.submitProgrammableCheckpoint
    rcases hVer with hv | hv <;> simp [hPol, hCust, hId, hv, hAuth, hDig, hRow, hLe]
  · intro st proposed verifyZone proofVerifier signFn binding fnAddr mode allowGen fq? hPol hCust
    unfold NotaryState.submitProgrammableCheckpoint
    simp only [hPol, hCust]
    split; · exact ⟨rfl, trivial⟩
    split; · exact ⟨rfl, trivial⟩
    cases st.verifyZoneSubmissionAuth proposed verifyZone with
    | error _ => exact ⟨rfl, trivial⟩
    | ok u =>
      cases u; dsimp only
      cases proposed.signingDigest with
      | error _ => exact ⟨rfl, trivial⟩
      | ok _ =>
        dsimp only
        cases st.findRow? proposed.zoneAid with
        | none =>
          dsimp only
          by_cases h1 : (!allowGen && proposed.epochSeq != 1) = true
          · simp [h1]
          · simp only [h1]
            by_cases h2 : (proposed.epochSeq == 0) = true
            · simp [h2]
            · simp only [h2]
              by_cases h3 : proposed.prevCheckpoint.isSome = true
              · simp [h3]
              · simp [h3]
        | some latest =>
          dsimp only
          by_cases h1 : proposed.epochSeq ≤ latest.latestEpochSeq
          · simp [h1]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (proposed.epochSeq.toNat != latest.latestEpochSeq.toNat + 1) = true
            · simp [h2]
            · simp only [h2]
              by_cases h3 : (proposed.prevCheckpoint != some latest.latestCheckpointAddr) = true
              · simp [h3]
              · simp only [h3]
                by_cases h4 : (proposed.genesisStateRoot != latest.latestCheckpoint.genesisStateRoot) = true
                · simp [h4]
                · simp [h4]
  · intro tbl cp verifyPq notaryAid cpAddr prev hSig hAddr hPrev hSameN
    refine ⟨?_, ?_⟩
    · intro hLt
      exact notary_rejects_rollback_and_detects_equivocation.2.1
        tbl cp verifyPq notaryAid cpAddr prev hSig hAddr hPrev hSameN hLt
    · intro hSigPrev hZone hPrevEp hEqEp hDiffRoot
      exact notary_rejects_rollback_and_detects_equivocation.2.2
        tbl cp verifyPq notaryAid cpAddr prev hSig hSigPrev hAddr hPrev hSameN hZone hPrevEp hEqEp hDiffRoot

/-! ### Codec Round-Trip Lemmas & Theorem 7f (`codec_roundtrip_transition_policy`) -/

private theorem decBool_encBool (b : Bool) (rest : List UInt8) :
    decBool (encBool b ++ rest) = some (b, rest) := by
  cases b <;> rfl

private theorem decAddr64_encAddr64 (a : Address) (bs rest : List UInt8)
    (h : encAddr64 a = .ok bs) :
    decAddr64 (bs ++ rest) = some (a, rest) := by
  unfold encAddr64 at h
  by_cases hSz : a.hash.size = 64
  · simp only [hSz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h
    unfold decAddr64
    have hLen : a.hash.data.toList.length = 64 := hSz
    have hTk := takeBytesAux_exact a.hash.data.toList rest []
    rw [hLen] at hTk
    simp only [List.reverse_nil, List.nil_append] at hTk
    rw [hTk]
  · have hBne : (a.hash.size != 64) = true := by simp [bne, hSz]
    simp [hBne] at h

private theorem decBytes_encBytes (b : ByteArray) (bs rest : List UInt8)
    (h : encBytes b = .ok bs) :
    decBytes (bs ++ rest) = some (b, rest) := by
  unfold encBytes at h
  by_cases hGe : b.size ≥ UInt32.size
  · simp [hGe] at h
  · simp only [hGe, ↓reduceIte, Except.ok.injEq] at h
    subst h
    unfold decBytes
    rw [List.append_assoc, decU32LE_encU32LE]
    dsimp only
    have hLt : b.size < UInt32.size := by omega
    have hToNat : (UInt32.ofNat b.size).toNat = b.size := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    rw [hToNat]
    have hLen : b.data.toList.length = b.size := rfl
    have hTk := takeBytesAux_exact b.data.toList rest []
    rw [hLen] at hTk
    simp only [List.reverse_nil, List.nil_append] at hTk
    rw [hTk]

private theorem decOpt_encOpt {α : Type}
    (enc : α → Except String (List UInt8))
    (dec : List UInt8 → Option (α × List UInt8))
    (hRt : ∀ a bs rest, enc a = .ok bs → dec (bs ++ rest) = some (a, rest))
    (x : Option α) (bs rest : List UInt8)
    (h : encOpt enc x = .ok bs) :
    decOpt dec (bs ++ rest) = some (x, rest) := by
  cases x with
  | none =>
    simp only [encOpt, Except.ok.injEq] at h
    subst h; rfl
  | some a =>
    unfold encOpt at h
    dsimp only at h
    cases he : enc a with
    | error _ => rw [he] at h; cases h
    | ok aBs =>
      rw [he] at h
      simp only [Except.map, Except.ok.injEq] at h
      subst h
      simp only [List.cons_append, decOpt, Option.map]
      rw [hRt a aBs rest he]

private theorem decOpt_encOptTotal {α : Type}
    (enc : α → List UInt8)
    (dec : List UInt8 → Option (α × List UInt8))
    (hRt : ∀ a rest, dec (enc a ++ rest) = some (a, rest))
    (x : Option α) (rest : List UInt8) :
    decOpt dec (encOptTotal enc x ++ rest) = some (x, rest) := by
  cases x with
  | none => rfl
  | some a =>
    simp only [encOptTotal, List.cons_append, decOpt, Option.map, hRt a rest]

private theorem decSecurityLevel_encSecurityLevel (s : SecurityLevel) :
    decSecurityLevel (encSecurityLevel s) = some s := by
  cases s <;> rfl

private theorem governanceMode_roundtrip (g : GovernanceMode) (rest : List UInt8) :
    GovernanceMode.decodeBytes (g.encodeBytes ++ rest) = some (g, rest) := by
  cases g with
  | governanceClawback tl =>
    simp only [GovernanceMode.encodeBytes, List.cons_append, GovernanceMode.decodeBytes,
      Option.map, decU64LE_encU64LE]
  | parentRevocable => rfl
  | irrevocable => rfl

private theorem subtreePredicate_roundtrip (p : SubtreePredicate) (bs rest : List UInt8)
    (h : p.encodeBytes = .ok bs) :
    SubtreePredicate.decodeBytes (bs ++ rest) = some (p, rest) := by
  cases p with
  | any =>
    simp only [SubtreePredicate.encodeBytes, Except.ok.injEq] at h
    subst h; rfl
  | requireCheck zs unc sec =>
    simp only [SubtreePredicate.encodeBytes, Except.ok.injEq] at h
    subst h
    simp only [List.cons_append, List.nil_append, List.append_assoc, SubtreePredicate.decodeBytes,
      bind, Option.bind, pure]
    rw [decBool_encBool]
    dsimp only
    rw [decBool_encBool]
    dsimp only
    simp [decU8, decSecurityLevel_encSecurityLevel]
  | requireEval d? =>
    unfold SubtreePredicate.encodeBytes at h
    dsimp only at h
    cases he : encOpt encAddr64 d? with
    | error _ => rw [he] at h; cases h
    | ok dBs =>
      rw [he] at h
      simp only [Except.map, Except.ok.injEq] at h
      subst h
      simp only [List.cons_append, SubtreePredicate.decodeBytes, Option.map]
      rw [decOpt_encOpt encAddr64 decAddr64 decAddr64_encAddr64 d? dBs rest he]
  | requireCompile vs =>
    simp only [SubtreePredicate.encodeBytes, Except.ok.injEq] at h
    subst h
    simp only [List.cons_append, SubtreePredicate.decodeBytes, Option.map, decBool_encBool]
  | requireAuthorityOnly =>
    simp only [SubtreePredicate.encodeBytes, Except.ok.injEq] at h
    subst h; rfl
  | requireCustom a =>
    unfold SubtreePredicate.encodeBytes at h
    dsimp only at h
    cases he : encAddr64 a with
    | error _ => rw [he] at h; cases h
    | ok aBs =>
      rw [he] at h
      simp only [Except.map, Except.ok.injEq] at h
      subst h
      simp only [List.cons_append, SubtreePredicate.decodeBytes, Option.map]
      rw [decAddr64_encAddr64 a aBs rest he]

private theorem transitionProofMode_roundtrip (m : TransitionProofMode) (bs rest : List UInt8)
    (h : m.encodeBytes = .ok bs) :
    TransitionProofMode.decodeBytes (bs ++ rest) = some (m, rest) := by
  cases m with
  | evalClaimStark vk =>
    unfold TransitionProofMode.encodeBytes at h
    dsimp only at h
    cases he : encAddr64 vk with
    | error _ => rw [he] at h; cases h
    | ok vBs =>
      rw [he] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp only [List.cons_append, TransitionProofMode.decodeBytes, Option.map]
      rw [decAddr64_encAddr64 vk vBs rest he]
  | certiWhirF904 vk =>
    unfold TransitionProofMode.encodeBytes at h
    dsimp only at h
    cases he : encAddr64 vk with
    | error _ => rw [he] at h; cases h
    | ok vBs =>
      rw [he] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp only [List.cons_append, TransitionProofMode.decodeBytes, Option.map]
      rw [decAddr64_encAddr64 vk vBs rest he]
  | certiWhirF905 vk =>
    unfold TransitionProofMode.encodeBytes at h
    dsimp only at h
    cases he : encAddr64 vk with
    | error _ => rw [he] at h; cases h
    | ok vBs =>
      rw [he] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp only [List.cons_append, TransitionProofMode.decodeBytes, Option.map]
      rw [decAddr64_encAddr64 vk vBs rest he]
  | localFuelBounded maxFuel =>
    unfold TransitionProofMode.encodeBytes at h
    dsimp only at h
    by_cases hGe : maxFuel ≥ UInt64.size
    · simp [hGe] at h
    · simp only [hGe, ↓reduceIte, Except.ok.injEq] at h; subst h
      have hLt : maxFuel < UInt64.size := by omega
      have hToNat : (UInt64.ofNat maxFuel).toNat = maxFuel := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      simp only [List.cons_append, TransitionProofMode.decodeBytes, Option.map,
        decU64LE_encU64LE, hToNat]

private theorem transitionPolicy_roundtrip (p : TransitionPolicy) (bs rest : List UInt8)
    (h : p.encodeBytes = .ok bs) :
    TransitionPolicy.decodeBytes (bs ++ rest) = some (p, rest) := by
  cases p with
  | builtinAuth =>
    simp only [TransitionPolicy.encodeBytes, Except.ok.injEq] at h; subst h; rfl
  | custom fnAddr mode =>
    unfold TransitionPolicy.encodeBytes at h
    dsimp only at h
    obtain ⟨fBs, hF, h1⟩ := except_bind_ok_inv h
    obtain ⟨mBs, hM, h2⟩ := except_bind_ok_inv h1
    simp only [pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    simp only [List.cons_append, List.append_assoc, TransitionPolicy.decodeBytes,
      bind, Option.bind, pure]
    rw [decAddr64_encAddr64 fnAddr fBs (mBs ++ rest) hF]
    dsimp only
    rw [transitionProofMode_roundtrip mode mBs rest hM]

private theorem delegationCovenant_roundtrip (c : DelegationCovenant) (bs rest : List UInt8)
    (h : c.encodeBytes = .ok bs) :
    DelegationCovenant.decodeBytes (bs ++ rest) = some (c, rest) := by
  unfold DelegationCovenant.encodeBytes at h
  obtain ⟨baseBs, hBase, h1⟩ := except_bind_ok_inv h
  obtain ⟨tpBs, hTp, h2⟩ := except_bind_ok_inv h1
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  subst h2
  unfold DelegationCovenant.encodeBaseBytes at hBase
  obtain ⟨spBs, hSp, hB2⟩ := except_bind_ok_inv hBase
  simp only [pure, Except.pure, Except.ok.injEq] at hB2
  subst hB2
  unfold DelegationCovenant.decodeBytes DelegationCovenant.decodeBaseBytes
  simp only [List.append_assoc, bind, Option.bind, pure]
  rw [governanceMode_roundtrip c.governanceMode]
  dsimp only
  rw [subtreePredicate_roundtrip c.subtreePredicate spBs _ hSp]
  dsimp only
  rw [decBool_encBool]
  dsimp only
  rw [decBool_encBool]
  dsimp only
  rw [decOpt_encOptTotal encU64LE decU64LE decU64LE_encU64LE]
  dsimp only
  rw [transitionPolicy_roundtrip c.transitionPolicy tpBs rest hTp]

private theorem transitionProofEnvelope_roundtrip (e : TransitionProofEnvelope) (bs rest : List UInt8)
    (h : e.encodeBytes = .ok bs) :
    TransitionProofEnvelope.decodeBytes (bs ++ rest) = some (e, rest) := by
  cases e with
  | evalClaimStark raw =>
    unfold TransitionProofEnvelope.encodeBytes at h
    dsimp only at h
    cases he : encBytes raw with
    | error _ => rw [he] at h; cases h
    | ok rBs =>
      rw [he] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp only [List.cons_append, TransitionProofEnvelope.decodeBytes, Option.map]
      rw [decBytes_encBytes raw rBs rest he]
  | certiWhirF904 raw =>
    unfold TransitionProofEnvelope.encodeBytes at h
    dsimp only at h
    cases he : encBytes raw with
    | error _ => rw [he] at h; cases h
    | ok rBs =>
      rw [he] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp only [List.cons_append, TransitionProofEnvelope.decodeBytes, Option.map]
      rw [decBytes_encBytes raw rBs rest he]
  | certiWhirF905 raw =>
    unfold TransitionProofEnvelope.encodeBytes at h
    dsimp only at h
    cases he : encBytes raw with
    | error _ => rw [he] at h; cases h
    | ok rBs =>
      rw [he] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp only [List.cons_append, TransitionProofEnvelope.decodeBytes, Option.map]
      rw [decBytes_encBytes raw rBs rest he]
  | localExecutionTrace w fuelUsed =>
    unfold TransitionProofEnvelope.encodeBytes at h
    dsimp only at h
    by_cases hGe : fuelUsed ≥ UInt64.size
    · simp [hGe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hGe, ↓reduceIte] at h
      obtain ⟨wBs, hW, h2⟩ := except_bind_ok_inv h
      simp only [pure, Except.pure, Except.ok.injEq] at h2
      subst h2
      have hLt : fuelUsed < UInt64.size := by omega
      have hToNat : (UInt64.ofNat fuelUsed).toNat = fuelUsed := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      simp only [List.cons_append, List.append_assoc, TransitionProofEnvelope.decodeBytes,
        bind, Option.bind, pure]
      rw [decBytes_encBytes w wBs _ hW]
      dsimp only
      rw [decU64LE_encU64LE]
      dsimp only
      rw [hToNat]

private theorem stripTagHeader_ixnsDelegationProof (body : List UInt8) :
    stripTagHeader .ixnsDelegationProof
      (ByteArray.mk (encTagHeader .ixnsDelegationProof ++ body).toArray) = .ok body := by
  have hHdr : encTagHeader .ixnsDelegationProof = [0xF8, 0x21] := rfl
  rw [hHdr]
  unfold stripTagHeader
  let arr : ByteArray := ByteArray.mk (([0xF8, 0x21] : List UInt8) ++ body).toArray
  have hArr : arr.size = body.length + 2 := by
    simp [arr, ByteArray.size]
  have h0 : 0 < arr.size := by omega
  have h1 : 1 < arr.size := by omega
  have hb0 : arr[0]'h0 = 0xF8 := rfl
  have hb1 : arr[1]'h1 = 0x21 := rfl
  have hPeek : Ix.TagRegistry.peekHeader arr false =
      .ok ⟨.ixnsDelegationProof, none, 2, none⟩ := by
    unfold Ix.TagRegistry.peekHeader
    rw [dite_eq_left h0]
    dsimp only
    rw [hb0]
    have hc0 : Ix.TagRegistry.isFrozenCoreNibble (0xF8 : UInt8) = false := by decide
    have hc1 : (0xE0 ≤ (0xF8 : UInt8) && (0xF8 : UInt8) ≤ 0xE7) = false := by decide
    have hc2 : (0xF0 ≤ (0xF8 : UInt8) && (0xF8 : UInt8) ≤ 0xF7) = false := by decide
    have hc3 : ((0xF8 : UInt8) == 0xE8) = false := by decide
    have hc4 : ((0xF8 : UInt8) == 0xE9) = false := by decide
    have hc5 : ((0xF8 : UInt8) == 0xEA) = false := by decide
    have hc6 : ((0xF8 : UInt8) == 0xEB) = false := by decide
    have hc7 : ((0xF8 : UInt8) == 0xF8) = true := by decide
    have hc8 : ((0x21 : UInt8) == 0x00) = false := by decide
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, Bool.false_eq_true, Bool.false_or,
      Bool.true_or, Bool.or_true, Bool.false_and, ↓reduceIte, dite_eq_left h1, hb1,
      Ix.TagRegistry.decodeF8?, Ix.TagRegistry.ObjectTag.isTestOnly,
      Ix.TagRegistry.ObjectTag.carriesIxVersion, Ix.TagRegistry.ObjectTag.bank,
      Ix.TagRegistry.ObjectTag.securityLevel?,
      Ix.TagRegistry.ObjectTag.toCryptoPayloadTag?, Option.map]
  have hArrEq : ByteArray.mk (([0xF8, 0x21] : List UInt8) ++ body).toArray = arr := rfl
  have hTagSelf : (ObjectTag.ixnsDelegationProof != ObjectTag.ixnsDelegationProof) = false := by decide
  rw [hArrEq, hPeek]
  dsimp only
  rw [hTagSelf]
  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  have hExt : arr.extract 2 arr.size = ByteArray.mk body.toArray := by
    apply ByteArray.ext
    apply Array.ext
    · have hs : (arr.extract 2 arr.size).size = body.length := by
        rw [ByteArray.size_extract, hArr]; omega
      exact hs
    · intro i hi1 hi2
      have hiB : i < body.length := by simpa using hi2
      have hiExt : i < (arr.extract 2 arr.size).size := hi1
      have hge : (arr.extract 2 arr.size)[i]'hiExt = arr[2 + i]'(by omega) := by
        simp [ByteArray.getElem_extract]
      have hIdx : arr[2 + i]'(by omega) = body[i]'hiB := by
        have h2i : 2 + i = (i + 1) + 1 := by omega
        change (([0xF8, 0x21] : List UInt8) ++ body).toArray[2 + i]'(by simp; omega) = body.toArray[i]'hi2
        simp [h2i]
      exact hge.trans hIdx
  rw [hExt]

private theorem forIn_push_loop (orig : List UInt8) (ys : List UInt8)
    (hmem : ∃ bs, bs ++ ys = orig) (acc : Array UInt8) :
    (List.forIn'.loop orig (fun b _ r => (pure (ForInStep.yield (r.push b)) : Except String (ForInStep (Array UInt8)))) ys acc hmem) =
      .ok (acc ++ ys.toArray) := by
  induction ys generalizing acc with
  | nil =>
    simp [List.forIn'.loop, pure, Except.pure]
  | cons b rest ih =>
    simp only [List.forIn'.loop, bind, Except.bind]
    have hmem' : ∃ bs, bs ++ rest = orig := by
      rcases hmem with ⟨p, hp⟩
      exact ⟨p ++ [b], by simpa [List.append_assoc] using hp⟩
    have hStep := ih hmem' (acc.push b)
    change List.forIn'.loop orig (fun b _ r => pure (ForInStep.yield (r.push b))) rest (acc.push b) hmem' = _
    rw [hStep]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem encList_loop_spec {α : Type} (f : α → Except String (List UInt8))
    (dec : List UInt8 → Option (α × List UInt8))
    (hRt : ∀ a bs rest, f a = .ok bs → dec (bs ++ rest) = some (a, rest))
    (orig : List α) (xs : List α) (hmem : ∃ bs, bs ++ xs = orig)
    (acc : Array UInt8) (out : Array UInt8)
    (h : List.forIn'.loop orig (fun x _ r => do
            let enc ← f x
            let mut a := r
            for b in enc do a := a.push b
            pure (ForInStep.yield a)) xs acc hmem = .ok out) :
    ∃ tail, out.toList = acc.toList ++ tail ∧
      ∀ rest accDec, decListN dec xs.length (tail ++ rest) accDec = some (accDec.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.forIn'.loop, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], by simp, fun rest accDec => by simp [decListN]⟩
  | cons x restXs ih =>
    simp only [List.forIn'.loop] at h
    cases hfx : f x with
    | error _ => rw [hfx] at h; simp [bind, Except.bind] at h
    | ok xBs =>
      rw [hfx] at h
      simp only [bind, Except.bind, forIn, forIn', List.forIn'] at h
      have hPush := forIn_push_loop xBs xBs ⟨[], rfl⟩ acc
      rw [hPush] at h
      simp only [pure, Except.pure] at h
      have hmem' : ∃ bs, bs ++ restXs = orig := by
        rcases hmem with ⟨p, hp⟩
        exact ⟨p ++ [x], by simpa [List.append_assoc] using hp⟩
      obtain ⟨tail, hOut, hDec⟩ := ih hmem' (acc ++ xBs.toArray) h
      refine ⟨xBs ++ tail, ?_, ?_⟩
      · rw [hOut]; simp [List.append_assoc]
      · intro rest accDec
        simp only [List.length_cons, List.append_assoc, decListN]
        rw [hRt x xBs (tail ++ rest) hfx]
        dsimp only
        rw [hDec rest (x :: accDec)]
        simp [List.reverse_cons, List.append_assoc]

private theorem decList_encList {α : Type} (f : α → Except String (List UInt8))
    (dec : List UInt8 → Option (α × List UInt8))
    (hRt : ∀ a bs rest, f a = .ok bs → dec (bs ++ rest) = some (a, rest))
    (xs : List α) (bs rest : List UInt8)
    (h : encList f xs = .ok bs) :
    decList dec (bs ++ rest) = some (xs, rest) := by
  unfold encList at h
  by_cases hGe : xs.length ≥ UInt32.size
  · simp [hGe, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hGe, ↓reduceIte] at h
    obtain ⟨out, hOutOk, hRet⟩ := except_bind_ok_inv h
    simp only [pure, Except.pure, Except.ok.injEq] at hRet
    subst hRet
    simp only [forIn, forIn', List.forIn'] at hOutOk
    obtain ⟨tail, hTail, hDecN⟩ := encList_loop_spec f dec hRt xs xs ⟨[], rfl⟩ #[] out hOutOk
    simp only [List.nil_append] at hTail
    rw [hTail]
    unfold decList
    rw [List.append_assoc, decU32LE_encU32LE]
    dsimp only
    have hLt : xs.length < UInt32.size := by omega
    have hToNat : (UInt32.ofNat xs.length).toNat = xs.length := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    rw [hToNat, hDecN rest []]
    rfl

private theorem string_fromUTF8_toUTF8 (s : String) :
    String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8? String.toUTF8
  simp [s.isValidUTF8]

private theorem nameSegment_roundtrip (seg : NameSegment) (bs rest : List UInt8)
    (h : seg.encodeBytes = .ok bs) :
    NameSegment.decodeBytes (bs ++ rest) = some (seg, rest) := by
  cases seg with
  | num n =>
    simp only [NameSegment.encodeBytes, Except.ok.injEq] at h; subst h
    exact (NameSegment.decodeBytes_encodeBytes_num n rest).2
  | str s =>
    unfold NameSegment.encodeBytes encStr at h
    dsimp only at h
    cases he : encBytes s.toUTF8 with
    | error _ => rw [he] at h; cases h
    | ok sBs =>
      rw [he] at h; simp only [Except.map, Except.ok.injEq] at h; subst h
      simp only [List.cons_append, NameSegment.decodeBytes, Option.map, decStr]
      rw [decBytes_encBytes s.toUTF8 sBs rest he]
      dsimp only
      rw [string_fromUTF8_toUTF8]

private theorem nsName_roundtrip (n : NsName) (bs rest : List UInt8)
    (h : n.encodeBytes = .ok bs) :
    NsName.decodeBytes (bs ++ rest) = some (n, rest) := by
  unfold NsName.decodeBytes Option.map
  rw [decList_encList NameSegment.encodeBytes NameSegment.decodeBytes nameSegment_roundtrip n.segs bs rest h]

private theorem transitionCtx_roundtrip (ctx : TransitionCtx) (bs rest : List UInt8)
    (h : ctx.encodeBytes = .ok bs) :
    TransitionCtx.decodeBytes (bs ++ rest) = some (ctx, rest) := by
  unfold TransitionCtx.encodeBytes at h
  obtain ⟨pzBs, hPz, h1⟩ := except_bind_ok_inv h
  obtain ⟨pcBs, hPc, h2⟩ := except_bind_ok_inv h1
  obtain ⟨fqBs, hFq, h3⟩ := except_bind_ok_inv h2
  obtain ⟨prBs, hPr, h4⟩ := except_bind_ok_inv h3
  obtain ⟨pfBs, hPf, h5⟩ := except_bind_ok_inv h4
  simp only [pure, Except.pure, Except.ok.injEq] at h5
  subst h5
  unfold TransitionCtx.decodeBytes
  simp only [List.append_assoc, bind, Option.bind, pure]
  rw [decAddr64_encAddr64 ctx.parentZoneAid pzBs _ hPz]
  dsimp only
  rw [decU64LE_encU64LE]
  dsimp only
  rw [decAddr64_encAddr64 ctx.parentCheckpointAddr pcBs _ hPc]
  dsimp only
  rw [decOpt_encOpt encAddr64 decAddr64 decAddr64_encAddr64 ctx.parentForcedQueueRoot fqBs _ hFq]
  dsimp only
  rw [subtreePredicate_roundtrip ctx.inheritedPredicate prBs _ hPr]
  dsimp only
  rw [nsName_roundtrip ctx.zonePrefix pfBs rest hPf]

private theorem zoneTransitionEvidence_roundtrip (ev : ZoneTransitionEvidence) (bs rest : List UInt8)
    (h : ev.encodeBytes = .ok bs) :
    ZoneTransitionEvidence.decodeBytes (bs ++ rest) = some (ev, rest) := by
  unfold ZoneTransitionEvidence.encodeBytes at h
  obtain ⟨fnBs, hFn, h1⟩ := except_bind_ok_inv h
  obtain ⟨ctxBs, hCtx, h2⟩ := except_bind_ok_inv h1
  obtain ⟨oldBs, hOld, h3⟩ := except_bind_ok_inv h2
  obtain ⟨newBs, hNew, h4⟩ := except_bind_ok_inv h3
  obtain ⟨witBs, hWit, h5⟩ := except_bind_ok_inv h4
  obtain ⟨envBs, hEnv, h6⟩ := except_bind_ok_inv h5
  simp only [pure, Except.pure, Except.ok.injEq] at h6
  subst h6
  unfold ZoneTransitionEvidence.decodeBytes
  simp only [List.append_assoc, bind, Option.bind, pure]
  rw [decAddr64_encAddr64 ev.fnAddr fnBs _ hFn]
  dsimp only
  rw [transitionCtx_roundtrip ev.ctx ctxBs _ hCtx]
  dsimp only
  rw [decAddr64_encAddr64 ev.oldState oldBs _ hOld]
  dsimp only
  rw [decAddr64_encAddr64 ev.newState newBs _ hNew]
  dsimp only
  rw [decAddr64_encAddr64 ev.witnessHash witBs _ hWit]
  dsimp only
  rw [transitionProofEnvelope_roundtrip ev.proofEnvelope envBs rest hEnv]

private theorem pqSignature_roundtrip (s : PqSignature) (bs rest : List UInt8)
    (h : s.encodeBytes = .ok bs) :
    PqSignature.decodeBytes (bs ++ rest) = some (s, rest) := by
  unfold PqSignature.encodeBytes at h
  obtain ⟨kBs, hK, h1⟩ := except_bind_ok_inv h
  obtain ⟨sBs, hS, h2⟩ := except_bind_ok_inv h1
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  subst h2
  have hAlg : SigAlg.ofSubByte? s.alg.subByte = some s.alg := by
    cases s.alg <;> rfl
  have hVer : IxVersion.validateProduction IxVersion.current = .ok IxVersion.current := rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append, PqSignature.decodeBytes,
    hAlg, hVer]
  rw [decAddr64_encAddr64 s.signerKeyAddr kBs _ hK]
  dsimp only
  rw [decBytes_encBytes s.sigBytes sBs rest hS]

private theorem pendingClawback_roundtrip (pc : PendingClawback) (bs rest : List UInt8)
    (h : pc.encodeBytes = .ok bs) :
    PendingClawback.decodeBytes (bs ++ rest) = some (pc, rest) := by
  unfold PendingClawback.encodeBytes at h
  obtain ⟨pfxBs, hPfx, h1⟩ := except_bind_ok_inv h
  obtain ⟨justBs, hJust, h2⟩ := except_bind_ok_inv h1
  obtain ⟨ndBs, hNd, h3⟩ := except_bind_ok_inv h2
  obtain ⟨govBs, hGov, h4⟩ := except_bind_ok_inv h3
  obtain ⟨sigBs, hSig, h5⟩ := except_bind_ok_inv h4
  simp only [pure, Except.pure, Except.ok.injEq] at h5
  subst h5
  unfold PendingClawback.decodeBytes
  simp only [List.append_assoc, bind, Option.bind, pure]
  rw [nsName_roundtrip pc.targetPrefix pfxBs _ hPfx]
  dsimp only
  rw [decU64LE_encU64LE]
  dsimp only
  rw [decU64LE_encU64LE]
  dsimp only
  rw [decAddr64_encAddr64 pc.justificationHash justBs _ hJust]
  dsimp only
  rw [decOpt_encOpt encAddr64 decAddr64 decAddr64_encAddr64 pc.newDelegateAid ndBs _ hNd]
  dsimp only
  rw [decAddr64_encAddr64 pc.governanceQuorumAid govBs _ hGov]
  dsimp only
  rw [pqSignature_roundtrip pc.quorumSig sigBs rest hSig]

private theorem delegationCovenant_base_roundtrip (c : DelegationCovenant) (bs rest : List UInt8)
    (h : c.encodeBaseBytes = .ok bs) :
    DelegationCovenant.decodeBaseBytes (bs ++ rest) =
      some ({ c with transitionPolicy := .builtinAuth }, rest) := by
  unfold DelegationCovenant.encodeBaseBytes at h
  obtain ⟨spBs, hSp, h1⟩ := except_bind_ok_inv h
  simp only [pure, Except.pure, Except.ok.injEq] at h1
  subst h1
  unfold DelegationCovenant.decodeBaseBytes
  simp only [List.append_assoc, bind, Option.bind, pure]
  rw [governanceMode_roundtrip c.governanceMode]
  dsimp only
  rw [subtreePredicate_roundtrip c.subtreePredicate spBs _ hSp]
  dsimp only
  rw [decBool_encBool]
  dsimp only
  rw [decBool_encBool]
  dsimp only
  rw [decOpt_encOptTotal encU64LE decU64LE decU64LE_encU64LE]

private theorem stripTagHeader_ixnsDelegationClaim (body : List UInt8) :
    stripTagHeader .ixnsDelegationClaim
      (ByteArray.mk (encTagHeader .ixnsDelegationClaim ++ body).toArray) = .ok body := by
  have hHdr : encTagHeader .ixnsDelegationClaim = [0xE8, 0x21] := rfl
  rw [hHdr]
  unfold stripTagHeader
  let arr : ByteArray := ByteArray.mk (([0xE8, 0x21] : List UInt8) ++ body).toArray
  have hArr : arr.size = body.length + 2 := by
    simp [arr, ByteArray.size]
  have h0 : 0 < arr.size := by omega
  have h1 : 1 < arr.size := by omega
  have hb0 : arr[0]'h0 = 0xE8 := rfl
  have hb1 : arr[1]'h1 = 0x21 := rfl
  have hPeek : Ix.TagRegistry.peekHeader arr false =
      .ok ⟨.ixnsDelegationClaim, none, 2, none⟩ := by
    unfold Ix.TagRegistry.peekHeader
    rw [dite_eq_left h0]
    dsimp only
    rw [hb0]
    have hc0 : Ix.TagRegistry.isFrozenCoreNibble (0xE8 : UInt8) = false := by decide
    have hc1 : (0xE0 ≤ (0xE8 : UInt8) && (0xE8 : UInt8) ≤ 0xE7) = false := by decide
    have hc2 : (0xF0 ≤ (0xE8 : UInt8) && (0xE8 : UInt8) ≤ 0xF7) = false := by decide
    have hc3 : ((0xE8 : UInt8) == 0xE8) = true := by decide
    have hc4 : ((0x21 : UInt8) == 0x01) = false := by decide
    have hc5 : (0x06 ≤ (0x21 : UInt8) && (0x21 : UInt8) ≤ 0x0A) = false := by decide
    simp only [hc0, hc1, hc2, hc3, hc4, hc5, Bool.false_eq_true, Bool.true_or,
      Bool.false_and, ↓reduceIte, dite_eq_left h1, hb1,
      Ix.TagRegistry.decodeE8?, Ix.TagRegistry.ObjectTag.isTestOnly,
      Ix.TagRegistry.ObjectTag.carriesIxVersion, Ix.TagRegistry.ObjectTag.bank,
      Ix.TagRegistry.ObjectTag.securityLevel?,
      Ix.TagRegistry.ObjectTag.toCryptoPayloadTag?, Option.map]
  have hArrEq : ByteArray.mk (([0xE8, 0x21] : List UInt8) ++ body).toArray = arr := rfl
  have hTagSelf : (ObjectTag.ixnsDelegationClaim != ObjectTag.ixnsDelegationClaim) = false := by decide
  rw [hArrEq, hPeek]
  dsimp only
  rw [hTagSelf]
  simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
  have hExt : arr.extract 2 arr.size = ByteArray.mk body.toArray := by
    apply ByteArray.ext
    apply Array.ext
    · have hs : (arr.extract 2 arr.size).size = body.length := by
        rw [ByteArray.size_extract, hArr]; omega
      exact hs
    · intro i hi1 hi2
      have hiB : i < body.length := by simpa using hi2
      have hiExt : i < (arr.extract 2 arr.size).size := hi1
      have hge : (arr.extract 2 arr.size)[i]'hiExt = arr[2 + i]'(by omega) := by
        simp [ByteArray.getElem_extract]
      have hIdx : arr[2 + i]'(by omega) = body[i]'hiB := by
        have h2i : 2 + i = (i + 1) + 1 := by omega
        change (([0xE8, 0x21] : List UInt8) ++ body).toArray[2 + i]'(by simp; omega) = body.toArray[i]'hi2
        simp [h2i]
      exact hge.trans hIdx
  rw [hExt]

private theorem ixNSDelegationClaim_roundtrip (c : IxNSDelegationClaim) (raw : ByteArray)
    (hEnc : c.encodeCanonical = .ok raw) :
    IxNSDelegationClaim.decodeCanonical raw = .ok c := by
  unfold IxNSDelegationClaim.encodeCanonical at hEnc
  obtain ⟨pfxBs, hPfx, h1⟩ := except_bind_ok_inv hEnc
  obtain ⟨parBs, hPar, h2⟩ := except_bind_ok_inv h1
  obtain ⟨delBs, hDel, h3⟩ := except_bind_ok_inv h2
  obtain ⟨subBs, hSub, h4⟩ := except_bind_ok_inv h3
  obtain ⟨covBs, hCov, h5⟩ := except_bind_ok_inv h4
  obtain ⟨nextBs, hNext, h6⟩ := except_bind_ok_inv h5
  obtain ⟨cbBs, hCb, h7⟩ := except_bind_ok_inv h6
  cases hPol : c.covenant.transitionPolicy with
  | builtinAuth =>
    rw [hPol] at h7
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h7
    subst h7
    unfold IxNSDelegationClaim.decodeCanonical
    simp only [List.append_assoc]
    rw [stripTagHeader_ixnsDelegationClaim]
    simp only [bind, Except.bind]
    unfold finishDecode
    simp only [List.append_nil, Option.bind, pure]
    rw [nsName_roundtrip c.prefix_ pfxBs _ hPfx]
    dsimp only
    rw [decAddr64_encAddr64 c.parentAid parBs _ hPar]
    dsimp only
    rw [decAddr64_encAddr64 c.delegateAid delBs _ hDel]
    dsimp only
    rw [decAddr64_encAddr64 c.subspaceId subBs _ hSub]
    dsimp only
    rw [decU64LE_encU64LE]
    dsimp only
    rw [decU64LE_encU64LE]
    dsimp only
    rw [decOpt_encOptTotal encU64LE decU64LE decU64LE_encU64LE]
    dsimp only
    rw [decOpt_encOptTotal encU64LE decU64LE decU64LE_encU64LE]
    dsimp only
    rw [delegationCovenant_base_roundtrip c.covenant covBs _ hCov]
    dsimp only
    rw [decOpt_encOpt encAddr64 decAddr64 decAddr64_encAddr64 c.nextKeyDigest nextBs _ hNext]
    dsimp only
    have hCbDec := decOpt_encOpt PendingClawback.encodeBytes PendingClawback.decodeBytes pendingClawback_roundtrip c.pendingClawback cbBs [] hCb
    rw [List.append_nil] at hCbDec
    rw [hCbDec]
    dsimp only
    cases c with
    | mk pfx par del sub pseq vf vu rev cov nk cb =>
      cases cov with
      | mk gm sp asd alt mt tp =>
        simp only at hPol; subst hPol; rfl
  | custom fnAddr mode =>
    rw [hPol] at h7
    dsimp only at h7
    obtain ⟨tpTail, hTp, h8⟩ := except_bind_ok_inv h7
    simp only [pure, Except.pure, Except.ok.injEq] at h8
    subst h8
    unfold IxNSDelegationClaim.decodeCanonical
    simp only [List.append_assoc]
    rw [stripTagHeader_ixnsDelegationClaim]
    simp only [bind, Except.bind]
    unfold finishDecode
    simp only [Option.bind, pure]
    rw [nsName_roundtrip c.prefix_ pfxBs _ hPfx]
    dsimp only
    rw [decAddr64_encAddr64 c.parentAid parBs _ hPar]
    dsimp only
    rw [decAddr64_encAddr64 c.delegateAid delBs _ hDel]
    dsimp only
    rw [decAddr64_encAddr64 c.subspaceId subBs _ hSub]
    dsimp only
    rw [decU64LE_encU64LE]
    dsimp only
    rw [decU64LE_encU64LE]
    dsimp only
    rw [decOpt_encOptTotal encU64LE decU64LE decU64LE_encU64LE]
    dsimp only
    rw [decOpt_encOptTotal encU64LE decU64LE decU64LE_encU64LE]
    dsimp only
    rw [delegationCovenant_base_roundtrip c.covenant covBs _ hCov]
    dsimp only
    rw [decOpt_encOpt encAddr64 decAddr64 decAddr64_encAddr64 c.nextKeyDigest nextBs _ hNext]
    dsimp only
    rw [decOpt_encOpt PendingClawback.encodeBytes PendingClawback.decodeBytes pendingClawback_roundtrip c.pendingClawback cbBs _ hCb]
    dsimp only
    have hTpDec := transitionPolicy_roundtrip (.custom fnAddr mode) tpTail [] hTp
    rw [List.append_nil] at hTpDec
    unfold TransitionPolicy.encodeBytes at hTp
    obtain ⟨fBs, _, hTp1⟩ := except_bind_ok_inv hTp
    obtain ⟨mBs, _, hTp2⟩ := except_bind_ok_inv hTp1
    simp only [pure, Except.pure, Except.ok.injEq] at hTp2
    subst hTp2
    rw [hTpDec]
    cases c with
    | mk pfx par del sub pseq vf vu rev cov nk cb =>
      cases cov with
      | mk gm sp asd alt mt tp =>
        simp only at hPol; subst hPol; rfl

/-- **Theorem 7f (`codec_roundtrip_transition_policy`):**
    Exact canonical binary `.ixon` codec round-trip (ZERO JSON) for ALL Phase-2 programmable
    transition types AND Gate `G3`+Phase-2 `E8 21` `IxNSDelegationClaim` (`P2-8`):
    1. `TransitionProofMode.decodeBytes (bs ++ rest) = some (m, rest)`
    2. `TransitionPolicy.decodeBytes (bs ++ rest) = some (p, rest)` AND
       `TransitionPolicy.decodeCanonical (← p.encodeCanonical) = .ok p`
    3. `DelegationCovenant.decodeBytes (bs ++ rest) = some (c, rest)`
    4. `TransitionCtx.decodeBytes (bs ++ rest) = some (ctx, rest)` AND
       `TransitionCtx.decodeCanonical (← ctx.encodeCanonical) = .ok ctx`
    5. `ZoneTransitionEvidence.decodeBytes (bs ++ rest) = some (ev, rest)` AND
       `ZoneTransitionEvidence.decodeCanonical (← ev.encodeCanonical) = .ok ev`
    6. `IxNSDelegationClaim.decodeCanonical (← c.encodeCanonical) = .ok c` (both `.builtinAuth`
       and `.custom` `E8 21` delegations)! -/
theorem codec_roundtrip_transition_policy :
    (∀ (m : TransitionProofMode) (bs rest : List UInt8),
      m.encodeBytes = .ok bs → TransitionProofMode.decodeBytes (bs ++ rest) = some (m, rest)) ∧
    (∀ (p : TransitionPolicy) (bs rest : List UInt8),
      p.encodeBytes = .ok bs → TransitionPolicy.decodeBytes (bs ++ rest) = some (p, rest)) ∧
    (∀ (p : TransitionPolicy) (raw : ByteArray),
      p.encodeCanonical = .ok raw → TransitionPolicy.decodeCanonical raw = .ok p) ∧
    (∀ (c : DelegationCovenant) (bs rest : List UInt8),
      c.encodeBytes = .ok bs → DelegationCovenant.decodeBytes (bs ++ rest) = some (c, rest)) ∧
    (∀ (ctx : TransitionCtx) (bs rest : List UInt8),
      ctx.encodeBytes = .ok bs → TransitionCtx.decodeBytes (bs ++ rest) = some (ctx, rest)) ∧
    (∀ (ctx : TransitionCtx) (raw : ByteArray),
      ctx.encodeCanonical = .ok raw → TransitionCtx.decodeCanonical raw = .ok ctx) ∧
    (∀ (ev : ZoneTransitionEvidence) (bs rest : List UInt8),
      ev.encodeBytes = .ok bs → ZoneTransitionEvidence.decodeBytes (bs ++ rest) = some (ev, rest)) ∧
    (∀ (ev : ZoneTransitionEvidence) (raw : ByteArray),
      ev.encodeCanonical = .ok raw → ZoneTransitionEvidence.decodeCanonical raw = .ok ev) ∧
    (∀ (c : IxNSDelegationClaim) (raw : ByteArray),
      c.encodeCanonical = .ok raw → IxNSDelegationClaim.decodeCanonical raw = .ok c) := by
  refine ⟨transitionProofMode_roundtrip, transitionPolicy_roundtrip, ?_,
          delegationCovenant_roundtrip, transitionCtx_roundtrip, ?_,
          zoneTransitionEvidence_roundtrip, ?_, ixNSDelegationClaim_roundtrip⟩
  · intro p raw hEnc
    unfold TransitionPolicy.encodeCanonical at hEnc
    obtain ⟨body, hBody, hRaw⟩ := except_bind_ok_inv hEnc
    simp only [pure, Except.pure, Except.ok.injEq] at hRaw
    subst hRaw
    unfold TransitionPolicy.decodeCanonical
    rw [List.append_assoc, stripTagHeader_ixnsDelegationProof]
    simp only [bind, Except.bind]
    have hStrip : stripMagicPrefix TRANSITION_POLICY_MAGIC (TRANSITION_POLICY_MAGIC ++ body) = some body := rfl
    rw [hStrip]
    dsimp only
    have hDec := transitionPolicy_roundtrip p body [] hBody
    rw [List.append_nil] at hDec
    simp [finishDecode, hDec]
  · intro ctx raw hEnc
    unfold TransitionCtx.encodeCanonical at hEnc
    obtain ⟨body, hBody, hRaw⟩ := except_bind_ok_inv hEnc
    simp only [pure, Except.pure, Except.ok.injEq] at hRaw
    subst hRaw
    unfold TransitionCtx.decodeCanonical
    rw [List.append_assoc, stripTagHeader_ixnsDelegationProof]
    simp only [bind, Except.bind]
    have hStrip : stripMagicPrefix TRANSITION_CTX_MAGIC (TRANSITION_CTX_MAGIC ++ body) = some body := rfl
    rw [hStrip]
    dsimp only
    have hDec := transitionCtx_roundtrip ctx body [] hBody
    rw [List.append_nil] at hDec
    simp [finishDecode, hDec]
  · intro ev raw hEnc
    unfold ZoneTransitionEvidence.encodeCanonical at hEnc
    obtain ⟨body, hBody, hRaw⟩ := except_bind_ok_inv hEnc
    simp only [pure, Except.pure, Except.ok.injEq] at hRaw
    subst hRaw
    unfold ZoneTransitionEvidence.decodeCanonical
    rw [List.append_assoc, stripTagHeader_ixnsDelegationProof]
    simp only [bind, Except.bind]
    have hStrip : stripMagicPrefix TRANSITION_EVIDENCE_MAGIC (TRANSITION_EVIDENCE_MAGIC ++ body) = some body := rfl
    rw [hStrip]
    dsimp only
    have hDec := zoneTransitionEvidence_roundtrip ev body [] hBody
    rw [List.append_nil] at hDec
    simp [finishDecode, hDec]

/-! ## 8. Compile-Time Axiom Audit & Zero-JSON Import Fences -/

#guard_module_axioms_under IxDE.IxNS

/--
info: 'IxDE.IxNS.Proof.custom_transition_preserves_inherited_predicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms custom_transition_preserves_inherited_predicate

/-- info: 'IxDE.IxNS.Proof.custom_transition_prefix_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms custom_transition_prefix_confined

/--
info: 'IxDE.IxNS.Proof.custom_transition_rejects_forged_parent_epoch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms custom_transition_rejects_forged_parent_epoch

/-- info: 'IxDE.IxNS.Proof.custom_transition_rejects_invalid_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms custom_transition_rejects_invalid_proof

/--
info: 'IxDE.IxNS.Proof.notary_programmable_rejects_rollback_and_detects_equivocation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms notary_programmable_rejects_rollback_and_detects_equivocation

/-- info: 'IxDE.IxNS.Proof.codec_roundtrip_transition_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms codec_roundtrip_transition_policy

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
