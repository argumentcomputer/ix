import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Soundness
import IxCCAiur.IxVM.EvalSound
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCCAiur.IxVM.WireLift

/-! # Non-Vacuous End-to-End Semantic Soundness of `IxCCAiur.IxVM.verify` (`IxCCAiur.IxVM.VerifySemantics`)

Closes Audit Findings `H2`, `M1`, `M2`, `M3`, `A2-F1`, `A2-F2`, `A2-F3`, `A2-F7`, `B2-1`,
`B2-3`, and `B2-4` by proving non-vacuous, claim-tied semantic theorems directly about the
shipped pure verifier `IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1` (with zero IO
placeholders and zero vacuous `∃ env, KernelModelBundle V env` conclusions satisfiable by
`Env.empty`).

## Structure
1. **Radix-trie membership lemmas (`ConstTrie`, `AddrNatTrie`)**:
   - `constTrieLookup_insert_mem` and `addrSetContains_insert_mem` (mirrors of
     `PureVerify.blobTrieLookup_insert_mem`).
2. **Store authentication & self-contained collector provenance**:
   - `AuthRoleTableIn p addr rt`: BLAKE3-authenticated role table in `p.roles`, exact parse,
     `checkWRoleTable rt = true`.
   - `AuthATreeIn p root leaves`: Merkle-authenticated `AssumptionTree` in `p.trees`.
   - `AuthConstStrictIn p addr`: BLAKE3-authenticated constant record in `p.consts`, parsed
     by `parseWConstantWithRefs`.
   - `collectStoreFuel_selfContained_authStrict`: proves every entry loaded into `st.consts`
     and every root worklist item `.enter a _ false` during self-contained collection
     (`useAssumed = false`) is BLAKE3-authenticated in `p.consts` and parsed by
     `parseWConstantWithRefs`.
3. **Non-vacuous stored-seed semantics (`SeedStoredInEnv`)**:
   - Ties `ClaimVerify.seedsStored` directly to `env.find? (keyOfAddr rt _) = some ci`
     (covering both direct constants and every member/constructor projection of non-empty
     `.muts` blocks) together with BLAKE3-authenticated record provenance in `p.consts`.
   - `not_seedStoredInEnv_empty` & `seedStoredInEnv_env_nonempty`: formal anti-vacuity proof
     that `Env.empty` can NEVER satisfy `SeedStoredInEnv`.
4. **Per-variant semantic soundness directly on `IxCCAiur.IxVM.verify p d0..d7 = 1`**:
   - `verify_check_selfContained_semantic` (`Check`, `claimStoreFrontier = none`): decodes
     via `WireLift.wireCheck_refines_claimDe` to `Ix.Claim.de = .ok (.check ctx target none)`,
     authenticates the role table at `ctx.binding`, yields `EnvModelT` / `KernelModelBundle` /
     `Model` / `Consistent`, and proves `SeedStoredInEnv rt p env target`.
   - `verify_checkEnv_selfContained_semantic` (`CheckEnv`, `claimStoreFrontier = none`):
     decodes via `WireLift.wireCheckEnv_refines_claimDe` to `Ix.Claim.de = .ok (.checkEnv ctx root none)`,
     authenticates the role table and non-empty Merkle-authenticated leaves `seeds` of `root`,
     yields `EnvModelT` / `KernelModelBundle` / `Model` / `Consistent`, and proves
     `∀ a ∈ seeds, addrIsInertRole rt a = false ∧ SeedStoredInEnv rt p env a`.
   - `verify_eval_selfContained_semantic` (`Eval`, `claimStoreFrontier = none`): decodes via
     `WireLift.wireEval_refines_claimDe` to `Ix.Claim.de = .ok (.eval ctx inAddr outAddr none)`,
     authenticates the role table and BOTH `inAddr`/`outAddr` in `p.consts`, yields
     `EvalSound.EvalPairSemantic env (keyOfAddr rt inAddr) (keyOfAddr rt outAddr)`,
     `Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut`, equal values
     `M.cval (keyOfAddr rt inAddr) φ = M.cval (keyOfAddr rt outAddr) φ` in every set theory `V`,
     and monomorphic `Ix.DynamicLink.GroundedEval`.
   - `verify_binding_semantic` (`Binding`): decodes via `WireLift.wireBinding_refines_claimDe`
     to `Ix.Claim.de = .ok (.binding specAddr tblAddr)` with `specAddr = addressOfDigestWords specDigestWords`,
     authenticates the role table with `allRolesBoundB rt = true` (all 108 roles `0..107` and
     `AllEqnsBound rt`), proves `SeedStoredInEnv rt p env b.addr` for every non-inert bound
     constant, yields `checkRoleEquationsPure ctx rt ev = true`, and connects directly to
     `Ix.Kernel.Binding.PrimEqnEnv env` and `∀ pe : PrimEnable, Ix.Kernel.PrimEnableValid pe env`
     (plus `verify_binding_primEnableValid_weaken` for downstream typing extensions).
   - `verify_contains_semantic` (`Contains`): decodes via `WireLift.wireContains_refines_claimDe`
     and proves `AuthATreeIn p treeAddr leaves ∧ targetAddr ∈ leaves`.
5. **Unified dispatch `VerifySelfContainedSemantic` & anti-vacuity (`verifySelfContainedSemantic_nonempty_env`)**:
   - Direct drop-in non-vacuous replacement for `Soundness.verify_selfContained_kernel_sound`,
     with a formal proof that every accepted case has a non-empty verified environment
     (`env.consts ≠ []`).
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.VerifySemantics

open Ix.Kernel
open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.Soundness
open IxCCAiur.IxVM.WireLift

universe w

/-! ## Section 1: `ConstTrie`, `AddrNatTrie`, and Worklist Helper Lemmas -/

theorem digestWordsEq_refl (a : DigestWords) : digestWordsEq a a = true := by
  cases a
  simp [digestWordsEq]

private theorem constBucketLookup_insert_mem (k k' : DigestWords) (v' : LoadedConst) :
    ∀ (es : ConstBucket) {lc : LoadedConst},
      constBucketLookup k (constBucketInsert k' v' es) = some lc →
      (k = k' ∧ lc = v') ∨ constBucketLookup k es = some lc
  | .nil, _, h => by
    unfold constBucketInsert constBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h
      cases h
      exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold constBucketInsert at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h
        cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h
        exact Or.inr h
      | false =>
        rw [h2] at h
        exact constBucketLookup_insert_mem k k' v' rest h

private theorem constTrieLookupAux_insertAux_mem
    (k k' : DigestWords) (v' : LoadedConst) (r r' : SplitRadix6) :
    ∀ (rem depth : Nat) (t : ConstTrie) {lc : LoadedConst},
      constTrieLookupAux k r depth (constTrieInsertAux k' v' r' rem depth t) = some lc →
      (k = k' ∧ lc = v') ∨ constTrieLookupAux k r depth t = some lc
  | 0, _, .empty, _, h => by
    unfold constTrieInsertAux constTrieLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | 0, _, .leaf ek ev, _, h => by
    unfold constTrieInsertAux at h
    dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold constTrieLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      unfold constTrieLookupAux constBucketLookup at h
      cases h2 : digestWordsEq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        unfold constBucketLookup at h
        cases h3 : digestWordsEq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true =>
          rw [h3] at h; cases h
          exact Or.inr (by unfold constTrieLookupAux; rw [h3])
  | 0, _, .bucket es, _, h => by
    unfold constTrieInsertAux at h
    dsimp only at h
    unfold constTrieLookupAux at h ⊢
    exact constBucketLookup_insert_mem k k' v' es h
  | 0, _, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, _, .empty, _, h => by
    unfold constTrieInsertAux constTrieLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | rem + 1, depth, .leaf ek ev, _, h => by
    unfold constTrieInsertAux at h
    dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold constTrieLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
        unfold constTrieLookupAux at h <;> dsimp only at h <;>
        cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h
      all_goals
        first
        | (rcases constTrieLookupAux_insertAux_mem k k' v' r r' rem (Nat.succ depth) _ h with hHit | hOld
           · exact Or.inl hHit
           · cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at hOld <;>
               dsimp only [constTrieLookupAux] at hOld ⊢ <;>
               (first | exact Or.inr hOld | cases hOld))
        | (cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at h <;>
             dsimp only [constTrieLookupAux] at h ⊢ <;>
             (first | exact Or.inr h | cases h))
  | rem + 1, _, .bucket es, _, h => by
    unfold constTrieInsertAux at h
    dsimp only at h
    unfold constTrieLookupAux at h ⊢
    exact constBucketLookup_insert_mem k k' v' es h
  | rem + 1, depth, .branch c0 c1 c2 c3, _, h => by
    unfold constTrieInsertAux at h
    dsimp only at h
    cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
      unfold constTrieLookupAux at h ⊢ <;> dsimp only at h ⊢ <;>
      cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h ⊢
    all_goals
      first
      | exact constTrieLookupAux_insertAux_mem k k' v' r r' rem (Nat.succ depth) _ h
      | exact Or.inr h

private theorem constTrieLookup_eq_aux (t : ConstTrie) (k : DigestWords) :
    constTrieLookup t k = constTrieLookupAux k (splitRadix6Fast k.w0) 0 t := by
  cases t <;> rfl

theorem constTrieLookup_insert_mem (t : ConstTrie) (k k' : DigestWords) (v' : LoadedConst)
    {lc : LoadedConst}
    (h : constTrieLookup (constTrieInsert t k' v') k = some lc) :
    (k = k' ∧ lc = v') ∨ constTrieLookup t k = some lc := by
  cases t with
  | empty =>
    unfold constTrieInsert constTrieLookup at h
    dsimp only at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [constTrieLookup_eq_aux] at h ⊢
    exact constTrieLookupAux_insertAux_mem k k' v' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_aux] at h ⊢
    exact constTrieLookupAux_insertAux_mem k k' v' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [constTrieLookup_eq_aux] at h ⊢
    exact constTrieLookupAux_insertAux_mem k k' v' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.bucket es) h

private theorem addrNatBucketLookup_insert_ne_zero (k k' : DigestWords) (v' : Nat) :
    ∀ (es : AddrNatBucket),
      addrNatBucketLookup k (addrNatBucketInsert k' v' es) ≠ 0 →
      k = k' ∨ addrNatBucketLookup k es ≠ 0
  | .nil, h => by
    unfold addrNatBucketInsert addrNatBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact absurd rfl h
    | true => exact Or.inl (digestWordsEq_eq_true heq).symm
  | .cons ek ev rest, h => by
    unfold addrNatBucketInsert at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        exact Or.inl ((digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1))
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h
        exact Or.inr h
      | false =>
        rw [h2] at h
        exact addrNatBucketLookup_insert_ne_zero k k' v' rest h

private theorem addrNatLookupAux_insertAux_ne_zero
    (k k' : DigestWords) (v' : Nat) (r r' : SplitRadix6) :
    ∀ (rem depth : Nat) (t : AddrNatTrie),
      addrNatLookupAux k r depth (addrNatInsertAux k' v' r' rem depth t) ≠ 0 →
      k = k' ∨ addrNatLookupAux k r depth t ≠ 0
  | 0, _, .empty, h => by
    unfold addrNatInsertAux addrNatLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact absurd rfl h
    | true => exact Or.inl (digestWordsEq_eq_true heq).symm
  | 0, _, .leaf ek ev, h => by
    unfold addrNatInsertAux at h
    dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact absurd rfl h
      | true => exact Or.inl ((digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1))
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrNatLookupAux addrNatBucketLookup at h
      cases h2 : digestWordsEq k' k with
      | true => exact Or.inl (digestWordsEq_eq_true h2).symm
      | false =>
        rw [h2] at h; dsimp only at h
        unfold addrNatBucketLookup at h
        cases h3 : digestWordsEq ek k with
        | false => rw [h3] at h; exact absurd rfl h
        | true =>
          rw [h3] at h
          exact Or.inr (by unfold addrNatLookupAux; rw [h3]; exact h)
  | 0, _, .bucket es, h => by
    unfold addrNatInsertAux at h
    dsimp only at h
    unfold addrNatLookupAux at h ⊢
    exact addrNatBucketLookup_insert_ne_zero k k' v' es h
  | 0, _, .branch _ _ _ _, h => Or.inr h
  | rem + 1, _, .empty, h => by
    unfold addrNatInsertAux addrNatLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact absurd rfl h
    | true => exact Or.inl (digestWordsEq_eq_true heq).symm
  | rem + 1, depth, .leaf ek ev, h => by
    unfold addrNatInsertAux at h
    dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact absurd rfl h
      | true => exact Or.inl ((digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1))
    | false =>
      rw [h1] at h; dsimp only at h
      cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
        unfold addrNatLookupAux at h <;> dsimp only at h <;>
        cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h
      all_goals
        first
        | (rcases addrNatLookupAux_insertAux_ne_zero k k' v' r r' rem (Nat.succ depth) _ h with hHit | hOld
           · exact Or.inl hHit
           · cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at hOld <;>
               dsimp only [addrNatLookupAux] at hOld ⊢ <;>
               (first | exact Or.inr hOld | exact absurd rfl hOld))
        | (cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at h <;>
             dsimp only [addrNatLookupAux] at h ⊢ <;>
             (first | exact Or.inr h | exact absurd rfl h))
  | rem + 1, _, .bucket es, h => by
    unfold addrNatInsertAux at h
    dsimp only at h
    unfold addrNatLookupAux at h ⊢
    exact addrNatBucketLookup_insert_ne_zero k k' v' es h
  | rem + 1, depth, .branch c0 c1 c2 c3, h => by
    unfold addrNatInsertAux at h
    dsimp only at h
    cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
      unfold addrNatLookupAux at h ⊢ <;> dsimp only at h ⊢ <;>
      cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h ⊢
    all_goals
      first
      | exact addrNatLookupAux_insertAux_ne_zero k k' v' r r' rem (Nat.succ depth) _ h
      | exact Or.inr h

private theorem addrNatLookup_eq_aux (t : AddrNatTrie) (k : DigestWords) :
    addrNatLookup t k = addrNatLookupAux k (splitRadix6Fast k.w0) 0 t := by
  cases t <;> rfl

theorem addrSetContains_insert_mem (t : AddrNatTrie) (k k' : DigestWords)
    (h : addrSetContains (addrSetInsert t k') k = true) :
    k = k' ∨ addrSetContains t k = true := by
  unfold addrSetContains addrSetInsert at h ⊢
  have hne : addrNatLookup (addrNatInsert t k' 1) k ≠ 0 := by
    intro h0
    rw [h0] at h
    exact nomatch h
  have hdisj : k = k' ∨ addrNatLookup t k ≠ 0 := by
    cases t with
    | empty =>
      unfold addrNatInsert addrNatLookup at hne
      dsimp only at hne
      cases heq : digestWordsEq k' k with
      | false => rw [heq] at hne; exact absurd rfl hne
      | true => exact Or.inl (digestWordsEq_eq_true heq).symm
    | leaf ek ev =>
      rw [addrNatLookup_eq_aux] at hne ⊢
      exact addrNatLookupAux_insertAux_ne_zero k k' 1 (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
        (.leaf ek ev) hne
    | branch c0 c1 c2 c3 =>
      rw [addrNatLookup_eq_aux] at hne ⊢
      exact addrNatLookupAux_insertAux_ne_zero k k' 1 (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
        (.branch c0 c1 c2 c3) hne
    | bucket es =>
      rw [addrNatLookup_eq_aux] at hne ⊢
      exact addrNatLookupAux_insertAux_ne_zero k k' 1 (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
        (.bucket es) hne
  rcases hdisj with rfl | hnz
  · exact Or.inl rfl
  · refine Or.inr ?_
    cases hb : Nat.beq (addrNatLookup t k) 0 with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) hnz

private theorem mem_listAppendWorkItem {xs ys : List WorkItem} {x : WorkItem} :
    x ∈ listAppendWorkItem xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [listAppendWorkItem]
  | cons hd tl ih =>
    simp only [listAppendWorkItem, List.mem_cons, ih, or_assoc]

private theorem not_exit_mem_mkWorkItems (enf : Bool) :
    ∀ (xs : List DigestWords) (a : DigestWords) (b : Bool),
      WorkItem.exit a b ∉ mkWorkItems enf xs
  | [], _, _, h => nomatch h
  | _ :: tl, a, b, h => by
    unfold mkWorkItems at h
    cases h with
    | tail _ hrest => exact not_exit_mem_mkWorkItems enf tl a b hrest

private theorem not_exit_mem_mkAssumedWorkItems :
    ∀ (xs : List DigestWords) (a : DigestWords) (b : Bool),
      WorkItem.exit a b ∉ mkAssumedWorkItems xs
  | [], _, _, h => nomatch h
  | _ :: tl, a, b, h => by
    unfold mkAssumedWorkItems at h
    cases h with
    | tail _ hrest => exact not_exit_mem_mkAssumedWorkItems tl a b hrest

/-! ## Section 2: Store Authentication Predicates & Self-Contained Collector Provenance -/

/-- A role table at `addr` is present in `p.roles`, BLAKE3-authenticated against `addr`,
parsed exactly by `parseWRoleTableExact`, and passes `checkWRoleTable`. -/
def AuthRoleTableIn (p : VerifyParams) (addr : DigestWords) (rt : WRoleTable) : Prop :=
  ∃ raw : ByteList,
    (addr, raw) ∈ p.roles ∧
    blake3PureWords raw = addr ∧
    parseWRoleTableExact raw = some rt ∧
    checkWRoleTable rt = true

/-- An `AssumptionTree` rooted at `root` is present in `p.trees`, carries the `0xE2` (`226`)
tag, parses completely under `parseATreeBodyPure wireParseFuel`, Merkle-hashes to `root`,
and has leaf addresses `leaves`. -/
def AuthATreeIn (p : VerifyParams) (root : DigestWords) (leaves : List DigestWords) : Prop :=
  ∃ raw body : ByteList,
    (root, raw) ∈ p.trees ∧
    raw = .cons 226 body ∧
    let parsed := parseATreeBodyPure wireParseFuel body
    parsed.ok = true ∧
    parsed.rest = .nil ∧
    parsed.rootHash = root ∧
    digestWordsListToList parsed.leaves = leaves

/-- A constant record at `addr` is present in `p.consts`, BLAKE3-authenticated against `addr`,
and parses under `parseWConstantWithRefs`. -/
def AuthConstStrictIn (p : VerifyParams) (addr : DigestWords) : Prop :=
  ∃ raw pc,
    (addr, raw) ∈ p.consts ∧
    blake3PureWords raw = addr ∧
    parseWConstantWithRefs raw = some pc

theorem loadRoleTableStore_sound {p : VerifyParams} {addr : DigestWords} {rt : WRoleTable}
    (h : loadRoleTableStore p.index addr = some rt) :
    AuthRoleTableIn p addr rt := by
  unfold loadRoleTableStore Store.readRole at h
  cases hread : Store.readAuth p.index.roles addr with
  | none => rw [hread] at h; exact nomatch h
  | some raw =>
    rw [hread] at h; dsimp only at h
    obtain ⟨hlk, hhash⟩ := readAuth_sound hread
    have hmem := index_roles_mem hlk
    cases hp : parseWRoleTableExact raw with
    | none => rw [hp] at h; exact nomatch h
    | some rt' =>
      rw [hp] at h; dsimp only at h
      cases hchk : checkWRoleTable rt' with
      | false => rw [hchk] at h; exact nomatch h
      | true =>
        rw [hchk] at h
        cases h
        exact ⟨raw, hmem, hhash, hp, hchk⟩

theorem loadAssumptionTreeStore_sound {p : VerifyParams} {root : DigestWords}
    {res : ParseATreeLoad}
    (h : loadAssumptionTreeStore p.index root = res) (hok : res.ok = true) :
    AuthATreeIn p root (digestWordsListToList res.leaves) := by
  unfold loadAssumptionTreeStore Store.readTree at h
  cases hlk : blobTrieLookup p.index.trees root with
  | none => rw [hlk] at h; subst h; exact nomatch hok
  | some raw =>
    rw [hlk] at h; dsimp only at h
    have hmem := index_trees_mem hlk
    cases raw with
    | nil => subst h; exact nomatch hok
    | cons tag body =>
      cases htag : Nat.beq tag 226 with
      | false => rw [htag] at h; subst h; exact nomatch hok
      | true =>
        rw [htag] at h; dsimp only at h
        have htagEq : tag = 226 := Nat.eq_of_beq_eq_true htag
        subst htagEq
        set parsed := parseATreeBodyPure wireParseFuel body
        cases hpok : parsed.ok with
        | false => rw [hpok] at h; subst h; exact nomatch hok
        | true =>
          rw [hpok] at h; dsimp only at h
          cases hprest : parsed.rest with
          | cons _ _ => rw [hprest] at h; subst h; exact nomatch hok
          | nil =>
            rw [hprest] at h; dsimp only at h
            cases hroot : digestWordsEq parsed.rootHash root with
            | false => rw [hroot] at h; subst h; exact nomatch hok
            | true =>
              rw [hroot] at h
              subst h
              exact ⟨.cons 226 body, body, hmem, rfl, hpok, hprest, digestWordsEq_eq_true hroot, rfl⟩

theorem axiomsTreeOkStore_sound {p : VerifyParams} {axAddr : DigestWords}
    (h : axiomsTreeOkStore p.index true axAddr = true) :
    ∃ axLeaves, AuthATreeIn p axAddr axLeaves := by
  unfold axiomsTreeOkStore at h
  exact ⟨digestWordsListToList (loadAssumptionTreeStore p.index axAddr).leaves,
    loadAssumptionTreeStore_sound rfl h⟩

private def AuthConstStore (s : Store) (addr : DigestWords) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc

private def AuthConstStoreEq (s : Store) (addr : DigestWords) (c : WConstant) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc ∧ pc.c = c

private def ConstTrieAuthStrict (s : Store) (t : ConstTrie) : Prop :=
  ∀ addr lc, constTrieLookup t addr = some lc → AuthConstStoreEq s addr lc.c

private def VisitedAuthStrict (s : Store) (visiting : AddrNatTrie) (st : LoadedEnv) : Prop :=
  ∀ addr, addrSetContains st.orderSet addr = true ∨ addrSetContains visiting addr = true →
    AuthConstStore s addr

private def ExitAuthStrict (s : Store) (todo : List WorkItem) : Prop :=
  ∀ addr b, WorkItem.exit addr b ∈ todo → AuthConstStore s addr

private theorem authConstStore_to_verifyParams {p : VerifyParams} {addr : DigestWords}
    (h : AuthConstStore p.index addr) : AuthConstStrictIn p addr := by
  obtain ⟨raw, pc, hread, hparse⟩ := h
  obtain ⟨hlk, hhash⟩ := readAuth_sound hread
  exact ⟨raw, pc, index_consts_mem hlk, hhash, hparse⟩

private theorem recordLoadedConst_orderSet (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).orderSet = st.orderSet := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr <;> rfl

private theorem recordLoadedConst_authStrict {s : Store} {lc : LoadedConst} {st : LoadedEnv}
    (hauth : ConstTrieAuthStrict s st.consts)
    (hlc : AuthConstStoreEq s lc.addr lc.c) :
    ConstTrieAuthStrict s (recordLoadedConst lc st).consts := by
  unfold recordLoadedConst
  cases hlk : constTrieLookup st.consts lc.addr with
  | some _ => exact hauth
  | none =>
    intro addr lc' hfind
    rcases constTrieLookup_insert_mem st.consts addr lc.addr lc hfind with ⟨rfl, rfl⟩ | hOld
    · exact hlc
    · exact hauth addr lc' hOld

private theorem loadOneEvConstStore_authStrict {s : Store} {rt : WRoleTable}
    {addr : DigestWords} {st : LoadedEnv}
    (hauth : ConstTrieAuthStrict s st.consts) :
    ConstTrieAuthStrict s (loadOneEvConstStore s rt addr st).st.consts ∧
    (loadOneEvConstStore s rt addr st).st.orderSet = st.orderSet := by
  unfold loadOneEvConstStore
  cases hlk : constTrieLookup st.consts addr with
  | some existing =>
    dsimp only
    cases wConstIsUnsafe existing.c with
    | true => exact ⟨hauth, rfl⟩
    | false =>
      dsimp only
      cases resolveRefAddrsTree (buildIdxDigestTree existing.c.refs)
          (match existing.refsExact with | true => existing.usedRefs | false => usedRefIdxsOfWConst existing.c).constRefs with
      | none => exact ⟨hauth, rfl⟩
      | some _ =>
        cases resolveRefAddrsTree (buildIdxDigestTree existing.c.refs)
            (match existing.refsExact with | true => existing.usedRefs | false => usedRefIdxsOfWConst existing.c).blobRefs with
        | none => exact ⟨hauth, rfl⟩
        | some bDeps =>
          cases loadBlobsStore s bDeps st.blobs with
          | none => exact ⟨hauth, rfl⟩
          | some blobs' =>
            dsimp only
            cases existing.c.info with
            | dPrj _ blk =>
              cases constTrieLookup st.consts blk with
              | some bex =>
                dsimp only
                cases wConstIsUnsafe bex.c with
                | true => exact ⟨hauth, rfl⟩
                | false =>
                  dsimp only
                  cases resolveRefAddrsTree (buildIdxDigestTree bex.c.refs)
                      (match bex.refsExact with | true => bex.usedRefs | false => usedRefIdxsOfWConst bex.c).constRefs with
                  | none => exact ⟨hauth, rfl⟩
                  | some _ =>
                    cases resolveRefAddrsTree (buildIdxDigestTree bex.c.refs)
                        (match bex.refsExact with | true => bex.usedRefs | false => usedRefIdxsOfWConst bex.c).blobRefs with
                    | none => exact ⟨hauth, rfl⟩
                    | some bbDeps =>
                      cases loadBlobsStore s bbDeps blobs' with
                      | none => exact ⟨hauth, rfl⟩
                      | some _ => exact ⟨hauth, rfl⟩
              | none =>
                cases hreadB : s.readConst blk with
                | none => exact ⟨hauth, rfl⟩
                | some blkBytes =>
                  cases hparseB : parseWConstantWithRefs blkBytes with
                  | none => exact ⟨hauth, rfl⟩
                  | some bpc =>
                    dsimp only
                    cases wConstIsUnsafe bpc.c with
                    | true => exact ⟨hauth, rfl⟩
                    | false =>
                      dsimp only
                      cases resolveRefAddrsTree (buildIdxDigestTree bpc.c.refs)
                          (match bpc.refsExact with | true => bpc.usedRefs | false => usedRefIdxsOfWConst bpc.c).constRefs with
                      | none => exact ⟨hauth, rfl⟩
                      | some _ =>
                        cases resolveRefAddrsTree (buildIdxDigestTree bpc.c.refs)
                            (match bpc.refsExact with | true => bpc.usedRefs | false => usedRefIdxsOfWConst bpc.c).blobRefs with
                        | none => exact ⟨hauth, rfl⟩
                        | some bbDeps =>
                          cases loadBlobsStore s bbDeps blobs' with
                          | none => exact ⟨hauth, rfl⟩
                          | some _ =>
                            dsimp only
                            exact ⟨recordLoadedConst_authStrict hauth ⟨blkBytes, bpc, hreadB, hparseB, rfl⟩,
                              recordLoadedConst_orderSet _ _⟩
            | defn _ | recr _ | axio _ | quot _ | cPrj .. | rPrj .. | iPrj .. | muts _ =>
              exact ⟨hauth, rfl⟩
  | none =>
    cases hread : s.readConst addr with
    | none => exact ⟨hauth, rfl⟩
    | some cBytes =>
      cases hparse : parseWConstantWithRefs cBytes with
      | none => exact ⟨hauth, rfl⟩
      | some pc =>
        dsimp only
        cases wConstIsUnsafe pc.c with
        | true => exact ⟨hauth, rfl⟩
        | false =>
          dsimp only
          cases resolveRefAddrsTree (buildIdxDigestTree pc.c.refs)
              (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).constRefs with
          | none => exact ⟨hauth, rfl⟩
          | some _ =>
            cases resolveRefAddrsTree (buildIdxDigestTree pc.c.refs)
                (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c).blobRefs with
            | none => exact ⟨hauth, rfl⟩
            | some bDeps =>
              cases loadBlobsStore s bDeps st.blobs with
              | none => exact ⟨hauth, rfl⟩
              | some blobs' =>
                dsimp only
                set st1 := recordLoadedConst
                  { addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                    usedRefs := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c,
                    refsExact := true }
                  { st with blobs := blobs' }
                have hauth1 : ConstTrieAuthStrict s st1.consts :=
                  recordLoadedConst_authStrict hauth ⟨cBytes, pc, hread, hparse, rfl⟩
                have hord1 : st1.orderSet = st.orderSet := recordLoadedConst_orderSet _ _
                cases pc.c.info with
                | dPrj _ blk =>
                  cases constTrieLookup st1.consts blk with
                  | some bex =>
                    dsimp only
                    cases wConstIsUnsafe bex.c with
                    | true => exact ⟨hauth1, hord1⟩
                    | false =>
                      dsimp only
                      cases resolveRefAddrsTree (buildIdxDigestTree bex.c.refs)
                          (match bex.refsExact with | true => bex.usedRefs | false => usedRefIdxsOfWConst bex.c).constRefs with
                      | none => exact ⟨hauth1, hord1⟩
                      | some _ =>
                        cases resolveRefAddrsTree (buildIdxDigestTree bex.c.refs)
                            (match bex.refsExact with | true => bex.usedRefs | false => usedRefIdxsOfWConst bex.c).blobRefs with
                        | none => exact ⟨hauth1, hord1⟩
                        | some bbDeps =>
                          cases loadBlobsStore s bbDeps st1.blobs with
                          | none => exact ⟨hauth1, hord1⟩
                          | some _ => exact ⟨hauth1, hord1⟩
                  | none =>
                    cases hreadB : s.readConst blk with
                    | none => exact ⟨hauth1, hord1⟩
                    | some blkBytes =>
                      cases hparseB : parseWConstantWithRefs blkBytes with
                      | none => exact ⟨hauth1, hord1⟩
                      | some bpc =>
                        dsimp only
                        cases wConstIsUnsafe bpc.c with
                        | true => exact ⟨hauth1, hord1⟩
                        | false =>
                          dsimp only
                          cases resolveRefAddrsTree (buildIdxDigestTree bpc.c.refs)
                              (match bpc.refsExact with | true => bpc.usedRefs | false => usedRefIdxsOfWConst bpc.c).constRefs with
                          | none => exact ⟨hauth1, hord1⟩
                          | some _ =>
                            cases resolveRefAddrsTree (buildIdxDigestTree bpc.c.refs)
                                (match bpc.refsExact with | true => bpc.usedRefs | false => usedRefIdxsOfWConst bpc.c).blobRefs with
                            | none => exact ⟨hauth1, hord1⟩
                            | some bbDeps =>
                              cases loadBlobsStore s bbDeps st1.blobs with
                              | none => exact ⟨hauth1, hord1⟩
                              | some _ =>
                                dsimp only
                                exact ⟨recordLoadedConst_authStrict hauth1 ⟨blkBytes, bpc, hreadB, hparseB, rfl⟩,
                                  (recordLoadedConst_orderSet _ _).trans hord1⟩
                | defn _ | recr _ | axio _ | quot _ | cPrj .. | rPrj .. | iPrj .. | muts _ =>
                  exact ⟨hauth1, hord1⟩

private theorem loadEvProofsStore_authStrict {s : Store} {rt : WRoleTable} :
    ∀ (ps : List DigestWords) {st : LoadedEnv},
      ConstTrieAuthStrict s st.consts →
      ConstTrieAuthStrict s (loadEvProofsStore s rt ps st).st.consts ∧
      (loadEvProofsStore s rt ps st).st.orderSet = st.orderSet
  | [], _, hauth => ⟨hauth, rfl⟩
  | pAddr :: rest, st, hauth => by
    unfold loadEvProofsStore
    dsimp only
    obtain ⟨hauth1, hord1⟩ := loadOneEvConstStore_authStrict (s := s) (rt := rt) (addr := pAddr) hauth
    cases hok1 : (loadOneEvConstStore s rt pAddr st).ok with
    | false => exact ⟨hauth, rfl⟩
    | true =>
      dsimp only
      obtain ⟨hauth2, hord2⟩ := loadEvProofsStore_authStrict rest hauth1
      cases hok2 : (loadEvProofsStore s rt rest (loadOneEvConstStore s rt pAddr st).st).ok with
      | false => exact ⟨hauth, rfl⟩
      | true => exact ⟨hauth2, hord2.trans hord1⟩

private theorem loadModelAdviceStore_authStrict {s : Store} {rt : WRoleTable}
    {blockAddr : DigestWords} {st : LoadedEnv}
    (hauth : ConstTrieAuthStrict s st.consts) :
    ConstTrieAuthStrict s (loadModelAdviceStore s rt blockAddr st).st.consts ∧
    (loadModelAdviceStore s rt blockAddr st).st.orderSet = st.orderSet ∧
    (∀ a b, WorkItem.exit a b ∉ (loadModelAdviceStore s rt blockAddr st).nextWork) := by
  unfold loadModelAdviceStore
  dsimp only
  cases constTrieLookup st.consts blockAddr with
  | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
  | some lc =>
    cases lc.c.info with
    | muts ms =>
      cases blockIsModeled blake3PureWords st blockAddr lc.c ms with
      | false => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
      | true =>
        cases s.readAdvice blockAddr with
        | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
        | some payloadBytes =>
          cases payloadBytes with
          | nil => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
          | cons b bs =>
            dsimp only
            set pHead := parseModelPayloadHead (.cons b bs)
            cases pHead.ok with
            | false => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
            | true =>
              dsimp only
              have hrec : ∀ recC st1 recDeps,
                  (ConstTrieAuthStrict s st1.consts ∧ st1.orderSet = st.orderSet) →
                  let tailRes : ModelAdviceStep :=
                    match findFirstIndc 0 ms with
                    | none => { ok := false, st := st, nextWork := [] }
                    | some (_, firstInd) =>
                      let indLvls := firstInd.lvls
                      match collectRecBlockMeta rt blake3PureWords pHead.recBlock indLvls recC with
                      | none => { ok := false, st := st, nextWork := [] }
                      | some recMetas =>
                        let (typeKeys, ctorKeys) := collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms
                        let pTail := parseModelPayloadTail typeKeys.length ctorKeys.length
                          recMetas.length (sumModelRecRules recMetas) pHead.tail
                        match pTail.ok with
                        | false => { ok := false, st := st, nextWork := [] }
                        | true =>
                          match insertSimpleModels st1.modelKeys typeKeys pTail.typeModels with
                          | none => { ok := false, st := st, nextWork := [] }
                          | some mk1 =>
                            match insertSimpleModels mk1 ctorKeys pTail.ctorModels with
                            | none => { ok := false, st := st, nextWork := [] }
                            | some mk2 =>
                              match insertRecAndIotaModels mk2 indLvls recMetas pTail.recModels pTail.iotas with
                              | none => { ok := false, st := st, nextWork := [] }
                              | some mk3 =>
                                match insertProjModelsIfPresent lc.c mk3 typeKeys ms pTail.tail with
                                | none => { ok := false, st := st, nextWork := [] }
                                | some mk4 =>
                                  let st2 : LoadedEnv :=
                                    { st1 with
                                      adviceSet := addrSetInsertList st1.adviceSet pHead.advice
                                      modelKeys := mk4
                                      modelRecBlocks := addrDigestInsert st1.modelRecBlocks blockAddr pHead.recBlock }
                                  let nextW := listAppendWorkItem (mkWorkItems false recDeps)
                                    (mkWorkItems false pHead.advice)
                                  { ok := true, st := st2, nextWork := nextW }
                  ConstTrieAuthStrict s tailRes.st.consts ∧
                  tailRes.st.orderSet = st.orderSet ∧
                  (∀ a b, WorkItem.exit a b ∉ tailRes.nextWork) := by
                intro recC st1 recDeps ⟨hauth1, hord1⟩
                dsimp only
                cases findFirstIndc 0 ms with
                | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                | some pFirst =>
                  cases collectRecBlockMeta rt blake3PureWords pHead.recBlock pFirst.2.lvls recC with
                  | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                  | some recMetas =>
                    dsimp only
                    set tk := collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms
                    set pTail := parseModelPayloadTail tk.1.length tk.2.length
                      recMetas.length (sumModelRecRules recMetas) pHead.tail
                    cases pTail.ok with
                    | false => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                    | true =>
                      cases insertSimpleModels st1.modelKeys tk.1 pTail.typeModels with
                      | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                      | some mk1 =>
                        cases insertSimpleModels mk1 tk.2 pTail.ctorModels with
                        | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                        | some mk2 =>
                          cases insertRecAndIotaModels mk2 pFirst.2.lvls recMetas pTail.recModels pTail.iotas with
                          | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                          | some mk3 =>
                            cases insertProjModelsIfPresent lc.c mk3 tk.1 ms pTail.tail with
                            | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                            | some _ =>
                              refine ⟨hauth1, hord1, fun a b hmem => ?_⟩
                              rcases mem_listAppendWorkItem.mp hmem with h1 | h2
                              · exact not_exit_mem_mkWorkItems false recDeps a b h1
                              · exact not_exit_mem_mkWorkItems false pHead.advice a b h2
              cases constTrieLookup st.consts pHead.recBlock with
              | some existing =>
                dsimp only
                cases resolveRefAddrsTree (buildIdxDigestTree existing.c.refs)
                    (match existing.refsExact with | true => existing.usedRefs | false => usedRefIdxsOfWConst existing.c).constRefs with
                | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                | some rcDeps =>
                  exact hrec existing.c st _ ⟨hauth, rfl⟩
              | none =>
                cases hreadR : s.readConst pHead.recBlock with
                | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                | some recBytes =>
                  cases hparseR : parseWConstantWithRefs recBytes with
                  | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                  | some recPC =>
                    dsimp only
                    cases wConstIsUnsafe recPC.c with
                    | true => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                    | false =>
                      dsimp only
                      cases resolveRefAddrsTree (buildIdxDigestTree recPC.c.refs) recPC.usedRefs.constRefs with
                      | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                      | some rcDeps =>
                        cases resolveRefAddrsTree (buildIdxDigestTree recPC.c.refs) recPC.usedRefs.blobRefs with
                        | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                        | some rbDeps =>
                          cases loadBlobsStore s rbDeps st.blobs with
                          | none => exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩
                          | some blobs' =>
                            dsimp only
                            exact hrec recPC.c _ _
                              ⟨recordLoadedConst_authStrict hauth ⟨recBytes, recPC, hreadR, hparseR, rfl⟩,
                               recordLoadedConst_orderSet _ _⟩
    | defn _ | recr _ | axio _ | quot _ | cPrj .. | rPrj .. | iPrj .. | dPrj .. =>
      exact ⟨hauth, rfl, fun _ _ h => nomatch h⟩

private theorem collectOwnedNodeStore_selfContained_authStrict
    {s : Store} {rt : WRoleTable} {asmSet ownedSet : AddrNatTrie}
    {addr : DigestWords} {pc : ParsedWConst} {alreadyCached childEnforce : Bool}
    {st : LoadedEnv} {todo : List WorkItem}
    (hauth : ConstTrieAuthStrict s st.consts)
    (hself : AuthConstStoreEq s addr pc.c)
    (hexit : ExitAuthStrict s todo)
    (hok : (collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo).ok = true) :
    let step := collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo
    ConstTrieAuthStrict s step.st.consts ∧
    step.st.orderSet = st.orderSet ∧
    ExitAuthStrict s step.nextTodo ∧
    (∀ x ∈ todo, x ∈ step.nextTodo) := by
  unfold collectOwnedNodeStore at hok ⊢
  dsimp only at hok ⊢
  cases hu : wConstIsUnsafe pc.c with
  | true => rw [hu] at hok; exact nomatch hok
  | false =>
    rw [hu] at hok ⊢; dsimp only at hok ⊢
    set refInfo := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c
    set refsTree := buildIdxDigestTree pc.c.refs
    cases hc : resolveRefAddrsTree refsTree refInfo.constRefs with
    | none => rw [hc] at hok; exact nomatch hok
    | some cDeps =>
      rw [hc] at hok ⊢; dsimp only at hok ⊢
      cases hb : resolveRefAddrsTree refsTree refInfo.blobRefs with
      | none => rw [hb] at hok; exact nomatch hok
      | some bDeps =>
        rw [hb] at hok ⊢; dsimp only at hok ⊢
        cases hbl : loadBlobsStore s bDeps st.blobs with
        | none => rw [hbl] at hok; exact nomatch hok
        | some blobs' =>
          rw [hbl] at hok ⊢; dsimp only at hok ⊢
          set st1 : LoadedEnv :=
            match alreadyCached with
            | true => { st with blobs := blobs' }
            | false =>
              let hintTag := constHintTagStore s addr pc.c.info
              recordLoadedConst
                { addr, c := pc.c, hintTag, usedRefs := refInfo, refsExact := true }
                { st with blobs := blobs' }
          have hauth1 : ConstTrieAuthStrict s st1.consts := by
            cases alreadyCached
            · exact recordLoadedConst_authStrict hauth hself
            · exact hauth
          have hord1 : st1.orderSet = st.orderSet := by
            cases alreadyCached
            · exact recordLoadedConst_orderSet _ _
            · rfl
          set evLoad := loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1
          cases hev : evLoad.ok with
          | false => rw [hev] at hok; exact nomatch hok
          | true =>
            rw [hev] at hok ⊢; dsimp only at hok ⊢
            obtain ⟨hauth2, hord2⟩ := loadEvProofsStore_authStrict (s := s) (rt := rt)
              (evProofAddrsForDivMod rt addr) hauth1
            have hselfA : AuthConstStore s addr :=
              let ⟨raw, pc', hr, hp, _⟩ := hself; ⟨raw, pc', hr, hp⟩
            cases hinfo : pc.c.info <;>
              (dsimp only;
               refine ⟨hauth2, hord2.trans hord1, ?_, ?_⟩)
            all_goals
              first
              | (intro a b hmem
                 rcases mem_listAppendWorkItem.mp hmem with h1 | hrest1
                 · exact absurd h1 (not_exit_mem_mkWorkItems _ _ _ _)
                 · rcases mem_listAppendWorkItem.mp hrest1 with h2 | hrest2
                   · exact absurd h2 (not_exit_mem_mkWorkItems _ _ _ _)
                   · rcases mem_listAppendWorkItem.mp hrest2 with h3 | hrest3
                     · exact absurd h3 (not_exit_mem_mkWorkItems _ _ _ _)
                     · rcases mem_listAppendWorkItem.mp hrest3 with h4 | hrest4
                       · exact absurd h4 (not_exit_mem_mkWorkItems _ _ _ _)
                       · rcases mem_listAppendWorkItem.mp hrest4 with h5 | htail
                         · exact absurd h5 (not_exit_mem_mkAssumedWorkItems _ _ _)
                         · first
                           | (cases htail with
                              | head => exact hselfA
                              | tail _ htodo => exact hexit a b htodo)
                           | (cases hmut : mutsHasIndc _ with
                              | true =>
                                rw [hmut] at htail
                                cases htail with
                                | tail _ htail' =>
                                  cases htail' with
                                  | head => exact hselfA
                                  | tail _ htodo => exact hexit a b htodo
                              | false =>
                                rw [hmut] at htail
                                cases htail with
                                | head => exact hselfA
                                | tail _ htodo => exact hexit a b htodo))
              | (intro x hx
                 refine mem_listAppendWorkItem.mpr (Or.inr
                   (mem_listAppendWorkItem.mpr (Or.inr
                     (mem_listAppendWorkItem.mpr (Or.inr
                       (mem_listAppendWorkItem.mpr (Or.inr
                         (mem_listAppendWorkItem.mpr (Or.inr ?_)))))))))
                 first
                 | exact List.Mem.tail _ hx
                 | (cases mutsHasIndc _ with
                    | true => exact List.Mem.tail _ (List.Mem.tail _ hx)
                    | false => exact List.Mem.tail _ hx))

/-- Self-contained (`useAssumed = false`) collector authentication invariant:
every constant stored in `st'.consts` AND every root `.enter a e false` item in `todo`
is BLAKE3-authenticated in `s.consts` and parsed by `parseWConstantWithRefs`. -/
private theorem collectStoreFuel_selfContained_authStrict
    {s : Store} {rt : WRoleTable} {strictOwned : Bool} {asmSet ownedSet : AddrNatTrie} :
    ∀ (fuel : Nat) {todo : List WorkItem} {visiting : AddrNatTrie} {st st' : LoadedEnv},
      collectStoreFuel s rt false strictOwned asmSet ownedSet fuel todo visiting st = some st' →
      ConstTrieAuthStrict s st.consts →
      VisitedAuthStrict s visiting st →
      ExitAuthStrict s todo →
      ConstTrieAuthStrict s st'.consts ∧
      (∀ a e, WorkItem.enter a e false ∈ todo → AuthConstStore s a)
  | 0, _, _, _, _, h, _, _, _ => nomatch h
  | _ + 1, [], _, _, _, h, hauth, _, _ => by
    unfold collectStoreFuel at h
    cases h
    exact ⟨hauth, fun _ _ hm => nomatch hm⟩
  | fuel + 1, item :: todo, visiting, st, st', h, hauth, hvis, hexit => by
    unfold collectStoreFuel at h
    cases item with
    | exit addr isAssumed =>
      dsimp only at h
      have haddr : AuthConstStore s addr := hexit addr isAssumed (List.Mem.head todo)
      have hexit' : ExitAuthStrict s todo := fun a b hm => hexit a b (List.Mem.tail _ hm)
      cases hord : addrSetContains st.orderSet addr with
      | true =>
        rw [hord] at h; dsimp only at h
        obtain ⟨hauth', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hauth hvis hexit'
        refine ⟨hauth', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e htl
      | false =>
        rw [hord] at h; dsimp only at h
        have hvis' : VisitedAuthStrict s visiting
            { st with
              orderSet := addrSetInsert st.orderSet addr
              order := addr :: st.order
              assumedSet := match isAssumed with | true => addrSetInsert st.assumedSet addr | false => st.assumedSet } := by
          intro a ha
          rcases ha with ho | hv
          · rcases addrSetContains_insert_mem st.orderSet a addr ho with rfl | hOld
            · exact haddr
            · exact hvis a (Or.inl hOld)
          · exact hvis a (Or.inr hv)
        obtain ⟨hauth', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hauth hvis' hexit'
        refine ⟨hauth', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e htl
    | checkModel addr =>
      dsimp only at h
      set mStep := loadModelAdviceStore s rt addr st
      cases hmok : mStep.ok with
      | false => rw [hmok] at h; exact nomatch h
      | true =>
        rw [hmok] at h; dsimp only at h
        obtain ⟨hauth1, hord1, hnoExit⟩ := loadModelAdviceStore_authStrict (s := s) (rt := rt) (blockAddr := addr) hauth
        have hvis1 : VisitedAuthStrict s visiting mStep.st := by
          intro a ha
          rw [hord1] at ha
          exact hvis a ha
        have hexit1 : ExitAuthStrict s (listAppendWorkItem mStep.nextWork todo) := by
          intro a b hm
          rcases mem_listAppendWorkItem.mp hm with h1 | h2
          · exact absurd h1 (hnoExit a b)
          · exact hexit a b (List.Mem.tail _ h2)
        obtain ⟨hauth', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hauth1 hvis1 hexit1
        refine ⟨hauth', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e (mem_listAppendWorkItem.mpr (Or.inr htl))
    | enter addr enforceOwned fromAssumed =>
      dsimp only at h
      have hexitTail : ExitAuthStrict s todo := fun a b hm => hexit a b (List.Mem.tail _ hm)
      cases hown : (match enforceOwned with
          | false => true
          | true =>
            match addrSetContains asmSet addr with
            | true => true
            | false => addrSetContains ownedSet addr || addrSetContains st.adviceSet addr) with
      | false => rw [hown] at h; exact nomatch h
      | true =>
        rw [hown] at h; dsimp only at h
        cases hseen : (addrSetContains st.orderSet addr || addrSetContains visiting addr) with
        | true =>
          rw [hseen] at h; dsimp only at h
          have haddr : AuthConstStore s addr := by
            rcases (Bool.or_eq_true _ _).mp hseen with ho | hv
            · exact hvis addr (Or.inl ho)
            · exact hvis addr (Or.inr hv)
          obtain ⟨hauth', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hauth hvis hexitTail
          refine ⟨hauth', fun a e hm => ?_⟩
          cases hm with
          | head => exact haddr
          | tail _ htl => exact hent a e htl
        | false =>
          rw [hseen] at h; dsimp only at h
          have hstep : ∀ (pc : ParsedWConst) (alreadyCached : Bool),
              AuthConstStoreEq s addr pc.c →
              (let step := collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached
                (strictOwned && addrSetContains ownedSet addr) st todo
               match step.ok with
               | false => none
               | true =>
                 collectStoreFuel s rt false strictOwned asmSet ownedSet fuel
                   step.nextTodo (addrSetInsert visiting addr) step.st) = some st' →
              ConstTrieAuthStrict s st'.consts ∧
              (∀ a e, WorkItem.enter a e false ∈ WorkItem.enter addr enforceOwned fromAssumed :: todo →
                AuthConstStore s a) := by
            intro pc alreadyCached hself hgo
            dsimp only at hgo
            set step := collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached
              (strictOwned && addrSetContains ownedSet addr) st todo
            cases hsok : step.ok with
            | false => rw [hsok] at hgo; exact nomatch hgo
            | true =>
              rw [hsok] at hgo; dsimp only at hgo
              obtain ⟨hauth1, hord1, hexit1, hsub1⟩ :=
                collectOwnedNodeStore_selfContained_authStrict hauth hself hexitTail hsok
              have haddr : AuthConstStore s addr :=
                let ⟨raw, pc', hr, hp, _⟩ := hself; ⟨raw, pc', hr, hp⟩
              have hvis1 : VisitedAuthStrict s (addrSetInsert visiting addr) step.st := by
                intro a ha
                rw [hord1] at ha
                rcases ha with ho | hv
                · exact hvis a (Or.inl ho)
                · rcases addrSetContains_insert_mem visiting a addr hv with rfl | hOld
                  · exact haddr
                  · exact hvis a (Or.inr hOld)
              obtain ⟨hauth', hent⟩ := collectStoreFuel_selfContained_authStrict fuel hgo hauth1 hvis1 hexit1
              refine ⟨hauth', fun a e hm => ?_⟩
              cases hm with
              | head => exact haddr
              | tail _ htl => exact hent a e (hsub1 _ htl)
          cases hlk : constTrieLookup st.consts addr with
          | some existing =>
            rw [hlk] at h; dsimp only at h
            exact hstep { c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } true
              (hauth addr existing hlk) h
          | none =>
            rw [hlk] at h; dsimp only at h
            cases hread : s.readConst addr with
            | none => rw [hread] at h; exact nomatch h
            | some cBytes =>
              rw [hread] at h; dsimp only at h
              cases hparse : parseWConstantWithRefs cBytes with
              | none => rw [hparse] at h; exact nomatch h
              | some pc =>
                rw [hparse] at h; dsimp only at h
                exact hstep pc false ⟨cBytes, pc, hread, hparse, rfl⟩ h

private theorem default_loadedEnv_authStrict (s : Store) :
    ConstTrieAuthStrict s (default : LoadedEnv).consts :=
  fun _ _ h => nomatch h

private theorem default_loadedEnv_visitedStrict (s : Store) :
    VisitedAuthStrict s .empty (default : LoadedEnv) := by
  intro a ha
  rcases ha with ho | hv
  · exact nomatch ho
  · exact nomatch hv

/-! ## Section 3: Non-Vacuous Stored-Seed Semantics (`SeedStoredInEnv`) -/

/-- Every constant covered by seed `addr` (either `addr` itself for non-`.muts` records,
or every member projection and inductive constructor projection of a non-empty `.muts` block)
is stored in `env` under its role-table key `keyOfAddr rt`, AND the record at `addr` is
BLAKE3-authenticated in `p.consts` and parsed by `parseWConstantWithRefs`. -/
def SeedStoredInEnv (rt : WRoleTable) (p : VerifyParams) (env : Env .anon)
    (addr : DigestWords) : Prop :=
  ∃ raw pc,
    (addr, raw) ∈ p.consts ∧
    blake3PureWords raw = addr ∧
    parseWConstantWithRefs raw = some pc ∧
    match pc.c.info with
    | .muts ms =>
      ms ≠ [] ∧
      (∀ (idx : Nat) (m : WMutConst), ms[idx]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr blake3PureWords addr idx m)) = some ci) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords addr idx ct.cidx)) = some ci
        | .defn _ | .recr _ => True)
    | _ =>
      ∃ ci, env.find? (keyOfAddr rt addr) = some ci

/-- **Anti-vacuity**: `Env.empty` can NEVER satisfy `SeedStoredInEnv` for any seed. -/
theorem not_seedStoredInEnv_empty {rt : WRoleTable} {p : VerifyParams} {addr : DigestWords} :
    ¬ SeedStoredInEnv rt p Env.empty addr := by
  intro ⟨_, pc, _, _, _, hstore⟩
  cases hinfo : pc.c.info with
  | muts ms =>
    rw [hinfo] at hstore
    obtain ⟨hne, hall⟩ := hstore
    cases ms with
    | nil => exact hne rfl
    | cons m _ =>
      obtain ⟨⟨_, hci⟩, _⟩ := hall 0 m rfl
      exact nomatch hci
  | defn _ | recr _ | axio _ | quot _ | cPrj .. | rPrj .. | iPrj .. | dPrj .. =>
    rw [hinfo] at hstore
    obtain ⟨_, hci⟩ := hstore
    exact nomatch hci

/-- Every environment witnessing `SeedStoredInEnv` is strictly non-empty (`env.consts ≠ []`). -/
theorem seedStoredInEnv_env_nonempty {rt : WRoleTable} {p : VerifyParams} {env : Env .anon}
    {addr : DigestWords} (h : SeedStoredInEnv rt p env addr) :
    env.consts ≠ [] := by
  intro hemp
  cases env with
  | mk consts =>
    dsimp only at hemp
    subst hemp
    exact not_seedStoredInEnv_empty h

private theorem seedCtorsStored_sound {rt : WRoleTable} {trie : FinalTrie .anon} {env : Env .anon}
    {blockAddr : DigestWords} {idx : Nat}
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {ctors : List WCtor},
      seedCtorsStored rt blake3PureWords trie blockAddr idx ctors = true →
      ∀ ct ∈ ctors,
        ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords blockAddr idx ct.cidx)) = some ci
  | [], _, _, hmem => nomatch hmem
  | ct :: rest, h, ct', hmem => by
    unfold seedCtorsStored at h
    cases hs : (finalFind? trie (keyOfAddr rt (mutCtorProjAddr blake3PureWords blockAddr idx ct.cidx))).isSome with
    | false => rw [hs] at h; exact nomatch h
    | true =>
      rw [hs] at h
      cases hmem with
      | head =>
        rw [hfind] at hs
        exact Option.isSome_iff_exists.mp hs
      | tail _ hrest => exact seedCtorsStored_sound hfind h ct' hrest

private theorem seedMutsStored_sound {rt : WRoleTable} {trie : FinalTrie .anon} {env : Env .anon}
    {blockAddr : DigestWords}
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {ms : List WMutConst} (base : Nat),
      seedMutsStored rt blake3PureWords trie blockAddr base ms = true →
      ∀ (i : Nat) (m : WMutConst), ms[i]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr blake3PureWords blockAddr (base + i) m)) = some ci) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords blockAddr (base + i) ct.cidx)) = some ci
        | .defn _ | .recr _ => True
  | [], _, _, _, _, hget => by simp at hget
  | m :: rest, base, h, i, m', hget => by
    unfold seedMutsStored at h
    dsimp only at h
    cases hs : (finalFind? trie (keyOfAddr rt (mutMemberProjAddr blake3PureWords blockAddr base m))).isSome with
    | false => rw [hs] at h; exact nomatch h
    | true =>
      rw [hs] at h
      cases hct : (match m with
          | .indc ind => seedCtorsStored rt blake3PureWords trie blockAddr base ind.ctors
          | .defn _ | .recr _ => true) with
      | false => rw [hct] at h; exact nomatch h
      | true =>
        rw [hct] at h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rw [Nat.add_zero]
          rw [hfind] at hs
          refine ⟨Option.isSome_iff_exists.mp hs, ?_⟩
          cases m with
          | indc ind => exact seedCtorsStored_sound hfind hct
          | defn _ | recr _ => trivial
        | succ j =>
          simp only [List.getElem?_cons_succ] at hget
          have ih := seedMutsStored_sound hfind (Nat.succ base) h j m' hget
          have heq : Nat.succ base + j = base + Nat.succ j := by omega
          rw [heq] at ih
          exact ih

private theorem seedStored_sound {rt : WRoleTable} {p : VerifyParams} {st : LoadedEnv}
    {trie : FinalTrie .anon} {env : Env .anon} {addr : DigestWords}
    (hauth : ConstTrieAuthStrict p.index st.consts)
    (hfind : ∀ k, finalFind? trie k = env.find? k)
    (hseed : seedStored rt blake3PureWords st trie addr = true) :
    SeedStoredInEnv rt p env addr := by
  unfold seedStored at hseed
  cases hlk : constTrieLookup st.consts addr with
  | none => rw [hlk] at hseed; exact nomatch hseed
  | some lc =>
    rw [hlk] at hseed; dsimp only at hseed
    obtain ⟨raw, pc, hread, hparse, hceq⟩ := hauth addr lc hlk
    obtain ⟨hbl, hhash⟩ := readAuth_sound hread
    have hmem := index_consts_mem hbl
    refine ⟨raw, pc, hmem, hhash, hparse, ?_⟩
    rw [hceq]
    cases hinfo : lc.c.info with
    | muts ms =>
      rw [hinfo] at hseed
      cases ms with
      | nil => exact nomatch hseed
      | cons _ _ =>
        refine ⟨by simp, fun idx m' hget => ?_⟩
        have hs := seedMutsStored_sound hfind 0 hseed idx m' hget
        simpa only [Nat.zero_add] using hs
    | defn _ | recr _ | axio _ | quot _ | cPrj .. | rPrj .. | iPrj .. | dPrj .. =>
      rw [hinfo] at hseed
      rw [hfind] at hseed
      exact Option.isSome_iff_exists.mp hseed

private theorem seedsStored_sound {rt : WRoleTable} {p : VerifyParams} {st : LoadedEnv}
    {trie : FinalTrie .anon} {env : Env .anon}
    (hauth : ConstTrieAuthStrict p.index st.consts)
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {seeds : List DigestWords},
      seedsStored rt blake3PureWords st trie seeds = true →
      ∀ a ∈ seeds, SeedStoredInEnv rt p env a
  | [], _, _, hm => nomatch hm
  | a :: rest, h, a', hm => by
    unfold seedsStored at h
    cases h1 : seedStored rt blake3PureWords st trie a with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h
      cases hm with
      | head => exact seedStored_sound hauth hfind h1
      | tail _ htl => exact seedsStored_sound hauth hfind h a' htl

private theorem anyAddrIsInertRole_eq_false {rt : WRoleTable} :
    ∀ {xs : List DigestWords},
      anyAddrIsInertRole rt xs = false →
      ∀ a ∈ xs, addrIsInertRole rt a = false
  | [], _, _, hm => nomatch hm
  | a :: rest, h, a', hm => by
    unfold anyAddrIsInertRole at h
    cases h1 : addrIsInertRole rt a with
    | true => rw [h1] at h; exact nomatch h
    | false =>
      rw [h1] at h
      cases hm with
      | head => exact h1
      | tail _ htl => exact anyAddrIsInertRole_eq_false h a' htl

private theorem mem_nonInertBindingAddrs :
    ∀ {bs : List WRoleBinding} {b : WRoleBinding},
      b ∈ bs →
      roleIdxIsNeverInstalled b.roleIdx = false →
      b.addr ∈ nonInertBindingAddrs bs
  | [], _, hm, _ => nomatch hm
  | b' :: rest, b, hm, hni => by
    unfold nonInertBindingAddrs
    cases hm with
    | head =>
      rw [hni]
      exact List.Mem.head _
    | tail _ htl =>
      cases roleIdxIsNeverInstalled b'.roleIdx with
      | true => exact mem_nonInertBindingAddrs htl hni
      | false => exact List.Mem.tail _ (mem_nonInertBindingAddrs htl hni)

private theorem digestWordsInList_mem {target : DigestWords} :
    ∀ {xs : DigestWordsList},
      digestWordsInList target xs = true →
      target ∈ digestWordsListToList xs
  | .nil, h => nomatch h
  | .cons hd tl, h => by
    unfold digestWordsInList at h
    unfold digestWordsListToList
    cases heq : digestWordsEq target hd with
    | true =>
      rw [digestWordsEq_eq_true heq]
      exact List.Mem.head _
    | false =>
      rw [heq] at h
      exact List.Mem.tail _ (digestWordsInList_mem h)

theorem checkTrailingRest_eq_nil {validator : Nat} {rest : ByteList}
    (hval : validator = 3 ∨ validator = 4)
    (ht : checkTrailingRest validator rest = true) :
    rest = .nil := by
  rcases hval with rfl | rfl <;>
    (unfold checkTrailingRest at ht; cases rest <;> first | rfl | exact nomatch ht)

private theorem model_and_consistent_of_bundle (V : Type w) [SetTheory V]
    {env : Env .anon} (hb : KernelModelBundle V env) :
    Nonempty (Ix.Kernel.Model V env) ∧ Ix.Kernel.Consistent env := by
  obtain ⟨_, ⟨M, _⟩, _, _⟩ := hb
  exact ⟨⟨M⟩, Ix.Kernel.consistent_of_model V ⟨M⟩⟩

/-! ## Section 4: Direct Per-Variant Semantic Soundness of `IxCCAiur.IxVM.verify` -/

/-- Full non-vacuous semantic conclusion for an accepted self-contained `Check` claim
under `IxCCAiur.IxVM.verify p d0..d7 = 1` (`H2` + `M1`). -/
def CheckSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pTarget : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .check ∧
    isCheckValidator hdr.validator = true ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddrWords pCtx.rest = pTarget ∧
    pTarget.ok = true ∧
    parseOptAddrWords pTarget.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    checkTrailingRest hdr.validator pAsm.rest = true ∧
    (ByteListOk p.claim → (hdr.validator = 3 ∨ hdr.validator = 4) →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.check
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfDigestWords pTarget.addr)
          none)) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    addrIsInertRole rt pTarget.addr = false ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    SeedStoredInEnv rt p env pTarget.addr

/-- Full non-vacuous semantic conclusion for an accepted self-contained `CheckEnv` claim
under `IxCCAiur.IxVM.verify p d0..d7 = 1` (`H2` + `M1`). -/
def CheckEnvSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pRoot : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (seeds : List DigestWords) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .checkEnv ∧
    isCheckValidator hdr.validator = true ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddrWords pCtx.rest = pRoot ∧
    pRoot.ok = true ∧
    parseOptAddrWords pRoot.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    checkTrailingRest hdr.validator pAsm.rest = true ∧
    (ByteListOk p.claim → (hdr.validator = 3 ∨ hdr.validator = 4) →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.checkEnv
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfDigestWords pRoot.addr)
          none)) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    AuthATreeIn p pRoot.addr seeds ∧
    seeds ≠ [] ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    (∀ a ∈ seeds, addrIsInertRole rt a = false ∧ SeedStoredInEnv rt p env a)

/-- Full non-vacuous semantic conclusion for an accepted self-contained `Eval` claim
under `IxCCAiur.IxVM.verify p d0..d7 = 1` (`M2` + `A2-F7` + `B2-4`). -/
def EvalSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pIn pOut : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (env : Env .anon)
    (hsem : EvalSound.EvalPairSemantic env (keyOfAddr rt pIn.addr) (keyOfAddr rt pOut.addr)),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .eval ∧
    hdr.validator = 3 ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddrWords pCtx.rest = pIn ∧
    pIn.ok = true ∧
    parseAddrWords pIn.rest = pOut ∧
    pOut.ok = true ∧
    parseOptAddrWords pOut.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    pAsm.rest = .nil ∧
    (ByteListOk p.claim →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.eval
          { spec := addressOfDigestWords specDigestWords
            binding := addressOfDigestWords pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfDigestWords pCtx.axiomsAddr) else none
            bindingAssumed := false
            literalClass := false }
          (addressOfDigestWords pIn.addr)
          (addressOfDigestWords pOut.addr)
          none)) ∧
    AuthRoleTableIn p pCtx.bindingAddr rt ∧
    (pCtx.hasAxioms = true → ∃ axLeaves, AuthATreeIn p pCtx.axiomsAddr axLeaves) ∧
    AuthConstStrictIn p pIn.addr ∧
    AuthConstStrictIn p pOut.addr ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    ThmTyped env ∧
    Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
    (∃ M : Ix.Kernel.Model V env,
      (∀ φ : LevelParam → Nat,
        M.cval (keyOfAddr rt pIn.addr) φ = M.cval (keyOfAddr rt pOut.addr) φ) ∧
      (∀ (hintIn : ReducibilityHint),
        env.find? (keyOfAddr rt pIn.addr) = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          Denotes M.cval env φ ρ hsem.vIn (M.cval (keyOfAddr rt pIn.addr) φ) ∧
          Denotes M.cval env φ ρ hsem.vOut (M.cval (keyOfAddr rt pIn.addr) φ))) ∧
    (hsem.cvIn.levelParams = [] →
      Ix.Kernel.Rules.DefEq env 0 (.const (keyOfAddr rt pIn.addr) []) (.const (keyOfAddr rt pOut.addr) []) ∧
      Ix.DynamicLink.GroundedEval env
        (.const (keyOfAddr rt pIn.addr) []) (.const (keyOfAddr rt pOut.addr) []) hsem.cvIn.type)

/-- Full non-vacuous semantic conclusion for an accepted `Binding` claim under
`IxCCAiur.IxVM.verify p d0..d7 = 1` (`M2` + `M3` + `B2-1` + `B2-3`). -/
def BindingSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pSpec pBind : ParseAddrWords) (rt : WRoleTable)
    (ctx : FinalEnv .anon) (env : Env .anon) (ev : Evidences .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .binding ∧
    hdr.validator = 3 ∧
    parseAddrWords hdr.rest = pSpec ∧
    pSpec.ok = true ∧
    pSpec.addr = specDigestWords ∧
    parseAddrWords pSpec.rest = pBind ∧
    pBind.ok = true ∧
    pBind.rest = .nil ∧
    (ByteListOk p.claim →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.binding (addressOfDigestWords specDigestWords) (addressOfDigestWords pBind.addr))) ∧
    AuthRoleTableIn p pBind.addr rt ∧
    allRolesBoundB rt = true ∧
    (∀ r : Role, ∃ b ∈ rt.bound, b.roleIdx = roleIdx r) ∧
    PrimEqnsBridge.AllEqnsBound rt ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    EnvWF env ∧
    RecCtorsResolved env ∧
    NatOpGuardInv env ∧
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    Nonempty (Ix.Kernel.Model V env) ∧
    Ix.Kernel.Consistent env ∧
    (∀ b ∈ rt.bound, roleIdxIsNeverInstalled b.roleIdx = false → SeedStoredInEnv rt p env b.addr) ∧
    checkRoleEquationsPure ctx rt ev = true ∧
    (ctx.hasStr = true →
     PrimEqnsBridge.BindingRoleShapes env →
     PrimEqnsBridge.EqnCheckSideCond ctx env →
     Ix.Kernel.Binding.PrimEqnEnv env ∧ ∀ pe : PrimEnable, PrimEnableValid pe env) ∧
    (ctx.hasStr = true →
     PrimEqnsBridge.checkBindingRoleShapesMinFinal ctx = true →
     PrimEqnsBridge.checkRoleEquationsStrict ctx rt ev = true →
     Ix.Kernel.Binding.PrimEqnEnv env ∧ ∀ pe : PrimEnable, PrimEnableValid pe env)

/-- Semantic conclusion for an accepted `Contains` claim under `IxCCAiur.IxVM.verify p d0..d7 = 1`. -/
def ContainsSemantic (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pTree pTarget : ParseAddrWords) (leaves : List DigestWords),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .contains ∧
    hdr.validator = 0 ∧
    parseAddrWords hdr.rest = pTree ∧
    pTree.ok = true ∧
    parseAddrWords pTree.rest = pTarget ∧
    pTarget.ok = true ∧
    pTarget.rest = .nil ∧
    (ByteListOk p.claim →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.contains (addressOfDigestWords pTree.addr) (addressOfDigestWords pTarget.addr))) ∧
    AuthATreeIn p pTree.addr leaves ∧
    pTarget.addr ∈ leaves

/-- **Headline Theorem 1 (`H2` + `M1`): Self-contained `Check` semantic soundness directly on
`IxCCAiur.IxVM.verify p d0..d7 = 1`.** -/
theorem verify_check_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    CheckSelfContainedSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      have hNoAsmC : checkStoreFrontier p.index hdr.validator hdr.rest = none := by
        unfold claimStoreFrontier at hNoAsm
        rw [hrc] at hNoAsm; dsimp only at hNoAsm
        rw [← hhdr, hok, hKind] at hNoAsm
        exact hNoAsm
      unfold verifyCheckStore at h
      cases hprep : prepareCheckStore p.index hdr.validator hdr.rest with
      | none => rw [hprep] at h; exact nomatch h
      | some prep =>
        rw [hprep] at h; dsimp only at h
        cases prep with
        | compositional rt st _ =>
          have hsome : checkStoreFrontier p.index hdr.validator hdr.rest = some (rt, st) := by
            unfold checkStoreFrontier; rw [hprep]
          rw [hNoAsmC] at hsome; exact nomatch hsome
        | selfContained rt st seeds ds ev preOk =>
          cases hrun : runCertifiedKernelTrie preOk ev ds with
          | none => rw [hrun] at h; exact nomatch h
          | some res =>
            obtain ⟨ctx, env⟩ := res
            rw [hrun] at h; dsimp only at h
            cases hseeds : seedsStored rt blake3PureWords st ctx.trie seeds with
            | false => rw [hseeds] at h; exact nomatch h
            | true =>
              unfold prepareCheckStore at hprep
              cases hval : isCheckValidator hdr.validator with
              | false => rw [hval] at hprep; exact nomatch hprep
              | true =>
                rw [hval] at hprep; dsimp only at hprep
                set pCtx := parseClaimContext hdr.rest with hpCtx
                cases hcok : pCtx.ok with
                | false => rw [hcok] at hprep; exact nomatch hprep
                | true =>
                  rw [hcok] at hprep; dsimp only at hprep
                  set pTarget := parseAddrWords pCtx.rest with hpTarget
                  cases htok : pTarget.ok with
                  | false => rw [htok] at hprep; exact nomatch hprep
                  | true =>
                    rw [htok] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddrWords pTarget.rest with hpAsm
                    cases haok : pAsm.ok with
                    | false => rw [haok] at hprep; exact nomatch hprep
                    | true =>
                      rw [haok] at hprep; dsimp only at hprep
                      cases htr : checkTrailingRest hdr.validator pAsm.rest with
                      | false => rw [htr] at hprep; exact nomatch hprep
                      | true =>
                        rw [htr] at hprep; dsimp only at hprep
                        cases hax : axiomsTreeOkStore p.index pCtx.hasAxioms pCtx.axiomsAddr with
                        | false => rw [hax] at hprep; exact nomatch hprep
                        | true =>
                          rw [hax] at hprep; dsimp only at hprep
                          cases hrt : loadRoleTableStore p.index pCtx.bindingAddr with
                          | none => rw [hrt] at hprep; exact nomatch hprep
                          | some rt' =>
                            rw [hrt] at hprep; dsimp only at hprep
                            cases hinert : addrIsInertRole rt' pTarget.addr with
                            | true => rw [hinert] at hprep; exact nomatch hprep
                            | false =>
                              rw [hinert] at hprep; dsimp only at hprep
                              cases hasm : pAsm.hasAddr with
                              | true =>
                                rw [hasm] at hprep; dsimp only at hprep
                                cases htrA : (loadAssumptionTreeStore p.index pAsm.addr).ok with
                                | false => rw [htrA] at hprep; exact nomatch hprep
                                | true =>
                                  rw [htrA] at hprep; dsimp only at hprep
                                  cases hmemA : addrSetContains (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore p.index pAsm.addr).leaves) pTarget.addr with
                                  | true => rw [hmemA] at hprep; exact nomatch hprep
                                  | false =>
                                    rw [hmemA] at hprep; dsimp only at hprep
                                    cases hpo : collectOwnedSetEnvStoreFuel p.index rt' false
                                        (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore p.index pAsm.addr).leaves)
                                        .empty claimWalkFuel [.enter pTarget.addr false] .empty default with
                                    | none => rw [hpo] at hprep; exact nomatch hprep
                                    | some po =>
                                      obtain ⟨ownedSet, stPre⟩ := po
                                      rw [hpo] at hprep; dsimp only at hprep
                                      cases hcol : collectStoreFuel p.index rt' true false
                                          (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore p.index pAsm.addr).leaves)
                                          ownedSet claimWalkFuel [.enter pTarget.addr false false] .empty
                                          { (default : LoadedEnv) with consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor } with
                                      | none => rw [hcol] at hprep; exact nomatch hprep
                                      | some st1 =>
                                        rw [hcol] at hprep; dsimp only at hprep
                                        cases hprom : promoteAssumedModeledLoopStore p.index rt' false .empty [pTarget.addr] 8
                                            (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore p.index pAsm.addr).leaves)
                                            ownedSet .empty stPre st1 with
                                        | none => rw [hprom] at hprep; exact nomatch hprep
                                        | some stF =>
                                          rw [hprom] at hprep; dsimp only at hprep
                                          cases hstA : addrSetContains stF.assumedSet pTarget.addr with
                                          | true => rw [hstA] at hprep; exact nomatch hprep
                                          | false => rw [hstA] at hprep; exact nomatch hprep
                              | false =>
                                rw [hasm] at hprep; dsimp only at hprep
                                cases hcol : collectStoreFuel p.index rt' false false .empty .empty claimWalkFuel
                                    [.enter pTarget.addr false false] .empty
                                    { (default : LoadedEnv) with
                                      consts := (default : LoadedEnv).consts
                                      blobs := (default : LoadedEnv).blobs
                                      recsByMajor := (default : LoadedEnv).recsByMajor } with
                                | none => rw [hcol] at hprep; exact nomatch hprep
                                | some st1 =>
                                  rw [hcol] at hprep; dsimp only at hprep
                                  cases hstA : addrSetContains st1.assumedSet pTarget.addr with
                                  | true => rw [hstA] at hprep; exact nomatch hprep
                                  | false =>
                                    rw [hstA] at hprep; dsimp only at hprep
                                    cases hbd : buildDeclsFromLoaded rt' blake3PureWords st1 with
                                    | none => rw [hbd] at hprep; exact nomatch hprep
                                    | some bd =>
                                      obtain ⟨ds', ev', preOk'⟩ := bd
                                      rw [hbd] at hprep; dsimp only at hprep
                                      cases hprep
                                      obtain ⟨_, _, hfind, _, _, _, _, hEnv, _⟩ :=
                                        PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
                                      have hB := kernelModelBundle_of_envModelT V hEnv
                                      obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
                                      obtain ⟨hAuthC, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                        (default_loadedEnv_authStrict p.index)
                                        (default_loadedEnv_visitedStrict p.index)
                                        (fun _ _ hm => by cases hm with | tail _ hm' => exact nomatch hm')
                                      have hTargetStored : SeedStoredInEnv rt p env pTarget.addr :=
                                        seedsStored_sound hAuthC hfind hseeds pTarget.addr (List.Mem.head [])
                                      refine ⟨hhash, hdr, pCtx, pTarget, pAsm, rt, env,
                                        hhdr.symm, hok, hKind, hval, hpCtx.symm, hcok,
                                        hpTarget.symm, htok, hpAsm.symm, haok, hasm, htr,
                                        ?_, loadRoleTableStore_sound hrt, ?_, hinert,
                                        hEnv, hB, hMod, hCons, hTargetStored⟩
                                      · intro hByteOk hVal34
                                        have hEnd := checkTrailingRest_eq_nil hVal34 htr
                                        have hDe := wireCheck_refines_claimDe hByteOk hhdr.symm hok hKind hVal34
                                          hpCtx.symm hcok hpTarget.symm htok hpAsm.symm haok hEnd
                                        simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                      · intro hhasAx
                                        rw [hhasAx] at hax
                                        exact axiomsTreeOkStore_sound hax

/-- **Headline Theorem 2 (`H2` + `M1`): Self-contained `CheckEnv` semantic soundness directly on
`IxCCAiur.IxVM.verify p d0..d7 = 1`.** -/
theorem verify_checkEnv_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    CheckEnvSelfContainedSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      have hNoAsmC : checkEnvStoreFrontier p.index hdr.validator hdr.rest = none := by
        unfold claimStoreFrontier at hNoAsm
        rw [hrc] at hNoAsm; dsimp only at hNoAsm
        rw [← hhdr, hok, hKind] at hNoAsm
        exact hNoAsm
      unfold verifyCheckEnvStore at h
      cases hprep : prepareCheckEnvStore p.index hdr.validator hdr.rest with
      | none => rw [hprep] at h; exact nomatch h
      | some prep =>
        rw [hprep] at h; dsimp only at h
        cases prep with
        | compositional rt st _ =>
          have hsome : checkEnvStoreFrontier p.index hdr.validator hdr.rest = some (rt, st) := by
            unfold checkEnvStoreFrontier; rw [hprep]
          rw [hNoAsmC] at hsome; exact nomatch hsome
        | selfContained rt st seeds ds ev preOk =>
          cases hrun : runCertifiedKernelTrie preOk ev ds with
          | none => rw [hrun] at h; exact nomatch h
          | some res =>
            obtain ⟨ctx, env⟩ := res
            rw [hrun] at h; dsimp only at h
            cases hseeds : seedsStored rt blake3PureWords st ctx.trie seeds with
            | false => rw [hseeds] at h; exact nomatch h
            | true =>
              unfold prepareCheckEnvStore at hprep
              cases hval : isCheckValidator hdr.validator with
              | false => rw [hval] at hprep; exact nomatch hprep
              | true =>
                rw [hval] at hprep; dsimp only at hprep
                set pCtx := parseClaimContext hdr.rest with hpCtx
                cases hcok : pCtx.ok with
                | false => rw [hcok] at hprep; exact nomatch hprep
                | true =>
                  rw [hcok] at hprep; dsimp only at hprep
                  set pRoot := parseAddrWords pCtx.rest with hpRoot
                  cases hrok : pRoot.ok with
                  | false => rw [hrok] at hprep; exact nomatch hprep
                  | true =>
                    rw [hrok] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddrWords pRoot.rest with hpAsm
                    cases haok : pAsm.ok with
                    | false => rw [haok] at hprep; exact nomatch hprep
                    | true =>
                      rw [haok] at hprep; dsimp only at hprep
                      cases htr : checkTrailingRest hdr.validator pAsm.rest with
                      | false => rw [htr] at hprep; exact nomatch hprep
                      | true =>
                        rw [htr] at hprep; dsimp only at hprep
                        cases hax : axiomsTreeOkStore p.index pCtx.hasAxioms pCtx.axiomsAddr with
                        | false => rw [hax] at hprep; exact nomatch hprep
                        | true =>
                          rw [hax] at hprep; dsimp only at hprep
                          cases hrt : loadRoleTableStore p.index pCtx.bindingAddr with
                          | none => rw [hrt] at hprep; exact nomatch hprep
                          | some rt' =>
                            rw [hrt] at hprep; dsimp only at hprep
                            set rootRes := loadAssumptionTreeStore p.index pRoot.addr with hrootRes
                            cases hrootOk : rootRes.ok with
                            | false => rw [hrootOk] at hprep; exact nomatch hprep
                            | true =>
                              rw [hrootOk] at hprep; dsimp only at hprep
                              cases hleaves : rootRes.leaves with
                              | nil => rw [hleaves] at hprep; exact nomatch hprep
                              | cons hdLeaf tlLeaf =>
                                rw [hleaves] at hprep; dsimp only at hprep
                                set ownedList := digestWordsListToList (.cons hdLeaf tlLeaf)
                                cases hinert : anyAddrIsInertRole rt' ownedList with
                                | true => rw [hinert] at hprep; exact nomatch hprep
                                | false =>
                                  rw [hinert] at hprep; dsimp only at hprep
                                  cases hasm : pAsm.hasAddr with
                                  | true =>
                                    rw [hasm] at hprep; dsimp only at hprep
                                    cases htrA : (loadAssumptionTreeStore p.index pAsm.addr).ok with
                                    | false => rw [htrA] at hprep; exact nomatch hprep
                                    | true =>
                                      rw [htrA] at hprep; dsimp only at hprep
                                      set asmSet := addrSetOfDigestWordsList .empty (loadAssumptionTreeStore p.index pAsm.addr).leaves
                                      cases hdisj : anyDigestInSet asmSet ownedList with
                                      | true => rw [hdisj] at hprep; exact nomatch hprep
                                      | false =>
                                        rw [hdisj] at hprep; dsimp only at hprep
                                        set origOwnedSet := addrSetOfDigestWordsList .empty (.cons hdLeaf tlLeaf)
                                        cases hpo : collectOwnedSetEnvStoreFuel p.index rt' true asmSet origOwnedSet claimWalkFuel
                                            (mkOwnedSetItems true ownedList) .empty default with
                                        | none => rw [hpo] at hprep; exact nomatch hprep
                                        | some po =>
                                          obtain ⟨ownedSet, stPre⟩ := po
                                          rw [hpo] at hprep; dsimp only at hprep
                                          cases hcol : collectStoreFuel p.index rt' true true asmSet ownedSet claimWalkFuel
                                              (mkWorkItems true ownedList) .empty
                                              { (default : LoadedEnv) with consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor } with
                                          | none => rw [hcol] at hprep; exact nomatch hprep
                                          | some st1 =>
                                            rw [hcol] at hprep; dsimp only at hprep
                                            cases hprom : promoteAssumedModeledLoopStore p.index rt' true origOwnedSet ownedList 8
                                                asmSet ownedSet .empty stPre st1 with
                                            | none => rw [hprom] at hprep; exact nomatch hprep
                                            | some stF =>
                                              rw [hprom] at hprep; dsimp only at hprep
                                              cases hstA : anyDigestInSet stF.assumedSet ownedList with
                                              | true => rw [hstA] at hprep; exact nomatch hprep
                                              | false => rw [hstA] at hprep; exact nomatch hprep
                                  | false =>
                                    rw [hasm] at hprep; dsimp only at hprep
                                    cases hdisj : anyDigestInSet .empty ownedList with
                                    | true => rw [hdisj] at hprep; exact nomatch hprep
                                    | false =>
                                      rw [hdisj] at hprep; dsimp only at hprep
                                      set origOwnedSet := addrSetOfDigestWordsList .empty (.cons hdLeaf tlLeaf)
                                      cases hcol : collectStoreFuel p.index rt' false false .empty origOwnedSet claimWalkFuel
                                          (mkWorkItems false ownedList) .empty
                                          { (default : LoadedEnv) with
                                            consts := (default : LoadedEnv).consts
                                            blobs := (default : LoadedEnv).blobs
                                            recsByMajor := (default : LoadedEnv).recsByMajor } with
                                      | none => rw [hcol] at hprep; exact nomatch hprep
                                      | some st1 =>
                                        rw [hcol] at hprep; dsimp only at hprep
                                        cases hstA : anyDigestInSet st1.assumedSet ownedList with
                                        | true => rw [hstA] at hprep; exact nomatch hprep
                                        | false =>
                                          rw [hstA] at hprep; dsimp only at hprep
                                          cases hbd : buildDeclsFromLoaded rt' blake3PureWords st1 with
                                          | none => rw [hbd] at hprep; exact nomatch hprep
                                          | some bd =>
                                            obtain ⟨ds', ev', preOk'⟩ := bd
                                            rw [hbd] at hprep; dsimp only at hprep
                                            cases hprep
                                            obtain ⟨_, _, hfind, _, _, _, _, hEnv, _⟩ :=
                                              PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
                                            have hB := kernelModelBundle_of_envModelT V hEnv
                                            obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
                                            obtain ⟨hAuthC, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                              (default_loadedEnv_authStrict p.index)
                                              (default_loadedEnv_visitedStrict p.index)
                                              (fun a b hm => absurd hm (not_exit_mem_mkWorkItems false ownedList a b))
                                            have hAuthTree : AuthATreeIn p pRoot.addr ownedList := by
                                              have ht := loadAssumptionTreeStore_sound hrootRes.symm hrootOk
                                              rw [hleaves] at ht
                                              exact ht
                                            have hSeedsNe : ownedList ≠ [] := by
                                              change hdLeaf :: digestWordsListToList tlLeaf ≠ []
                                              simp
                                            have hAllStored := seedsStored_sound hAuthC hfind hseeds
                                            have hAllNonInert := anyAddrIsInertRole_eq_false hinert
                                            refine ⟨hhash, hdr, pCtx, pRoot, pAsm, rt, ownedList, env,
                                              hhdr.symm, hok, hKind, hval, hpCtx.symm, hcok,
                                              hpRoot.symm, hrok, hpAsm.symm, haok, hasm, htr,
                                              ?_, loadRoleTableStore_sound hrt, ?_, hAuthTree, hSeedsNe,
                                              hEnv, hB, hMod, hCons,
                                              fun a ha => ⟨hAllNonInert a ha, hAllStored a ha⟩⟩
                                            · intro hByteOk hVal34
                                              have hEnd := checkTrailingRest_eq_nil hVal34 htr
                                              have hDe := wireCheckEnv_refines_claimDe hByteOk hhdr.symm hok hKind hVal34
                                                hpCtx.symm hcok hpRoot.symm hrok hpAsm.symm haok hEnd
                                              simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                            · intro hhasAx
                                              rw [hhasAx] at hax
                                              exact axiomsTreeOkStore_sound hax

/-- **Headline Theorem 3 (`M2` + `A2-F7` + `B2-4`): Self-contained `Eval` semantic soundness
directly on `IxCCAiur.IxVM.verify p d0..d7 = 1`.** -/
theorem verify_eval_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .eval)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    EvalSelfContainedSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      have hNoAsmE : evalStoreFrontier p.index hdr.validator hdr.rest = none := by
        unfold claimStoreFrontier at hNoAsm
        rw [hrc] at hNoAsm; dsimp only at hNoAsm
        rw [← hhdr, hok, hKind] at hNoAsm
        exact hNoAsm
      unfold verifyEvalStore at h
      cases hprep : prepareEvalStore p.index hdr.validator hdr.rest with
      | none => rw [hprep] at h; exact nomatch h
      | some pe =>
        rw [hprep] at h; dsimp only at h
        cases hk0 : pe.kernel with
        | compositional rt st _ =>
          have hsome : evalStoreFrontier p.index hdr.validator hdr.rest = some (rt, st) := by
            unfold evalStoreFrontier; rw [hprep]; dsimp only; rw [hk0]
          rw [hNoAsmE] at hsome; exact nomatch hsome
        | selfContained rt st _ ds ev preOk =>
          rw [hk0] at h; dsimp only at h
          cases hrun : runCertifiedKernelTrie preOk ev ds with
          | none => rw [hrun] at h; exact nomatch h
          | some res =>
            obtain ⟨ctx, env⟩ := res
            rw [hrun] at h; dsimp only at h
            unfold prepareEvalStore at hprep
            cases hval : Nat.beq hdr.validator 3 with
            | false => rw [hval] at hprep; exact nomatch hprep
            | true =>
              rw [hval] at hprep; dsimp only at hprep
              have hvalEq : hdr.validator = 3 := Nat.eq_of_beq_eq_true hval
              set pCtx := parseClaimContext hdr.rest with hpCtx
              cases hcok : pCtx.ok with
              | false => rw [hcok] at hprep; exact nomatch hprep
              | true =>
                rw [hcok] at hprep; dsimp only at hprep
                set pIn := parseAddrWords pCtx.rest with hpIn
                cases hiok : pIn.ok with
                | false => rw [hiok] at hprep; exact nomatch hprep
                | true =>
                  rw [hiok] at hprep; dsimp only at hprep
                  set pOut := parseAddrWords pIn.rest with hpOut
                  cases hook : pOut.ok with
                  | false => rw [hook] at hprep; exact nomatch hprep
                  | true =>
                    rw [hook] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddrWords pOut.rest with hpAsm
                    cases haok : pAsm.ok with
                    | false => rw [haok] at hprep; exact nomatch hprep
                    | true =>
                      rw [haok] at hprep; dsimp only at hprep
                      cases hprest : pAsm.rest with
                      | cons _ _ => rw [hprest] at hprep; exact nomatch hprep
                      | nil =>
                        rw [hprest] at hprep; dsimp only at hprep
                        cases hax : axiomsTreeOkStore p.index pCtx.hasAxioms pCtx.axiomsAddr with
                        | false => rw [hax] at hprep; exact nomatch hprep
                        | true =>
                          rw [hax] at hprep; dsimp only at hprep
                          cases hrt : loadRoleTableStore p.index pCtx.bindingAddr with
                          | none => rw [hrt] at hprep; exact nomatch hprep
                          | some rt' =>
                            rw [hrt] at hprep; dsimp only at hprep
                            cases hasm : pAsm.hasAddr with
                            | true =>
                              rw [hasm] at hprep; dsimp only at hprep
                              cases htrA : (loadAssumptionTreeStore p.index pAsm.addr).ok with
                              | false => rw [htrA] at hprep; exact nomatch hprep
                              | true =>
                                rw [htrA] at hprep; dsimp only at hprep
                                set asmSet := addrSetOfDigestWordsList .empty (loadAssumptionTreeStore p.index pAsm.addr).leaves
                                cases hmemA : (addrSetContains asmSet pIn.addr || addrSetContains asmSet pOut.addr) with
                                | true => rw [hmemA] at hprep; exact nomatch hprep
                                | false =>
                                  rw [hmemA] at hprep; dsimp only at hprep
                                  cases hpo : collectOwnedSetEnvStoreFuel p.index rt' false asmSet .empty claimWalkFuel
                                      [.enter pIn.addr false, .enter pOut.addr false] .empty default with
                                  | none => rw [hpo] at hprep; exact nomatch hprep
                                  | some po =>
                                    obtain ⟨ownedSet, stPre⟩ := po
                                    rw [hpo] at hprep; dsimp only at hprep
                                    cases hcol : collectStoreFuel p.index rt' true false asmSet ownedSet claimWalkFuel
                                        [.enter pIn.addr false false, .enter pOut.addr false false] .empty
                                        { (default : LoadedEnv) with consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor } with
                                    | none => rw [hcol] at hprep; exact nomatch hprep
                                    | some st1 =>
                                      rw [hcol] at hprep; dsimp only at hprep
                                      cases hprom : promoteAssumedModeledLoopStore p.index rt' false .empty [pIn.addr, pOut.addr] 8
                                          asmSet ownedSet .empty stPre st1 with
                                      | none => rw [hprom] at hprep; exact nomatch hprep
                                      | some stF =>
                                        rw [hprom] at hprep; dsimp only at hprep
                                        cases hstA : (addrSetContains stF.assumedSet pIn.addr || addrSetContains stF.assumedSet pOut.addr) with
                                        | true => rw [hstA] at hprep; exact nomatch hprep
                                        | false =>
                                          rw [hstA] at hprep; dsimp only at hprep
                                          cases hprep
                                          exact nomatch hk0
                            | false =>
                              rw [hasm] at hprep; dsimp only at hprep
                              cases hcol : collectStoreFuel p.index rt' false false .empty .empty claimWalkFuel
                                  [.enter pIn.addr false false, .enter pOut.addr false false] .empty
                                  { (default : LoadedEnv) with
                                    consts := (default : LoadedEnv).consts
                                    blobs := (default : LoadedEnv).blobs
                                    recsByMajor := (default : LoadedEnv).recsByMajor } with
                              | none => rw [hcol] at hprep; exact nomatch hprep
                              | some st1 =>
                                rw [hcol] at hprep; dsimp only at hprep
                                cases hstA : (addrSetContains st1.assumedSet pIn.addr || addrSetContains st1.assumedSet pOut.addr) with
                                | true => rw [hstA] at hprep; exact nomatch hprep
                                | false =>
                                  rw [hstA] at hprep; dsimp only at hprep
                                  cases hbd : buildDeclsFromLoaded rt' blake3PureWords st1 with
                                  | none => rw [hbd] at hprep; exact nomatch hprep
                                  | some bd =>
                                    obtain ⟨ds', ev', preOk'⟩ := bd
                                    rw [hbd] at hprep; dsimp only at hprep
                                    cases hprep
                                    dsimp only at hk0 h
                                    cases hk0
                                    obtain ⟨hfa, hfindEq, hrc, hprim, hEnv, hTT⟩ :=
                                      EvalSound.runCertifiedKernelTrie_full V hrun
                                    have hB := kernelModelBundle_of_envModelT V hEnv
                                    obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
                                    have hThmClosed : ∀ cv v, env.find? (keyOfAddr rt pIn.addr) = some (.thmInfo cv v) →
                                        v.hasFvar = false ∧ v.looseBVarsBounded 0 = true :=
                                      fun cv v hf => let ht := hTT (keyOfAddr rt pIn.addr) cv v hf; ⟨ht.1, ht.2.1⟩
                                    obtain ⟨hsem⟩ := EvalSound.checkEvalEnvPair_sound_semantic
                                      hEnv hfa hfindEq hrc hprim hThmClosed h
                                    obtain ⟨hdef, hmodEq⟩ := hsem.defEq_and_model hEnv
                                    obtain ⟨_, hEnt⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                      (default_loadedEnv_authStrict p.index)
                                      (default_loadedEnv_visitedStrict p.index)
                                      (fun _ _ hm => by
                                        cases hm with
                                        | tail _ hm1 =>
                                          cases hm1 with
                                          | tail _ hm2 => exact nomatch hm2)
                                    have hAuthIn : AuthConstStrictIn p pIn.addr :=
                                      authConstStore_to_verifyParams (hEnt pIn.addr false (List.Mem.head _))
                                    have hAuthOut : AuthConstStrictIn p pOut.addr :=
                                      authConstStore_to_verifyParams (hEnt pOut.addr false (List.Mem.tail _ (List.Mem.head _)))
                                    refine ⟨hhash, hdr, pCtx, pIn, pOut, pAsm, rt, env, hsem,
                                      hhdr.symm, hok, hKind, hvalEq, hpCtx.symm, hcok,
                                      hpIn.symm, hiok, hpOut.symm, hook, hpAsm.symm, haok, hasm, hprest,
                                      ?_, loadRoleTableStore_sound hrt, ?_, hAuthIn, hAuthOut,
                                      hEnv, hB, hMod, hCons, hTT, hdef, hmodEq,
                                      fun hlps => hsem.groundedEval_of_mono_uncond hTT hlps⟩
                                    · intro hByteOk
                                      have hDe := wireEval_refines_claimDe hByteOk hhdr.symm hok hKind hvalEq
                                        hpCtx.symm hcok hpIn.symm hiok hpOut.symm hook hpAsm.symm haok hprest
                                      simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                    · intro hhasAx
                                      rw [hhasAx] at hax
                                      exact axiomsTreeOkStore_sound hax

/-- **Headline Theorem 4 (`M2` + `M3` + `B2-1` + `B2-3`): `Binding` semantic soundness directly
on `IxCCAiur.IxVM.verify p d0..d7 = 1`.** -/
theorem verify_binding_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .binding) :
    BindingSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      obtain ⟨hvalEq, pSpec, pBind, rt, st, _, ev, _, ctx, env,
        hpSpec, hSpecOk, hSpecAddr, hpBind, hBindOk, hBindRest, hrt, hallB,
        hallR, hallE, hcol, _, _, _, hfa, hfind, hwf, _, hrcEnv, hnop, hEnv, _,
        hchk, hseeds, hPrimPred, hPrimExec⟩ :=
        PrimEqnsBridge.verifyBindingStore_semantic_bridge V h
      have hB := kernelModelBundle_of_envModelT V hEnv
      obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
      obtain ⟨hAuthC, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
        (default_loadedEnv_authStrict p.index)
        (default_loadedEnv_visitedStrict p.index)
        (fun a b hm => by
          rcases mem_listAppendWorkItem.mp hm with h1 | h2
          · exact absurd h1 (not_exit_mem_mkWorkItems false _ a b)
          · exact absurd h2 (not_exit_mem_mkWorkItems false _ a b))
      have hAllSeeds := seedsStored_sound hAuthC hfind hseeds
      refine ⟨hhash, hdr, pSpec, pBind, rt, ctx, env, ev,
        hhdr.symm, hok, hKind, hvalEq, hpSpec, hSpecOk, hSpecAddr,
        hpBind, hBindOk, hBindRest, ?_, loadRoleTableStore_sound hrt, hallB,
        hallR, hallE, hfa, hfind, hwf, hrcEnv, hnop, hEnv, hB, hMod, hCons,
        fun b hb hni => hAllSeeds b.addr (mem_nonInertBindingAddrs hb hni),
        hchk, hPrimPred, hPrimExec⟩
      intro hByteOk
      have hSpecEq : digestWordsEq pSpec.addr specDigestWords = true := by
        rw [hSpecAddr]; exact digestWordsEq_refl specDigestWords
      exact wireBinding_refines_claimDe hByteOk hhdr.symm hok hKind hvalEq
        hpSpec hSpecOk hSpecEq hpBind hBindOk hBindRest

/-- Downstream composition (`M3` / `B2-3`): any verified typing environment `envT` extending a
`PrimEqnEnv`-certified Binding environment `envB` (`EnvExt envB envT`) inherits
`Ix.Kernel.PrimEnableValid pe envT` for every `PrimEnable` configuration `pe`. -/
theorem verify_binding_primEnableValid_weaken {envB envT : Env .anon}
    (hpe : Ix.Kernel.Binding.PrimEqnEnv envB)
    (hext : EnvExt envB envT) (pe : PrimEnable) :
    PrimEnableValid pe envT :=
  PrimEqnsBridge.primEnableValid_of_primEqnEnv_weaken hpe hext pe

/-- **Headline Theorem 5: `Contains` semantic soundness directly on
`IxCCAiur.IxVM.verify p d0..d7 = 1`.** -/
theorem verify_contains_semantic
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .contains) :
    ContainsSemantic p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rw [hrc] at h; exact nomatch h
  | some claimBytes =>
    rw [hrc] at h; dsimp only at h
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rw [hok] at h; exact nomatch h
    | true =>
      rw [hok] at h; dsimp only at h
      rw [hKind] at h; dsimp only at h
      unfold verifyContainsStore at h
      cases hval : Nat.beq hdr.validator 0 with
      | false => rw [hval] at h; exact nomatch h
      | true =>
        rw [hval] at h; dsimp only at h
        have hvalEq : hdr.validator = 0 := Nat.eq_of_beq_eq_true hval
        set pTree := parseAddrWords hdr.rest with hpTree
        cases htok : pTree.ok with
        | false => rw [htok] at h; exact nomatch h
        | true =>
          rw [htok] at h; dsimp only at h
          set pTarget := parseAddrWords pTree.rest with hpTarget
          cases htgok : pTarget.ok with
          | false => rw [htgok] at h; exact nomatch h
          | true =>
            rw [htgok] at h; dsimp only at h
            cases hrest : pTarget.rest with
            | cons _ _ => rw [hrest] at h; exact nomatch h
            | nil =>
              rw [hrest] at h; dsimp only at h
              set tRes := loadAssumptionTreeStore p.index pTree.addr with htRes
              cases htrok : tRes.ok with
              | false => rw [htrok] at h; exact nomatch h
              | true =>
                rw [htrok] at h; dsimp only at h
                cases hmem : digestWordsInList pTarget.addr tRes.leaves with
                | false => rw [hmem] at h; exact nomatch h
                | true =>
                  refine ⟨hhash, hdr, pTree, pTarget, digestWordsListToList tRes.leaves,
                    hhdr.symm, hok, hKind, hvalEq, hpTree.symm, htok,
                    hpTarget.symm, htgok, hrest, ?_,
                    loadAssumptionTreeStore_sound htRes.symm htrok,
                    digestWordsInList_mem hmem⟩
                  intro hByteOk
                  exact wireContains_refines_claimDe hByteOk hhdr.symm hok hKind hvalEq
                    hpTree.symm htok hpTarget.symm htgok hrest

/-! ## Section 5: Unified Dispatch & Anti-Vacuity Certification -/

/-- Unified non-vacuous semantic conclusion across all four self-contained kernel-checked
claim variants (`Check`, `CheckEnv`, `Eval`, `Binding`) directly about `IxCCAiur.IxVM.verify`.
Drop-in non-vacuous replacement for `Soundness.verify_selfContained_kernel_sound`'s existential
`∃ env, KernelModelBundle V env`. -/
inductive VerifySelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop where
  | check : CheckSelfContainedSemantic V p d → VerifySelfContainedSemantic V p d
  | checkEnv : CheckEnvSelfContainedSemantic V p d → VerifySelfContainedSemantic V p d
  | eval : EvalSelfContainedSemantic V p d → VerifySelfContainedSemantic V p d
  | binding : BindingSemantic V p d → VerifySelfContainedSemantic V p d

/-- **Unified Non-Vacuous Headline Theorem (`H2` + `M1` + `M2` + `M3`):**
whenever `IxCCAiur.IxVM.verify p d0..d7 = 1` on a self-contained kernel-checked claim
(`Eval`, `Check`, `CheckEnv`, or `Binding`) with `claimStoreFrontier = none`, the full
claim-tied semantic conclusion `VerifySelfContainedSemantic V p ⟨d0..d7⟩` holds in every
set theory `V`. -/
theorem verify_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind :
      let hdr := parseClaimHeader p.claim
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none) :
    VerifySelfContainedSemantic V p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  rcases hKind with hk | hk | hk | hk
  · exact .eval (verify_eval_selfContained_semantic V h hk hNoAsm)
  · exact .check (verify_check_selfContained_semantic V h hk hNoAsm)
  · exact .checkEnv (verify_checkEnv_selfContained_semantic V h hk hNoAsm)
  · exact .binding (verify_binding_semantic V h hk)

/-- **Formal Anti-Vacuity Certification (`A2-F1`):**
every case of `VerifySelfContainedSemantic V p d` yields a certified environment `env` that is
strictly non-empty (`env.consts ≠ []`), proving `Env.empty` can never witness any accepted
self-contained `Check`, `CheckEnv`, `Eval`, or `Binding` claim. -/
theorem verifySelfContainedSemantic_nonempty_env (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : DigestWords}
    (h : VerifySelfContainedSemantic V p d) :
    ∃ env : Env .anon,
      env.consts ≠ [] ∧
      EnvModelT V .verified env ∧
      KernelModelBundle V env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env := by
  cases h with
  | check hc =>
    obtain ⟨_, _, _, _, _, _, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEnv, hB, hM, hC, hSeed⟩ := hc
    exact ⟨env, seedStoredInEnv_env_nonempty hSeed, hEnv, hB, hM, hC⟩
  | checkEnv hce =>
    obtain ⟨_, _, _, _, _, _, seeds, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hNe, hEnv, hB, hM, hC, hAll⟩ := hce
    cases seeds with
    | nil => exact absurd rfl hNe
    | cons s0 _ =>
      exact ⟨env, seedStoredInEnv_env_nonempty (hAll s0 (List.Mem.head _)).2, hEnv, hB, hM, hC⟩
  | eval he =>
    obtain ⟨_, _, _, _, _, _, _, env, hsem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEnv, hB, hM, hC, _, _, _, _⟩ := he
    have hne : env.consts ≠ [] := by
      intro hemp
      cases env with
      | mk consts =>
        dsimp only at hemp
        subst hemp
        exact nomatch hsem.findOut
    exact ⟨env, hne, hEnv, hB, hM, hC⟩
  | binding hb =>
    obtain ⟨_, _, _, _, rt, _, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hallR, _, _, _, _, _, _, hEnv, hB, hM, hC, hSeeds, _, _, _⟩ := hb
    obtain ⟨bNat, hbNat, hidxNat⟩ := hallR .nat
    have hni : roleIdxIsNeverInstalled bNat.roleIdx = false := by
      rw [hidxNat]; decide
    exact ⟨env, seedStoredInEnv_env_nonempty (hSeeds bNat hbNat hni), hEnv, hB, hM, hC⟩

/-! ## Section 6: Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_check_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_selfContained_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_checkEnv_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_selfContained_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_eval_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_eval_selfContained_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_binding_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_contains_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_contains_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_selfContained_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verifySelfContainedSemantic_nonempty_env' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms verifySelfContainedSemantic_nonempty_env

/-- info: 'IxCCAiur.IxVM.VerifySemantics.not_seedStoredInEnv_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms not_seedStoredInEnv_empty

end IxCCAiur.IxVM.VerifySemantics
