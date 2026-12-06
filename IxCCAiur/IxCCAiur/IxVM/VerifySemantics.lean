import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Soundness
import IxCCAiur.IxVM.EvalSound
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCCAiur.IxVM.WireLift
import IxCK.Kernel.Units
import IxCK.Kernel.Verify.Inductives.StructWF

/-! # Non-Vacuous Byte-Tied End-to-End Semantic Soundness of `IxCCAiur.IxVM.verify` (`IxCCAiur.IxVM.VerifySemantics`)

Closes Audit Findings `H2`, `M1`, `M2`, `M3`, `A2-F1`, `A2-F2`, `A2-F3`, `A2-F7`, `B2-1`,
`B2-3`, `B2-4`, plus Wave 5 R2 findings `§3.2` (`A2 N1`), `§3.4` (`B2b-1`, `B2b-2`, `B2b-8`,
`A2 N2`, `A2 N3`, `A2 N6`), and `A2 N5` by proving non-vacuous, **byte-tied** semantic
theorems directly about the shipped pure verifier `IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1`
(with zero IO placeholders and zero vacuous `∃ env, KernelModelBundle V env` conclusions
satisfiable by `Env.empty`).

## Structure
1. **Radix-trie membership, model-key isolation, and role-table key injectivity**:
   - `constTrieLookup_insert_mem`, `addrSetContains_insert_mem`, `addrNatLookup_insert_mem`,
     `addrModelLookup_insert_mem`, `recsTrieLookup_cons_mem`.
   - `ModelKeysOnlyAux`: proves every channel-7 model-advice key override has `isAux = true`
     (hence can NEVER shadow any non-auxiliary `keyOfAddr rt a`), and when `p.advice = []`,
     `st.modelKeys = .empty`.
   - `digestWordsOk_blake3PureWords`, `addressOfDigestWords_inj`, and
     `keyOfAddr_inj_of_authRoleTable`: distinct `DigestWordsOk` addresses never collide under
     `keyOfAddr rt` for any `AuthRoleTableIn`-authenticated role table.
2. **Store authentication & full self-contained collector invariants (`LoadedEnvInv`)**:
   - `AuthRoleTableIn`, `AuthATreeIn`, `AuthConstStrictIn`, `BlobTrieAuthIn`, `RecsTrieAuthStrict`.
   - `collectStoreFuel_selfContained_inv`: proves `st.consts`, `st.blobs`, `st.recsByMajor`,
     `st.modelKeys` (`ModelKeysOnlyAux` + empty when `p.advice = []`), `st.assumedSet = .empty`,
     and root worklist authentication in one unified pass.
3. **Byte-tied Kept-In provenance (`§3.2` / `A2 N1`)**:
   - `PinnedBasis`, `Blake3CollisionAt`, `StoredFromDecl`, `DeclFromLoaded`, `ConstOriginInLoaded`,
     `DeclMatchesSingleton`.
   - `runCertifiedKernelTrie_keptIn`: every `ci ∈ env.consts` comes from `StoredFromDecl d ci`
     for some `d ∈ ds` (`Rules.Annot 0 declTy ci.toConstantVal.type` on every singleton decl).
   - `buildDeclsFromLoaded_decl_source` & **`singleton_keptIn_of_origin`**: for any singleton
     `.defn` (`.defn`/`.thm`/`.opaq`) or `.axio` constant `(addr, raw) ∈ p.consts` stored at
     `env.find? (keyOfAddr rt addr) = some ci`, EITHER `DeclMatchesSingleton` holds (exact
     byte-tied kind, `levelParams`, and `Rules.Annot 0 declTy ci.toConstantVal.type`), OR
     `reservedBasisNames.contains (keyOfAddr rt addr) = true` (the 19 pinned basis roles), OR
     `Blake3CollisionAt raw` (`∃ raw', raw' ≠ raw ∧ blake3PureWords raw' = blake3PureWords raw`).
4. **Non-vacuous stored-seed & claim-bytes frontier semantics (`SeedStoredInEnv`, `A2 N5`)**:
   - `SeedStoredInEnv`, `not_seedStoredInEnv_empty`, `seedStoredInEnv_env_nonempty`.
   - `ClaimBytesSelfContained` & `claimStoreFrontier_eq_none_of_claimBytes`: discharges
     `claimStoreFrontier p.index d0..d7 = none` purely from `p.claim` bytes without inspecting
     `p.index`.
5. **Per-variant semantic soundness directly on `IxCCAiur.IxVM.verify p d0..d7 = 1`**:
   - `verify_check_selfContained_semantic`, `verify_checkEnv_selfContained_semantic`,
     `verify_eval_selfContained_semantic`, `verify_binding_semantic` (now delivering
     **unconditional** `BindingRoleShapes`, `PrimEqnEnv env`, `PrimEqnEnv env.eraseThmVals`,
     `∀ pe, PrimEnableValid pe env`, and `∀ pe, PrimEnableValidND pe env`), and
     `verify_contains_semantic`.
   - Byte-tied `no-False`, `SeedsInhabited`, and alias `def P := False; thm t : P` refutations
     (`verify_check_no_False_bytes`, `verify_checkEnv_no_False_bytes`,
     `verify_check_seeds_inhabited`, `verify_alias_False_refutation`).
6. **Binding + Typing composition (`§3.4` / `A2 N3` / `B2b-2`) & Unified Dispatch**:
   - `authRoleTableIn_unique_or_collision`, `verify_binding_and_check_composed`,
     `verify_binding_and_checkEnv_composed`, `verify_binding_and_eval_composed`: composes an
     accepted `Binding` proof with an accepted `Check`/`CheckEnv`/`Eval` proof sharing
     `bindingAddr` (either a concrete role-table BLAKE3 collision or identical 108-role `rt`
     + full byte-tied `KeptIn` + unconditional `PrimEnableValid` / `PrimEnableValidND` transport
     across any `EnvExt` or `EnvExtThmBlind` extension `X`, with zero `PrimOpsPreserved` needed).
   - `VerifySelfContainedSemantic`, `verify_selfContained_semantic`, and
     `verifySelfContainedSemantic_nonempty_env`.

## Honest Scope Note (`A2c-1`, `A2c-3`, `A2c-4`, `A2c-7`, `A2d-3`, `A2d-6`)
- `Blake3CollisionAt` and `RoleTableCollisionAt` in this module compare raw `Wire.ByteList`s
  (whose entries are unbounded `Nat`s while `blake3PureWords` hashes `UInt8.ofNat`, mod 256,
  making `Blake3CollisionAt` trivially provable on any non-empty `ByteList`). Those internal
  `ByteList` lemmas are retired as consumer-facing headlines; for **run-hashed `ByteArray`
  collision escapes** (`ClaimBytesCollision`, `RoleTableBytesCollision`, `ConstBytesCollision`
  with finite `BlockProjImageIn`, `GenuineRoleTableCollisionAt`) and run-authenticated channel-7
  model-advice provenance (`ModelAdviceRemapsAddr`) under `PartitionGlue.ParamsByteListOk p`
  (discharged automatically at the compiled-circuit level by `IxVMCertChain.paramsByteListOk_toPureVerifyParams`),
  see **`IxCCAiur.IxVM.AxiomsTreeSemantics`** and **`IxCCAiur.IxVM.ConsistencyCorollary`**.
- `DeclMatchesSingleton` ties singleton `.defn` (`.defn`/`.thm`/`.opaq`) and `.axio` constants
  at the `Rules.Annot` level; inductive/mutual blocks are tied by name, kind, and authenticated
  block projection provenance (`IndBlockMemberOrigin` / `LoadedBlockProjOrigin`), not by full
  type/constructor body equality (`A2c-4` / `V1-8`). -/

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
  unfold addrSetContains at h ⊢
  unfold addrSetInsert at h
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

/-! ### Exact Radix Membership (`AddrNatTrie`, `AddrModelTrie`, `RecsTrie`) & Model-Key Isolation -/

private theorem addrNatBucketLookup_insert_eq (k k' : DigestWords) (v' v : Nat) (hv : v ≠ 0) :
    ∀ (es : AddrNatBucket),
      addrNatBucketLookup k (addrNatBucketInsert k' v' es) = v →
      (k = k' ∧ v = v') ∨ addrNatBucketLookup k es = v
  | .nil, h => by
    unfold addrNatBucketInsert addrNatBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, h.symm⟩
  | .cons ek ev rest, h => by
    unfold addrNatBucketInsert at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), h.symm⟩
      | false =>
        rw [h2] at h; exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true => rw [h2] at h; exact Or.inr h
      | false =>
        rw [h2] at h
        exact addrNatBucketLookup_insert_eq k k' v' v hv rest h

private theorem addrNatLookupAux_insertAux_eq
    (k k' : DigestWords) (v' v : Nat) (hv : v ≠ 0) (r r' : SplitRadix6) :
    ∀ (rem depth : Nat) (t : AddrNatTrie),
      addrNatLookupAux k r depth (addrNatInsertAux k' v' r' rem depth t) = v →
      (k = k' ∧ v = v') ∨ addrNatLookupAux k r depth t = v
  | 0, _, .empty, h => by
    unfold addrNatInsertAux addrNatLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, h.symm⟩
  | 0, _, .leaf ek ev, h => by
    unfold addrNatInsertAux at h; dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact absurd h.symm hv
      | true =>
        rw [h2] at h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), h.symm⟩
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrNatLookupAux addrNatBucketLookup at h
      cases h2 : digestWordsEq k' k with
      | true => rw [h2] at h; exact Or.inl ⟨(digestWordsEq_eq_true h2).symm, h.symm⟩
      | false =>
        rw [h2] at h; dsimp only at h
        unfold addrNatBucketLookup at h
        cases h3 : digestWordsEq ek k with
        | false => rw [h3] at h; exact absurd h.symm hv
        | true => rw [h3] at h; exact Or.inr (by unfold addrNatLookupAux; rw [h3]; exact h)
  | 0, _, .bucket es, h => by
    unfold addrNatInsertAux at h; dsimp only at h
    unfold addrNatLookupAux at h ⊢
    exact addrNatBucketLookup_insert_eq k k' v' v hv es h
  | 0, _, .branch _ _ _ _, h => Or.inr h
  | rem + 1, _, .empty, h => by
    unfold addrNatInsertAux addrNatLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, h.symm⟩
  | rem + 1, depth, .leaf ek ev, h => by
    unfold addrNatInsertAux at h; dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact absurd h.symm hv
      | true =>
        rw [h2] at h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), h.symm⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
        unfold addrNatLookupAux at h <;> dsimp only at h <;>
        cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h
      all_goals
        first
        | (rcases addrNatLookupAux_insertAux_eq k k' v' v hv r r' rem (Nat.succ depth) _ h with hHit | hOld
           · exact Or.inl hHit
           · cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at hOld <;>
               dsimp only [addrNatLookupAux] at hOld ⊢ <;>
               (first | exact Or.inr hOld | exact absurd hOld.symm hv))
        | (cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at h <;>
             dsimp only [addrNatLookupAux] at h ⊢ <;>
             (first | exact Or.inr h | exact absurd h.symm hv))
  | rem + 1, _, .bucket es, h => by
    unfold addrNatInsertAux at h; dsimp only at h
    unfold addrNatLookupAux at h ⊢
    exact addrNatBucketLookup_insert_eq k k' v' v hv es h
  | rem + 1, depth, .branch c0 c1 c2 c3, h => by
    unfold addrNatInsertAux at h; dsimp only at h
    cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
      unfold addrNatLookupAux at h ⊢ <;> dsimp only at h ⊢ <;>
      cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h ⊢
    all_goals
      first
      | exact addrNatLookupAux_insertAux_eq k k' v' v hv r r' rem (Nat.succ depth) _ h
      | exact Or.inr h

theorem addrNatLookup_insert_mem (t : AddrNatTrie) (k k' : DigestWords) (v' v : Nat) (hv : v ≠ 0)
    (h : addrNatLookup (addrNatInsert t k' v') k = v) :
    (k = k' ∧ v = v') ∨ addrNatLookup t k = v := by
  cases t with
  | empty =>
    unfold addrNatInsert addrNatLookup at h; dsimp only at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, h.symm⟩
  | leaf ek ev =>
    rw [addrNatLookup_eq_aux] at h ⊢
    exact addrNatLookupAux_insertAux_eq k k' v' v hv (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [addrNatLookup_eq_aux] at h ⊢
    exact addrNatLookupAux_insertAux_eq k k' v' v hv (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [addrNatLookup_eq_aux] at h ⊢
    exact addrNatLookupAux_insertAux_eq k k' v' v hv (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.bucket es) h

private theorem addrModelBucketLookup_insert_mem (k k' : DigestWords) (v' : ModelKeyEntry) :
    ∀ (es : AddrModelBucket) {v : ModelKeyEntry},
      addrModelBucketLookup k (addrModelBucketInsert k' v' es) = some v →
      (k = k' ∧ v = v') ∨ addrModelBucketLookup k es = some v
  | .nil, _, h => by
    unfold addrModelBucketInsert addrModelBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold addrModelBucketInsert at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrModelBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
      | false => rw [h2] at h; exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrModelBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true => rw [h2] at h; exact Or.inr h
      | false => rw [h2] at h; exact addrModelBucketLookup_insert_mem k k' v' rest h

private theorem addrModelLookupAux_insertAux_mem
    (k k' : DigestWords) (v' : ModelKeyEntry) (r r' : SplitRadix6) :
    ∀ (rem depth : Nat) (t : AddrModelTrie) {v : ModelKeyEntry},
      addrModelLookupAux k r depth (addrModelInsertAux k' v' r' rem depth t) = some v →
      (k = k' ∧ v = v') ∨ addrModelLookupAux k r depth t = some v
  | 0, _, .empty, _, h => by
    unfold addrModelInsertAux addrModelLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | 0, _, .leaf ek ev, _, h => by
    unfold addrModelInsertAux at h; dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrModelLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrModelLookupAux addrModelBucketLookup at h
      cases h2 : digestWordsEq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        unfold addrModelBucketLookup at h
        cases h3 : digestWordsEq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true => rw [h3] at h; cases h; exact Or.inr (by unfold addrModelLookupAux; rw [h3])
  | 0, _, .bucket es, _, h => by
    unfold addrModelInsertAux at h; dsimp only at h
    unfold addrModelLookupAux at h ⊢
    exact addrModelBucketLookup_insert_mem k k' v' es h
  | 0, _, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, _, .empty, _, h => by
    unfold addrModelInsertAux addrModelLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | rem + 1, depth, .leaf ek ev, _, h => by
    unfold addrModelInsertAux at h; dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrModelLookupAux at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
        unfold addrModelLookupAux at h <;> dsimp only at h <;>
        cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h
      all_goals
        first
        | (rcases addrModelLookupAux_insertAux_mem k k' v' r r' rem (Nat.succ depth) _ h with hHit | hOld
           · exact Or.inl hHit
           · cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at hOld <;>
               dsimp only [addrModelLookupAux] at hOld ⊢ <;>
               (first | exact Or.inr hOld | exact nomatch hOld))
        | (cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at h <;>
             dsimp only [addrModelLookupAux] at h ⊢ <;>
             (first | exact Or.inr h | exact nomatch h))
  | rem + 1, _, .bucket es, _, h => by
    unfold addrModelInsertAux at h; dsimp only at h
    unfold addrModelLookupAux at h ⊢
    exact addrModelBucketLookup_insert_mem k k' v' es h
  | rem + 1, depth, .branch c0 c1 c2 c3, _, h => by
    unfold addrModelInsertAux at h; dsimp only at h
    cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
      unfold addrModelLookupAux at h ⊢ <;> dsimp only at h ⊢ <;>
      cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h ⊢
    all_goals
      first
      | exact addrModelLookupAux_insertAux_mem k k' v' r r' rem (Nat.succ depth) _ h
      | exact Or.inr h

private theorem addrModelLookup_eq_aux (t : AddrModelTrie) (k : DigestWords) :
    addrModelLookup t k = addrModelLookupAux k (splitRadix6Fast k.w0) 0 t := by
  cases t <;> rfl

theorem addrModelLookup_insert_mem (t : AddrModelTrie) (k k' : DigestWords) (v' : ModelKeyEntry)
    {v : ModelKeyEntry} (h : addrModelLookup (addrModelInsert t k' v') k = some v) :
    (k = k' ∧ v = v') ∨ addrModelLookup t k = some v := by
  cases t with
  | empty =>
    unfold addrModelInsert addrModelLookup at h; dsimp only at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [addrModelLookup_eq_aux] at h ⊢
    exact addrModelLookupAux_insertAux_mem k k' v' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [addrModelLookup_eq_aux] at h ⊢
    exact addrModelLookupAux_insertAux_mem k k' v' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [addrModelLookup_eq_aux] at h ⊢
    exact addrModelLookupAux_insertAux_mem k k' v' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.bucket es) h

private theorem recsBucketLookup_cons_mem (k k' : DigestWords) (lc' : LoadedConst) :
    ∀ (es : RecsBucket) {lc : LoadedConst},
      lc ∈ recsBucketLookup k (recsBucketCons k' lc' es) →
      (k = k' ∧ lc = lc') ∨ lc ∈ recsBucketLookup k es
  | .nil, _, h => by
    unfold recsBucketCons recsBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | .cons ek ev rest, _, h => by
    unfold recsBucketCons at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold recsBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
        | tail _ hm => exact Or.inr hm
      | false => rw [h2] at h; exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold recsBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true => rw [h2] at h; exact Or.inr h
      | false => rw [h2] at h; exact recsBucketLookup_cons_mem k k' lc' rest h

private theorem recsTrieLookupAux_consAux_mem
    (k k' : DigestWords) (lc' : LoadedConst) (r r' : SplitRadix6) :
    ∀ (rem depth : Nat) (t : RecsTrie) {lc : LoadedConst},
      lc ∈ recsTrieLookupAux k r depth (recsTrieConsAux k' lc' r' rem depth t) →
      (k = k' ∧ lc = lc') ∨ lc ∈ recsTrieLookupAux k r depth t
  | 0, _, .empty, _, h => by
    unfold recsTrieConsAux recsTrieLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | 0, _, .leaf ek ev, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold recsTrieLookupAux at h ⊢
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
        | tail _ hm => exact Or.inr hm
    | false =>
      rw [h1] at h; dsimp only at h
      unfold recsTrieLookupAux recsBucketLookup at h
      cases h2 : digestWordsEq k' k with
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(digestWordsEq_eq_true h2).symm, rfl⟩
        | tail _ hm => exact nomatch hm
      | false =>
        rw [h2] at h; dsimp only at h
        unfold recsBucketLookup at h
        cases h3 : digestWordsEq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true => rw [h3] at h; exact Or.inr (by unfold recsTrieLookupAux; rw [h3]; exact h)
  | 0, _, .bucket es, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    unfold recsTrieLookupAux at h ⊢
    exact recsBucketLookup_cons_mem k k' lc' es h
  | 0, _, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, _, .empty, _, h => by
    unfold recsTrieConsAux recsTrieLookupAux at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | rem + 1, depth, .leaf ek ev, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold recsTrieLookupAux at h ⊢
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
        | tail _ hm => exact Or.inr hm
    | false =>
      rw [h1] at h; dsimp only at h
      cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
        unfold recsTrieLookupAux at h <;> dsimp only at h <;>
        cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h
      all_goals
        first
        | (rcases recsTrieLookupAux_consAux_mem k k' lc' r r' rem (Nat.succ depth) _ h with hHit | hOld
           · exact Or.inl hHit
           · cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at hOld <;>
               dsimp only [recsTrieLookupAux] at hOld ⊢ <;>
               (first | exact Or.inr hOld | exact nomatch hOld))
        | (cases heqQ : quadAt (splitRadix6Fast ek.w0) depth <;> rw [heqQ] at h <;>
             dsimp only [recsTrieLookupAux] at h ⊢ <;>
             (first | exact Or.inr h | exact nomatch h))
  | rem + 1, _, .bucket es, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    unfold recsTrieLookupAux at h ⊢
    exact recsBucketLookup_cons_mem k k' lc' es h
  | rem + 1, depth, .branch c0 c1 c2 c3, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    cases hq' : quadAt r' depth <;> rw [hq'] at h <;> dsimp only at h <;>
      unfold recsTrieLookupAux at h ⊢ <;> dsimp only at h ⊢ <;>
      cases hq : quadAt r depth <;> rw [hq] at h <;> dsimp only at h ⊢
    all_goals
      first
      | exact recsTrieLookupAux_consAux_mem k k' lc' r r' rem (Nat.succ depth) _ h
      | exact Or.inr h

private theorem recsTrieLookup_eq_aux (t : RecsTrie) (k : DigestWords) :
    recsTrieLookup t k = recsTrieLookupAux k (splitRadix6Fast k.w0) 0 t := by
  cases t <;> rfl

theorem recsTrieLookup_cons_mem (t : RecsTrie) (k k' : DigestWords) (lc' : LoadedConst)
    {lc : LoadedConst} (h : lc ∈ recsTrieLookup (recsTrieCons t k' lc') k) :
    (k = k' ∧ lc = lc') ∨ lc ∈ recsTrieLookup t k := by
  cases t with
  | empty =>
    unfold recsTrieCons recsTrieLookup at h; dsimp only at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | leaf ek ev =>
    rw [recsTrieLookup_eq_aux] at h ⊢
    exact recsTrieLookupAux_consAux_mem k k' lc' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [recsTrieLookup_eq_aux] at h ⊢
    exact recsTrieLookupAux_consAux_mem k k' lc' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [recsTrieLookup_eq_aux] at h ⊢
    exact recsTrieLookupAux_consAux_mem k k' lc' (splitRadix6Fast k.w0) (splitRadix6Fast k'.w0) 6 0
      (.bucket es) h

/-- Every key override stored in `modelKeys` is an auxiliary key (`Key.isAux = true`),
so channel-7 model advice can NEVER shadow any non-auxiliary `keyOfAddr rt a`. -/
def ModelKeysOnlyAux (t : AddrModelTrie) : Prop :=
  ∀ a entry, addrModelLookup t a = some entry → entry.key.isAux = true

theorem modelKeysOnlyAux_empty : ModelKeysOnlyAux .empty :=
  fun _ _ h => nomatch h

private theorem modelKeysOnlyAux_insert {t : AddrModelTrie} {a : DigestWords} {e : ModelKeyEntry}
    (ht : ModelKeysOnlyAux t) (he : e.key.isAux = true) :
    ModelKeysOnlyAux (addrModelInsert t a e) := by
  intro k entry hlk
  rcases addrModelLookup_insert_mem t k a e hlk with ⟨_, rfl⟩ | hOld
  · exact he
  · exact ht k entry hOld

private theorem insertSimpleModels_aux {rt : WRoleTable} :
    ∀ {acc acc' : AddrModelTrie} {ks : List (Key .anon)} {as : List DigestWords},
      ModelKeysOnlyAux acc →
      insertSimpleModels rt acc ks as = some acc' →
      ModelKeysOnlyAux acc'
  | _, _, [], [], hacc, h => by cases h; exact hacc
  | _, _, [], _ :: _, _, h => nomatch h
  | _, _, _ :: _, [], _, h => nomatch h
  | acc, acc', k :: ks, a :: as, hacc, h => by
    unfold insertSimpleModels at h
    dsimp only at h
    cases hlk : lookupRoleByAddr rt a with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      exact insertSimpleModels_aux (modelKeysOnlyAux_insert hacc rfl) h

private theorem insertOneRecIotas_aux {rt : WRoleTable} {rKey : Key .anon} {isLarge : Bool} {indLvls : Nat} :
    ∀ {j rem : Nat} {acc acc' : AddrModelTrie} {iotas rest : List DigestWords},
      ModelKeysOnlyAux acc →
      insertOneRecIotas rt acc rKey isLarge indLvls j rem iotas = some (acc', rest) →
      ModelKeysOnlyAux acc'
  | _, 0, _, _, _, _, hacc, h => by cases h; exact hacc
  | _, _ + 1, _, _, [], _, _, h => nomatch h
  | j, rem + 1, acc, acc', a :: tl, rest, hacc, h => by
    unfold insertOneRecIotas at h
    cases hlk : lookupRoleByAddr rt a with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      exact insertOneRecIotas_aux (modelKeysOnlyAux_insert hacc rfl) h

private theorem insertRecAndIotaModels_aux {rt : WRoleTable} {indLvls : Nat} :
    ∀ {acc acc' : AddrModelTrie} {ms : List ModelRecMeta} {rms iotas : List DigestWords},
      ModelKeysOnlyAux acc →
      insertRecAndIotaModels rt acc indLvls ms rms iotas = some acc' →
      ModelKeysOnlyAux acc'
  | _, _, [], [], [], hacc, h => by cases h; exact hacc
  | _, _, [], _ :: _, _, _, h => nomatch h
  | _, _, [], [], _ :: _, _, h => nomatch h
  | _, _, _ :: _, [], _, _, h => nomatch h
  | acc, acc', m :: ms, rm :: rms, iotas, hacc, h => by
    unfold insertRecAndIotaModels at h
    dsimp only at h
    cases hlk : lookupRoleByAddr rt rm with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      cases h1 : insertOneRecIotas rt
          (addrModelInsert acc rm { key := auxKey m.key .model, remapLarge := m.isLarge, indLvls := indLvls })
          m.key m.isLarge indLvls 0 m.numRules iotas with
      | none => rw [h1] at h; exact nomatch h
      | some p =>
        rw [h1] at h; dsimp only at h
        have hacc1 := insertOneRecIotas_aux (modelKeysOnlyAux_insert hacc rfl) h1
        exact insertRecAndIotaModels_aux hacc1 h

private theorem insertProjModelPairsAux_aux {rt : WRoleTable} {tKey : Key .anon} :
    ∀ {i : Nat} {acc acc' : AddrModelTrie} {ps : List DigestWords},
      ModelKeysOnlyAux acc →
      insertProjModelPairsAux rt acc tKey i ps = some acc' →
      ModelKeysOnlyAux acc'
  | _, _, _, [], hacc, h => by cases h; exact hacc
  | _, _, _, [_], _, h => nomatch h
  | i, acc, acc', pAddr :: ioAddr :: rest, hacc, h => by
    unfold insertProjModelPairsAux at h
    cases hlk1 : lookupRoleByAddr rt pAddr with
    | some _ => rw [hlk1] at h; exact nomatch h
    | none =>
      rw [hlk1] at h; dsimp only at h
      cases hlk2 : lookupRoleByAddr rt ioAddr with
      | some _ => rw [hlk2] at h; exact nomatch h
      | none =>
        rw [hlk2] at h; dsimp only at h
        have haux1 : ({ key := projModelName tKey i, remapLarge := false, indLvls := 0 } : ModelKeyEntry).key.isAux = true := rfl
        have haux2 : ({ key := auxKey (projModelName tKey i) .projIota, remapLarge := false, indLvls := 0 } : ModelKeyEntry).key.isAux = true := rfl
        have hacc1 := modelKeysOnlyAux_insert (a := pAddr) hacc haux1
        have hacc2 := modelKeysOnlyAux_insert (a := ioAddr) hacc1 haux2
        exact insertProjModelPairsAux_aux hacc2 h

private theorem insertProjModelsLoop_aux {rt : WRoleTable} {c : WConstant} :
    ∀ {acc acc' : AddrModelTrie} {typeKeys : List (Key .anon)} {ms : List WMutConst} {tail : ByteList},
      ModelKeysOnlyAux acc →
      insertProjModelsLoop rt c acc typeKeys ms tail = some acc' →
      ModelKeysOnlyAux acc'
  | _, _, _, _, .nil, hacc, h => by unfold insertProjModelsLoop at h; cases h; exact hacc
  | _, _, _, [], .cons _ _, hacc, h => by unfold insertProjModelsLoop at h; cases h; exact hacc
  | acc, acc', typeKeys, m :: restMs, .cons _ _, hacc, h => by
    unfold insertProjModelsLoop at h
    cases m with
    | defn _ => exact insertProjModelsLoop_aux hacc h
    | recr _ => exact insertProjModelsLoop_aux hacc h
    | indc _ =>
      cases typeKeys with
      | nil => cases h; exact hacc
      | cons tKey restKeys =>
        dsimp only at h
        split at h
        · exact insertProjModelsLoop_aux hacc h
        · split at h
          · cases h; exact hacc
          · cases hp : insertProjModelPairsAux rt acc tKey 0 _ with
            | none => rw [hp] at h; exact nomatch h
            | some acc1 =>
              rw [hp] at h; dsimp only at h
              exact insertProjModelsLoop_aux (insertProjModelPairsAux_aux hacc hp) h

private theorem insertProjModelsIfPresent_aux {rt : WRoleTable} {c : WConstant} {acc acc' : AddrModelTrie}
    {typeKeys : List (Key .anon)} {ms : List WMutConst} {tail : ByteList}
    (hacc : ModelKeysOnlyAux acc)
    (h : insertProjModelsIfPresent rt c acc typeKeys ms tail = some acc') :
    ModelKeysOnlyAux acc' :=
  insertProjModelsLoop_aux hacc h

/-- No key override stored in `modelKeys` can target an address bound in `rt` (`S8-07`),
so channel-7 model advice can NEVER remap any role-bound constant (such as `False`). -/
def ModelKeysDisjointRoles (rt : WRoleTable) (t : AddrModelTrie) : Prop :=
  ∀ a entry, addrModelLookup t a = some entry → lookupRoleByAddr rt a = none

theorem modelKeysDisjointRoles_empty (rt : WRoleTable) : ModelKeysDisjointRoles rt .empty :=
  fun _ _ h => nomatch h

private theorem modelKeysDisjointRoles_insert {rt : WRoleTable} {t : AddrModelTrie}
    {a : DigestWords} {e : ModelKeyEntry}
    (ht : ModelKeysDisjointRoles rt t) (ha : lookupRoleByAddr rt a = none) :
    ModelKeysDisjointRoles rt (addrModelInsert t a e) := by
  intro k entry hlk
  rcases addrModelLookup_insert_mem t k a e hlk with ⟨rfl, _⟩ | hOld
  · exact ha
  · exact ht k entry hOld

theorem insertSimpleModels_disjointRoles {rt : WRoleTable} :
    ∀ {acc acc' : AddrModelTrie} {ks : List (Key .anon)} {as : List DigestWords},
      ModelKeysDisjointRoles rt acc →
      insertSimpleModels rt acc ks as = some acc' →
      ModelKeysDisjointRoles rt acc'
  | _, _, [], [], hacc, h => by cases h; exact hacc
  | _, _, [], _ :: _, _, h => nomatch h
  | _, _, _ :: _, [], _, h => nomatch h
  | acc, acc', k :: ks, a :: as, hacc, h => by
    unfold insertSimpleModels at h
    dsimp only at h
    cases hlk : lookupRoleByAddr rt a with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      exact insertSimpleModels_disjointRoles (modelKeysDisjointRoles_insert hacc hlk) h

theorem insertOneRecIotas_disjointRoles {rt : WRoleTable} {rKey : Key .anon} {isLarge : Bool} {indLvls : Nat} :
    ∀ {j rem : Nat} {acc acc' : AddrModelTrie} {iotas rest : List DigestWords},
      ModelKeysDisjointRoles rt acc →
      insertOneRecIotas rt acc rKey isLarge indLvls j rem iotas = some (acc', rest) →
      ModelKeysDisjointRoles rt acc'
  | _, 0, _, _, _, _, hacc, h => by cases h; exact hacc
  | _, _ + 1, _, _, [], _, _, h => nomatch h
  | j, rem + 1, acc, acc', a :: tl, rest, hacc, h => by
    unfold insertOneRecIotas at h
    cases hlk : lookupRoleByAddr rt a with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      exact insertOneRecIotas_disjointRoles (modelKeysDisjointRoles_insert hacc hlk) h

theorem insertRecAndIotaModels_disjointRoles {rt : WRoleTable} {indLvls : Nat} :
    ∀ {acc acc' : AddrModelTrie} {ms : List ModelRecMeta} {rms iotas : List DigestWords},
      ModelKeysDisjointRoles rt acc →
      insertRecAndIotaModels rt acc indLvls ms rms iotas = some acc' →
      ModelKeysDisjointRoles rt acc'
  | _, _, [], [], [], hacc, h => by cases h; exact hacc
  | _, _, [], _ :: _, _, _, h => nomatch h
  | _, _, [], [], _ :: _, _, h => nomatch h
  | _, _, _ :: _, [], _, _, h => nomatch h
  | acc, acc', m :: ms, rm :: rms, iotas, hacc, h => by
    unfold insertRecAndIotaModels at h
    dsimp only at h
    cases hlk : lookupRoleByAddr rt rm with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      cases h1 : insertOneRecIotas rt
          (addrModelInsert acc rm { key := auxKey m.key .model, remapLarge := m.isLarge, indLvls := indLvls })
          m.key m.isLarge indLvls 0 m.numRules iotas with
      | none => rw [h1] at h; exact nomatch h
      | some p =>
        rw [h1] at h; dsimp only at h
        have hacc1 := insertOneRecIotas_disjointRoles (modelKeysDisjointRoles_insert hacc hlk) h1
        exact insertRecAndIotaModels_disjointRoles hacc1 h

theorem insertProjModelPairsAux_disjointRoles {rt : WRoleTable} {tKey : Key .anon} :
    ∀ {i : Nat} {acc acc' : AddrModelTrie} {ps : List DigestWords},
      ModelKeysDisjointRoles rt acc →
      insertProjModelPairsAux rt acc tKey i ps = some acc' →
      ModelKeysDisjointRoles rt acc'
  | _, _, _, [], hacc, h => by cases h; exact hacc
  | _, _, _, [_], _, h => nomatch h
  | i, acc, acc', pAddr :: ioAddr :: rest, hacc, h => by
    unfold insertProjModelPairsAux at h
    cases hlk1 : lookupRoleByAddr rt pAddr with
    | some _ => rw [hlk1] at h; exact nomatch h
    | none =>
      rw [hlk1] at h; dsimp only at h
      cases hlk2 : lookupRoleByAddr rt ioAddr with
      | some _ => rw [hlk2] at h; exact nomatch h
      | none =>
        rw [hlk2] at h; dsimp only at h
        have hacc1 := modelKeysDisjointRoles_insert (a := pAddr)
          (e := { key := projModelName tKey i, remapLarge := false, indLvls := 0 }) hacc hlk1
        have hacc2 := modelKeysDisjointRoles_insert (a := ioAddr)
          (e := { key := auxKey (projModelName tKey i) .projIota, remapLarge := false, indLvls := 0 }) hacc1 hlk2
        exact insertProjModelPairsAux_disjointRoles hacc2 h

theorem insertProjModelsLoop_disjointRoles {rt : WRoleTable} {c : WConstant} :
    ∀ {acc acc' : AddrModelTrie} {typeKeys : List (Key .anon)} {ms : List WMutConst} {tail : ByteList},
      ModelKeysDisjointRoles rt acc →
      insertProjModelsLoop rt c acc typeKeys ms tail = some acc' →
      ModelKeysDisjointRoles rt acc'
  | _, _, _, _, .nil, hacc, h => by unfold insertProjModelsLoop at h; cases h; exact hacc
  | _, _, _, [], .cons _ _, hacc, h => by unfold insertProjModelsLoop at h; cases h; exact hacc
  | acc, acc', typeKeys, m :: restMs, .cons _ _, hacc, h => by
    unfold insertProjModelsLoop at h
    cases m with
    | defn _ => exact insertProjModelsLoop_disjointRoles hacc h
    | recr _ => exact insertProjModelsLoop_disjointRoles hacc h
    | indc _ =>
      cases typeKeys with
      | nil => cases h; exact hacc
      | cons tKey restKeys =>
        dsimp only at h
        split at h
        · exact insertProjModelsLoop_disjointRoles hacc h
        · split at h
          · cases h; exact hacc
          · cases hp : insertProjModelPairsAux rt acc tKey 0 _ with
            | none => rw [hp] at h; exact nomatch h
            | some acc1 =>
              rw [hp] at h; dsimp only at h
              exact insertProjModelsLoop_disjointRoles (insertProjModelPairsAux_disjointRoles hacc hp) h

theorem insertProjModelsIfPresent_disjointRoles {rt : WRoleTable} {c : WConstant} {acc acc' : AddrModelTrie}
    {typeKeys : List (Key .anon)} {ms : List WMutConst} {tail : ByteList}
    (hacc : ModelKeysDisjointRoles rt acc)
    (h : insertProjModelsIfPresent rt c acc typeKeys ms tail = some acc') :
    ModelKeysDisjointRoles rt acc' :=
  insertProjModelsLoop_disjointRoles hacc h

/-- Count `(numTypes, numCtors)` of `.indc` members in a `.muts` block (matches
`collectBlockTypeAndCtorKeysAux` lengths, independent of the role table). -/
def mutsTypeAndCtorCounts : List WMutConst → Nat × Nat
  | [] => (0, 0)
  | .indc ind :: rest =>
    let (nt, nc) := mutsTypeAndCtorCounts rest
    (Nat.succ nt, Nat.add ind.ctors.length nc)
  | _ :: rest => mutsTypeAndCtorCounts rest

/-- Count `(numRecs, totalRules)` of a recursor block `recC` (matches `collectRecBlockMeta` +
`sumModelRecRules`, independent of the role table). -/
def recBlockCounts? (recC : WConstant) : Option (Nat × Nat) :=
  match recC.info with
  | .recr r => some (1, r.rules.length)
  | .muts rms =>
    let rec go : List WMutConst → Option (Nat × Nat)
      | [] => some (0, 0)
      | .recr r :: rest =>
        match go rest with
        | some (nr, nru) => some (Nat.succ nr, Nat.add r.rules.length nru)
        | none => none
      | _ :: _ => none
    go rms
  | _ => none

/-- Trailing `(proj_i, proj_i.iota)` model addresses parsed from a channel-7 advice payload
(matches `insertProjModelsLoop`, independent of the role table). -/
def projModelAddrs (c : WConstant) : List WMutConst → ByteList → List DigestWords
  | _, .nil => []
  | [], .cons _ _ => []
  | m :: restMs, .cons b rest =>
    let tail := ByteList.cons b rest
    match m with
    | .indc ind =>
      let eligFields : Option Nat :=
        match Nat.beq ind.indices 0 && wIndTypeSortNever c ind.params ind.typ with
        | false => none
        | true =>
          match ind.ctors with
          | [] => none
          | ct :: moreCtors =>
            match moreCtors with
            | _ :: _ => none
            | [] =>
              match Nat.beq ct.lvls ind.lvls && Nat.beq ct.params ind.params && Nat.blt 0 ct.fields with
              | true => some ct.fields
              | false => none
      match eligFields with
      | none => projModelAddrs c restMs tail
      | some nF =>
        let pProjs := parseAddrWordsList (Nat.add nF nF) tail
        match pProjs.ok with
        | false => []
        | true => pProjs.vals ++ projModelAddrs c restMs pProjs.rest
    | .defn _ => projModelAddrs c restMs tail
    | .recr _ => projModelAddrs c restMs tail

/-- **Run-authenticated channel-7 model-advice remap predicate on `Store` (`A2d-2`, `V1-2`, `A2d-6`):**
`targetAddr` is explicitly listed as a model override address inside a valid channel-7 advice
payload `(blockAddr, payloadBytes)` in `s.advice` (`payloadBytes ≠ .nil`) for an authenticated
`.muts ms` block `blockAddr` in `s.consts` (with authenticated `pHead.recBlock` in `s.consts`). -/
def AdviceRemapsAddrStore (s : Store) (targetAddr : DigestWords) : Prop :=
  ∃ (blockAddr : DigestWords) (blkRaw payloadBytes : ByteList)
    (blkPC : ParsedWConst) (ms : List WMutConst)
    (recRaw : ByteList) (recPC : ParsedWConst) (numRecs numRules : Nat),
    s.readConst blockAddr = some blkRaw ∧
    parseWConstantWithRefs blkRaw = some blkPC ∧
    blkPC.c.info = .muts ms ∧
    s.readAdvice blockAddr = some payloadBytes ∧
    payloadBytes ≠ .nil ∧
    let pHead := parseModelPayloadHead payloadBytes
    pHead.ok = true ∧
    s.readConst pHead.recBlock = some recRaw ∧
    parseWConstantWithRefs recRaw = some recPC ∧
    recBlockCounts? recPC.c = some (numRecs, numRules) ∧
    let pTail := parseModelPayloadTail (mutsTypeAndCtorCounts ms).1 (mutsTypeAndCtorCounts ms).2 numRecs numRules pHead.tail
    pTail.ok = true ∧
    (targetAddr ∈ pTail.typeModels ∨
     targetAddr ∈ pTail.ctorModels ∨
     targetAddr ∈ pTail.recModels ∨
     targetAddr ∈ pTail.iotas ∨
     targetAddr ∈ projModelAddrs blkPC.c ms pTail.tail)

/-- Every address present in `t` (`st.modelKeys`) was explicitly named by an authenticated
channel-7 model-advice payload in `s`. -/
def ModelKeysFromAdviceStore (s : Store) (t : AddrModelTrie) : Prop :=
  ∀ a entry, addrModelLookup t a = some entry → AdviceRemapsAddrStore s a

theorem modelKeysFromAdviceStore_empty {s : Store} : ModelKeysFromAdviceStore s .empty :=
  fun _ _ h => nomatch h

private theorem listAppendKey_length (xs ys : List (Key .anon)) :
    (collectBlockTypeAndCtorKeysAux.listAppendKey xs ys).length = Nat.add xs.length ys.length := by
  induction xs with
  | nil => simp [collectBlockTypeAndCtorKeysAux.listAppendKey]
  | cons _ _ ih =>
    simp only [collectBlockTypeAndCtorKeysAux.listAppendKey, List.length_cons, ih]
    exact (Nat.succ_add _ _).symm

private theorem collectBlockTypeAndCtorKeysAux_lengths
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords) :
    ∀ (idx : Nat) (ms : List WMutConst),
      (collectBlockTypeAndCtorKeysAux rt hashWordsFn blockAddr idx ms).1.length = (mutsTypeAndCtorCounts ms).1 ∧
      (collectBlockTypeAndCtorKeysAux rt hashWordsFn blockAddr idx ms).2.length = (mutsTypeAndCtorCounts ms).2
  | _, [] => ⟨rfl, rfl⟩
  | idx, .indc ind :: rest => by
    unfold collectBlockTypeAndCtorKeysAux mutsTypeAndCtorCounts
    have ih := collectBlockTypeAndCtorKeysAux_lengths rt hashWordsFn blockAddr (Nat.succ idx) rest
    have hGo : ∀ cs : List WCtor,
        (collectBlockTypeAndCtorKeysAux.goCtors rt hashWordsFn blockAddr idx cs).length = cs.length := by
      intro cs
      induction cs with
      | nil => rfl
      | cons _ _ ihc =>
        unfold collectBlockTypeAndCtorKeysAux.goCtors
        simp only [List.length_cons, ihc]
    dsimp only
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, ih.1]
    · rw [listAppendKey_length, hGo ind.ctors, ih.2]
  | idx, .defn _ :: rest => by
    unfold collectBlockTypeAndCtorKeysAux mutsTypeAndCtorCounts
    exact collectBlockTypeAndCtorKeysAux_lengths rt hashWordsFn blockAddr (Nat.succ idx) rest
  | idx, .recr _ :: rest => by
    unfold collectBlockTypeAndCtorKeysAux mutsTypeAndCtorCounts
    exact collectBlockTypeAndCtorKeysAux_lengths rt hashWordsFn blockAddr (Nat.succ idx) rest

private theorem collectRecBlockMeta_counts
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {recBlock : DigestWords} {indLvls : Nat} {recC : WConstant} {metas : List ModelRecMeta}
    (h : collectRecBlockMeta rt hashWordsFn recBlock indLvls recC = some metas) :
    recBlockCounts? recC = some (metas.length, sumModelRecRules metas) := by
  unfold collectRecBlockMeta at h
  unfold recBlockCounts?
  cases hinfo : recC.info with
  | recr r =>
    rw [hinfo] at h; cases h; rfl
  | muts rms =>
    rw [hinfo] at h; dsimp only at h
    have hGo : ∀ (rms' : List WMutConst) (j : Nat) (msOut : List ModelRecMeta),
        collectRecBlockMeta.go rt hashWordsFn recBlock indLvls j rms' = some msOut →
        recBlockCounts?.go rms' = some (msOut.length, sumModelRecRules msOut) := by
      intro rms'
      induction rms' with
      | nil =>
        intro j msOut hg
        unfold collectRecBlockMeta.go at hg
        cases hg; rfl
      | cons m rest ih =>
        intro j msOut hg
        unfold collectRecBlockMeta.go at hg
        cases m with
        | recr r =>
          dsimp only at hg
          cases hrest : collectRecBlockMeta.go rt hashWordsFn recBlock indLvls (Nat.succ j) rest with
          | none => rw [hrest] at hg; exact nomatch hg
          | some rs =>
            rw [hrest] at hg; cases hg
            unfold recBlockCounts?.go
            rw [ih (Nat.succ j) rs hrest]
            rfl
        | indc _ | defn _ => exact nomatch hg
    exact hGo rms 0 metas h
  | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at h; exact nomatch h

private theorem addrModelInsert_preserves_pred {P : DigestWords → Prop}
    {t : AddrModelTrie} {a : DigestWords} {e : ModelKeyEntry}
    (ht : ∀ x entry, addrModelLookup t x = some entry → P x)
    (ha : P a) :
    ∀ x entry, addrModelLookup (addrModelInsert t a e) x = some entry → P x := by
  intro x entry hlk
  rcases addrModelLookup_insert_mem t x a e hlk with ⟨rfl, _⟩ | hOld
  · exact ha
  · exact ht x entry hOld

private theorem insertSimpleModels_preserves_pred {P : DigestWords → Prop} {rt : WRoleTable} :
    ∀ {acc acc' : AddrModelTrie} {ks : List (Key .anon)} {as : List DigestWords},
      (∀ x e, addrModelLookup acc x = some e → P x) →
      (∀ a ∈ as, P a) →
      insertSimpleModels rt acc ks as = some acc' →
      ∀ x e, addrModelLookup acc' x = some e → P x
  | _, _, [], [], hacc, _, h => by cases h; exact hacc
  | _, _, [], _ :: _, _, _, h => nomatch h
  | _, _, _ :: _, [], _, _, h => nomatch h
  | _, _, _ :: _, a :: as, hacc, has, h => by
    unfold insertSimpleModels at h
    dsimp only at h
    cases hlk : lookupRoleByAddr rt a with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      exact insertSimpleModels_preserves_pred
        (addrModelInsert_preserves_pred hacc (has a List.mem_cons_self))
        (fun x hx => has x (List.mem_cons_of_mem a hx)) h

private theorem insertOneRecIotas_preserves_pred {P : DigestWords → Prop} {rt : WRoleTable}
    {rKey : Key .anon} {isLarge : Bool} {indLvls : Nat} :
    ∀ {j rem : Nat} {acc acc' : AddrModelTrie} {iotas rest : List DigestWords},
      (∀ x e, addrModelLookup acc x = some e → P x) →
      (∀ a ∈ iotas, P a) →
      insertOneRecIotas rt acc rKey isLarge indLvls j rem iotas = some (acc', rest) →
      (∀ x e, addrModelLookup acc' x = some e → P x) ∧ (∀ a ∈ rest, P a)
  | _, 0, _, _, _, _, hacc, hiotas, h => by cases h; exact ⟨hacc, hiotas⟩
  | _, _ + 1, _, _, [], _, _, _, h => nomatch h
  | _, _ + 1, _, _, a :: tl, _, hacc, hiotas, h => by
    unfold insertOneRecIotas at h
    cases hlk : lookupRoleByAddr rt a with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      exact insertOneRecIotas_preserves_pred
        (addrModelInsert_preserves_pred hacc (hiotas a List.mem_cons_self))
        (fun x hx => hiotas x (List.mem_cons_of_mem a hx)) h

private theorem insertRecAndIotaModels_preserves_pred {P : DigestWords → Prop} {rt : WRoleTable} {indLvls : Nat} :
    ∀ {acc acc' : AddrModelTrie} {ms : List ModelRecMeta} {rms iotas : List DigestWords},
      (∀ x e, addrModelLookup acc x = some e → P x) →
      (∀ a ∈ rms, P a) →
      (∀ a ∈ iotas, P a) →
      insertRecAndIotaModels rt acc indLvls ms rms iotas = some acc' →
      ∀ x e, addrModelLookup acc' x = some e → P x
  | _, _, [], [], [], hacc, _, _, h => by cases h; exact hacc
  | _, _, [], _ :: _, _, _, _, _, h => nomatch h
  | _, _, [], [], _ :: _, _, _, _, h => nomatch h
  | _, _, _ :: _, [], _, _, _, _, h => nomatch h
  | _, _, m :: _, rm :: _, iotas, hacc, hrms, hiotas, h => by
    unfold insertRecAndIotaModels at h
    dsimp only at h
    cases hlk : lookupRoleByAddr rt rm with
    | some _ => rw [hlk] at h; exact nomatch h
    | none =>
      rw [hlk] at h; dsimp only at h
      cases h1 : insertOneRecIotas rt
          (addrModelInsert _ rm { key := auxKey m.key .model, remapLarge := m.isLarge, indLvls := indLvls })
          m.key m.isLarge indLvls 0 m.numRules iotas with
      | none => rw [h1] at h; exact nomatch h
      | some p =>
        rw [h1] at h; dsimp only at h
        obtain ⟨hacc1, hrest⟩ := insertOneRecIotas_preserves_pred
          (addrModelInsert_preserves_pred hacc (hrms rm List.mem_cons_self)) hiotas h1
        exact insertRecAndIotaModels_preserves_pred hacc1
          (fun x hx => hrms x (List.mem_cons_of_mem rm hx)) hrest h

private theorem insertProjModelPairsAux_preserves_pred {P : DigestWords → Prop} {rt : WRoleTable} {tKey : Key .anon} :
    ∀ {i : Nat} {acc acc' : AddrModelTrie} {ps : List DigestWords},
      (∀ x e, addrModelLookup acc x = some e → P x) →
      (∀ a ∈ ps, P a) →
      insertProjModelPairsAux rt acc tKey i ps = some acc' →
      ∀ x e, addrModelLookup acc' x = some e → P x
  | _, _, _, [], hacc, _, h => by cases h; exact hacc
  | _, _, _, [_], _, _, h => nomatch h
  | i, _, _, pAddr :: ioAddr :: rest, hacc, hps, h => by
    unfold insertProjModelPairsAux at h
    cases hlk1 : lookupRoleByAddr rt pAddr with
    | some _ => rw [hlk1] at h; exact nomatch h
    | none =>
      rw [hlk1] at h; dsimp only at h
      cases hlk2 : lookupRoleByAddr rt ioAddr with
      | some _ => rw [hlk2] at h; exact nomatch h
      | none =>
        rw [hlk2] at h; dsimp only at h
        have hacc1 := addrModelInsert_preserves_pred
          (e := { key := projModelName tKey i, remapLarge := false, indLvls := 0 })
          hacc (hps pAddr List.mem_cons_self)
        have hacc2 := addrModelInsert_preserves_pred
          (e := { key := auxKey (projModelName tKey i) .projIota, remapLarge := false, indLvls := 0 })
          hacc1 (hps ioAddr (List.mem_cons_of_mem pAddr List.mem_cons_self))
        exact insertProjModelPairsAux_preserves_pred hacc2
          (fun x hx => hps x (List.mem_cons_of_mem pAddr (List.mem_cons_of_mem ioAddr hx))) h

private theorem insertProjModelsLoop_preserves_pred {P : DigestWords → Prop} {rt : WRoleTable} {c : WConstant} :
    ∀ {acc acc' : AddrModelTrie} {typeKeys : List (Key .anon)} {ms : List WMutConst} {tail : ByteList},
      (∀ x e, addrModelLookup acc x = some e → P x) →
      (∀ a ∈ projModelAddrs c ms tail, P a) →
      insertProjModelsLoop rt c acc typeKeys ms tail = some acc' →
      ∀ x e, addrModelLookup acc' x = some e → P x
  | _, _, _, _, .nil, hacc, _, h => by unfold insertProjModelsLoop at h; cases h; exact hacc
  | _, _, _, [], .cons _ _, hacc, _, h => by unfold insertProjModelsLoop at h; cases h; exact hacc
  | acc, acc', typeKeys, m :: restMs, .cons b rest, hacc, haddrs, h => by
    unfold insertProjModelsLoop at h
    unfold projModelAddrs at haddrs
    cases m with
    | defn _ => exact insertProjModelsLoop_preserves_pred hacc haddrs h
    | recr _ => exact insertProjModelsLoop_preserves_pred hacc haddrs h
    | indc ind =>
      cases typeKeys with
      | nil => cases h; exact hacc
      | cons tKey restKeys =>
        dsimp only at h haddrs
        cases h1 : Nat.beq ind.indices 0 && wIndTypeSortNever c ind.params ind.typ with
        | false =>
          rw [h1] at h haddrs; dsimp only at h haddrs
          exact insertProjModelsLoop_preserves_pred hacc haddrs h
        | true =>
          rw [h1] at h haddrs; dsimp only at h haddrs
          cases hct : ind.ctors with
          | nil =>
            rw [hct] at h haddrs; dsimp only at h haddrs
            exact insertProjModelsLoop_preserves_pred hacc haddrs h
          | cons ct moreCtors =>
            rw [hct] at h haddrs; dsimp only at h haddrs
            cases moreCtors with
            | cons _ _ =>
              dsimp only at h haddrs
              exact insertProjModelsLoop_preserves_pred hacc haddrs h
            | nil =>
              dsimp only at h haddrs
              cases h2 : Nat.beq ct.lvls ind.lvls && Nat.beq ct.params ind.params && Nat.blt 0 ct.fields with
              | false =>
                rw [h2] at h haddrs; dsimp only at h haddrs
                exact insertProjModelsLoop_preserves_pred hacc haddrs h
              | true =>
                rw [h2] at h haddrs; dsimp only at h haddrs
                cases hok : (parseAddrWordsList (Nat.add ct.fields ct.fields) (.cons b rest)).ok with
                | false => rw [hok] at h; cases h; exact hacc
                | true =>
                  rw [hok] at h haddrs; dsimp only at h haddrs
                  cases hp : insertProjModelPairsAux rt acc tKey 0 _ with
                  | none => rw [hp] at h; exact nomatch h
                  | some acc1 =>
                    rw [hp] at h; dsimp only at h
                    have hvals : ∀ a ∈ (parseAddrWordsList (Nat.add ct.fields ct.fields) (.cons b rest)).vals, P a :=
                      fun a ha => haddrs a (List.mem_append_left _ ha)
                    have hrest : ∀ a ∈ projModelAddrs c restMs (parseAddrWordsList (Nat.add ct.fields ct.fields) (.cons b rest)).rest, P a :=
                      fun a ha => haddrs a (List.mem_append_right _ ha)
                    exact insertProjModelsLoop_preserves_pred
                      (insertProjModelPairsAux_preserves_pred hacc hvals hp) hrest h

theorem keyOfAddr_isAux_false (rt : WRoleTable) (a : DigestWords) :
    (keyOfAddr rt a).isAux = false := by
  unfold keyOfAddr
  cases lookupRoleByAddr rt a <;> rfl

theorem modelKeys_keyOfAddrWith_eq_keyOfAddr {rt : WRoleTable} {mk : AddrModelTrie}
    {a b : DigestWords}
    (hmk : ModelKeysOnlyAux mk)
    (heq : keyOfAddrWith rt mk a = keyOfAddr rt b) :
    addrModelLookup mk a = none ∧ keyOfAddr rt a = keyOfAddr rt b := by
  unfold keyOfAddrWith at heq
  cases hlk : addrModelLookup mk a with
  | none =>
    rw [hlk] at heq
    exact ⟨rfl, heq⟩
  | some entry =>
    rw [hlk] at heq; dsimp only at heq
    have haux : entry.key.isAux = true := hmk a entry hlk
    rw [heq, keyOfAddr_isAux_false] at haux
    exact nomatch haux

/-! ### `DigestWordsOk` for `blake3PureWords` and Role-Table Key Injectivity -/

private theorem popWordLE_bounds {s : ByteList} (hs : ByteListOk s) :
    (popWordLE s).word < 2 ^ 32 ∧ ByteListOk (popWordLE s).rest := by
  cases s with
  | nil => exact ⟨by decide, trivial⟩
  | cons b0 r0 =>
    cases r0 with
    | nil => unfold popWordLE; dsimp only; exact ⟨by decide, hs⟩
    | cons b1 r1 =>
      cases r1 with
      | nil => unfold popWordLE; dsimp only; exact ⟨by decide, hs⟩
      | cons b2 r2 =>
        cases r2 with
        | nil => unfold popWordLE; dsimp only; exact ⟨by decide, hs⟩
        | cons b3 r3 =>
          obtain ⟨h0, h1, h2, h3, hr3⟩ := hs
          refine ⟨?_, hr3⟩
          unfold popWordLE packWordLE
          dsimp only
          omega

theorem digestWordsOk_parseAddrWords {s : ByteList} (hs : ByteListOk s) :
    DigestWordsOk (parseAddrWords s).addr := by
  obtain ⟨hw0, hr0⟩ := popWordLE_bounds hs
  obtain ⟨hw1, hr1⟩ := popWordLE_bounds hr0
  obtain ⟨hw2, hr2⟩ := popWordLE_bounds hr1
  obtain ⟨hw3, hr3⟩ := popWordLE_bounds hr2
  obtain ⟨hw4, hr4⟩ := popWordLE_bounds hr3
  obtain ⟨hw5, hr5⟩ := popWordLE_bounds hr4
  obtain ⟨hw6, hr6⟩ := popWordLE_bounds hr5
  obtain ⟨hw7, _⟩ := popWordLE_bounds hr6
  unfold parseAddrWords
  dsimp only
  split
  · exact ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
  · exact WireLift.digestWordsOk_zero

theorem digestWordsOk_blake3PureWords (bs : ByteList) :
    DigestWordsOk (blake3PureWords bs) := by
  have h : ∀ ba : ByteArray, DigestWordsOk (digestWordsOfByteList (byteListOfByteArray ba)) := by
    intro ba
    unfold digestWordsOfByteList
    exact digestWordsOk_parseAddrWords (WireLift.byteListOk_ofByteArray ba)
  exact h (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash

theorem addressOfDigestWords_inj {a b : DigestWords}
    (ha : DigestWordsOk a) (hb : DigestWordsOk b)
    (heq : addressOfDigestWords a = addressOfDigestWords b) : a = b := by
  rw [← digestWordsOfAddress_ofDigestWords ha, ← digestWordsOfAddress_ofDigestWords hb, heq]

private theorem mem_revRoleBindingsAux {b : WRoleBinding} :
    ∀ (xs acc : List WRoleBinding),
      b ∈ xs ∨ b ∈ acc → b ∈ revRoleBindingsAux xs acc
  | [], acc, h => by
    rcases h with hx | ha
    · exact nomatch hx
    · exact ha
  | x :: xs, acc, h => by
    unfold revRoleBindingsAux
    apply mem_revRoleBindingsAux xs (x :: acc)
    rcases h with hx | ha
    · cases hx with
      | head => exact Or.inr List.mem_cons_self
      | tail _ htl => exact Or.inl htl
    · exact Or.inr (List.mem_cons_of_mem x ha)

private theorem parseRoleBindingsAux_byAddr_mem :
    ∀ (n : Nat) (accRev : List WRoleBinding) (byAddr : AddrNatTrie)
      (byRole : IdxDigestTree) (hasDup : Bool) (s : ByteList),
      (∀ a v, addrNatLookup byAddr a = Nat.succ v → ∃ b ∈ accRev, b.addr = a ∧ b.roleIdx = v) →
      (parseRoleBindingsAux accRev byAddr byRole hasDup n s).ok = true →
      ∀ a v, addrNatLookup (parseRoleBindingsAux accRev byAddr byRole hasDup n s).byAddr a = Nat.succ v →
        ∃ b ∈ (parseRoleBindingsAux accRev byAddr byRole hasDup n s).vals,
          b.addr = a ∧ b.roleIdx = v
  | 0, accRev, byAddr, _, _, _, hinv, _, a, v, hlk => by
    unfold parseRoleBindingsAux at hlk ⊢
    obtain ⟨b, hb, ha, hr⟩ := hinv a v hlk
    exact ⟨b, mem_revRoleBindingsAux accRev [] (Or.inl hb), ha, hr⟩
  | n + 1, accRev, byAddr, byRole, hasDup, s, hinv, hok, a, v, hlk => by
    unfold parseRoleBindingsAux at hok hlk ⊢
    dsimp only at hok hlk ⊢
    split at hok
    · exact nomatch hok
    · rename_i hcond1
      simp only [hcond1] at hlk ⊢
      split at hok
      · exact nomatch hok
      · rename_i hcond2
        simp only [hcond2] at hlk ⊢
        try dsimp only at hok hlk ⊢
        apply parseRoleBindingsAux_byAddr_mem n _ _ _ _ _ ?_ hok a v hlk
        intro a' v' hlk'
        rcases addrNatLookup_insert_mem byAddr a' _ _ (Nat.succ v') (Nat.succ_ne_zero v') hlk' with
          ⟨rfl, hveq⟩ | hOld
        · exact ⟨{ roleIdx := (parseU8 s).val, addr := (parseAddrWords (parseU8 s).rest).addr },
            List.mem_cons_self, rfl, Nat.succ.inj hveq.symm⟩
        · obtain ⟨b, hb, ha', hr'⟩ := hinv a' v' hOld
          exact ⟨b, List.mem_cons_of_mem _ hb, ha', hr'⟩

private theorem strictAscBindings_ge :
    ∀ {minNext : Nat} {bs : List WRoleBinding},
      strictAscBindings minNext bs = true →
      ∀ b ∈ bs, minNext ≤ b.roleIdx
  | _, [], _, _, hm => nomatch hm
  | minNext, b :: rest, h, b', hm => by
    unfold strictAscBindings at h
    simp only [Bool.and_eq_true] at h
    have hle : minNext ≤ b.roleIdx := Nat.le_of_ble_eq_true h.1.1
    cases hm with
    | head => exact hle
    | tail _ htl =>
      have hge := strictAscBindings_ge h.2 b' htl
      omega

private theorem strictAscBindings_inj :
    ∀ {minNext : Nat} {bs : List WRoleBinding},
      strictAscBindings minNext bs = true →
      ∀ {b₁ b₂}, b₁ ∈ bs → b₂ ∈ bs → b₁.roleIdx = b₂.roleIdx → b₁ = b₂
  | _, [], _, _, _, h1, _, _ => nomatch h1
  | minNext, b :: rest, h, b₁, b₂, h1, h2, heq => by
    unfold strictAscBindings at h
    simp only [Bool.and_eq_true] at h
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ ht2 =>
        have hge := strictAscBindings_ge h.2 b₂ ht2
        omega
    | tail _ ht1 =>
      cases h2 with
      | head =>
        have hge := strictAscBindings_ge h.2 b₁ ht1
        omega
      | tail _ ht2 => exact strictAscBindings_inj h.2 ht1 ht2 heq

private theorem roleOfIdx?_eq_some_idx {idx : Nat} {r : Role}
    (h : roleOfIdx? idx = some r) : idx = roleIdx r := by
  have hlt : idx < 108 := by
    unfold roleOfIdx? at h
    cases hblt : Nat.blt idx 108 with
    | false => rw [hblt] at h; exact nomatch h
    | true => exact Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hblt)
  have hcheck : (List.range 108).all (fun i =>
      match roleOfIdx? i with
      | some ro => Nat.beq i (roleIdx ro)
      | none => false) = true := by decide
  have hi := List.all_eq_true.mp hcheck idx (List.mem_range.mpr hlt)
  rw [h] at hi
  exact Nat.eq_of_beq_eq_true hi

private theorem parseWRoleTableExact_byAddr_mem {raw : ByteList} {rt : WRoleTable}
    (hp : parseWRoleTableExact raw = some rt) :
    strictAscBindings 0 rt.bound = true ∧
    (∀ a v, addrNatLookup rt.byAddr a = Nat.succ v →
      ∃ b ∈ rt.bound, b.addr = a ∧ b.roleIdx = v) := by
  unfold parseWRoleTableExact at hp
  cases raw with
  | nil => exact nomatch hp
  | cons _ r0 =>
    cases r0 with
    | nil => exact nomatch hp
    | cons _ r1 =>
      cases r1 with
      | nil => exact nomatch hp
      | cons _ r2 =>
        cases r2 with
        | nil => exact nomatch hp
        | cons n rest0 =>
          dsimp only at hp
          split at hp; · exact nomatch hp
          split at hp; · exact nomatch hp
          rename_i hbok
          try dsimp only at hp
          split at hp
          · try dsimp only at hp
            split at hp; · exact nomatch hp
            try dsimp only at hp
            split at hp
            · try dsimp only at hp
              split at hp
              · rename_i hasc
                cases hp
                have hasc' := (Bool.and_eq_true _ _).mp hasc
                refine ⟨hasc'.1, ?_⟩
                intro a v hlk
                exact parseRoleBindingsAux_byAddr_mem n [] .empty .empty false rest0
                  (fun _ _ h0 => nomatch h0) hbok a v hlk
              · exact nomatch hp
            · exact nomatch hp
          · exact nomatch hp

/-! ## Section 2: Store Authentication Predicates & Self-Contained Collector Provenance -/

/-- A role table at `addr` is present in `p.roles`, BLAKE3-authenticated against `addr`,
parsed exactly by `parseWRoleTableExact`, and passes `checkWRoleTable`. -/
def AuthRoleTableIn (p : VerifyParams) (addr : DigestWords) (rt : WRoleTable) : Prop :=
  ∃ raw : ByteList,
    (addr, raw) ∈ p.roles ∧
    blake3PureWords raw = addr ∧
    parseWRoleTableExact raw = some rt ∧
    checkWRoleTable rt = true

/-- **Role-table key injectivity (`§3.2`):** for any authenticated role table `rt`, distinct
`DigestWordsOk` addresses (in particular any BLAKE3 digests) never map to the same kernel key. -/
theorem keyOfAddr_inj_of_authRoleTable {p : VerifyParams} {rAddr : DigestWords} {rt : WRoleTable}
    (hRT : AuthRoleTableIn p rAddr rt)
    {a₁ a₂ : DigestWords} (h1 : DigestWordsOk a₁) (h2 : DigestWordsOk a₂)
    (heq : keyOfAddr rt a₁ = keyOfAddr rt a₂) : a₁ = a₂ := by
  obtain ⟨raw, _, _, hp, _⟩ := hRT
  obtain ⟨hasc, hbyAddr⟩ := parseWRoleTableExact_byAddr_mem hp
  unfold keyOfAddr at heq
  cases hl1 : lookupRoleByAddr rt a₁ with
  | none =>
    cases hl2 : lookupRoleByAddr rt a₂ with
    | none =>
      rw [hl1, hl2] at heq
      exact addressOfDigestWords_inj h1 h2 (Key.id.inj heq)
    | some _ => rw [hl1, hl2] at heq; exact nomatch heq
  | some r1 =>
    cases hl2 : lookupRoleByAddr rt a₂ with
    | none => rw [hl1, hl2] at heq; exact nomatch heq
    | some r2 =>
      rw [hl1, hl2] at heq
      have hrEq : r1 = r2 := Key.role.inj heq
      subst hrEq
      unfold lookupRoleByAddr at hl1 hl2
      cases hn1 : addrNatLookup rt.byAddr a₁ with
      | zero => rw [hn1] at hl1; exact nomatch hl1
      | succ idx1 =>
        rw [hn1] at hl1
        cases hn2 : addrNatLookup rt.byAddr a₂ with
        | zero => rw [hn2] at hl2; exact nomatch hl2
        | succ idx2 =>
          rw [hn2] at hl2
          have hidx1 : idx1 = roleIdx r1 := roleOfIdx?_eq_some_idx hl1
          have hidx2 : idx2 = roleIdx r1 := roleOfIdx?_eq_some_idx hl2
          obtain ⟨b1, hb1, ha1, hr1⟩ := hbyAddr a₁ idx1 hn1
          obtain ⟨b2, hb2, ha2, hr2⟩ := hbyAddr a₂ idx2 hn2
          have hbEq : b1 = b2 := strictAscBindings_inj hasc hb1 hb2 (by omega)
          rw [← ha1, ← ha2, hbEq]

/-- Two `AuthRoleTableIn` witnesses sharing the same role-table address `bindAddr` either
decode the exact same `WRoleTable` or exhibit a concrete BLAKE3 collision between the role-table
bytes in `pB.roles` and `pT.roles`. -/
theorem authRoleTableIn_unique_or_collision {pB pT : VerifyParams} {bindAddr : DigestWords}
    {rtB rtT : WRoleTable}
    (hB : AuthRoleTableIn pB bindAddr rtB) (hT : AuthRoleTableIn pT bindAddr rtT) :
    rtB = rtT ∨
    (∃ rawB rawT : ByteList,
      (bindAddr, rawB) ∈ pB.roles ∧
      (bindAddr, rawT) ∈ pT.roles ∧
      rawB ≠ rawT ∧
      blake3PureWords rawB = bindAddr ∧
      blake3PureWords rawT = bindAddr) := by
  obtain ⟨rawB, hmemB, hhashB, hpB, _⟩ := hB
  obtain ⟨rawT, hmemT, hhashT, hpT, _⟩ := hT
  by_cases hraw : rawB = rawT
  · subst hraw
    rw [hpB] at hpT
    exact Or.inl (Option.some.inj hpT)
  · exact Or.inr ⟨rawB, rawT, hmemB, hmemT, hraw, hhashB, hhashT⟩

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
      dsimp only at h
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

def AuthConstStore (s : Store) (addr : DigestWords) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc

def AuthConstStoreEq (s : Store) (addr : DigestWords) (c : WConstant) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc ∧ pc.c = c

def ConstTrieAuthStrict (s : Store) (t : ConstTrie) : Prop :=
  ∀ addr lc, constTrieLookup t addr = some lc → AuthConstStoreEq s addr lc.c

def BlobTrieAuthStrict (s : Store) (t : BlobTrie) : Prop :=
  ∀ addr bs, blobTrieLookup t addr = some bs → s.readBlob addr = some bs

/-- Every literal blob loaded in `t` is present in `p.blobs` and BLAKE3-authenticated against
its lookup key. -/
def BlobTrieAuthIn (p : VerifyParams) (t : BlobTrie) : Prop :=
  ∀ addr bs, blobTrieLookup t addr = some bs → (addr, bs) ∈ p.blobs ∧ blake3PureWords bs = addr

def RecsTrieAuthStrict (s : Store) (t : RecsTrie) : Prop :=
  ∀ k lc, lc ∈ recsTrieLookup t k →
    AuthConstStoreEq s lc.addr lc.c ∧
    ((∃ r, lc.c.info = .recr r) ∨ ∃ ms, lc.c.info = .muts ms ∧ mutsAllRecr ms = true)

/-- Complete collector authentication and isolation invariant for a self-contained `LoadedEnv`. -/
structure LoadedEnvInv (s : Store) (st : LoadedEnv) : Prop where
  consts : ConstTrieAuthStrict s st.consts
  blobs : BlobTrieAuthStrict s st.blobs
  recs : RecsTrieAuthStrict s st.recsByMajor
  modelKeysAux : ModelKeysOnlyAux st.modelKeys
  modelKeysNoAdv : s.advice = .empty → st.modelKeys = .empty
  modelKeysFromAdvice : ModelKeysFromAdviceStore s st.modelKeys
  assumedEmpty : st.assumedSet = .empty

theorem blobTrieAuthStrict_to_verifyParams {p : VerifyParams} {t : BlobTrie}
    (h : BlobTrieAuthStrict p.index t) : BlobTrieAuthIn p t := by
  intro addr bs hlk
  obtain ⟨hmem, hhash⟩ := readAuth_sound (h addr bs hlk)
  exact ⟨index_blobs_mem hmem, hhash⟩

private theorem index_advice_empty {p : VerifyParams} (h : p.advice = []) :
    p.index.advice = .empty := by
  unfold VerifyParams.index
  simp [h, blobTrieOfList]

private def VisitedAuthStrict (s : Store) (visiting : AddrNatTrie) (st : LoadedEnv) : Prop :=
  ∀ addr, addrSetContains st.orderSet addr = true ∨ addrSetContains visiting addr = true →
    AuthConstStore s addr

private def ExitAuthStrict (s : Store) (todo : List WorkItem) : Prop :=
  ∀ addr b, WorkItem.exit addr b ∈ todo → b = false ∧ AuthConstStore s addr

private theorem authConstStore_to_verifyParams {p : VerifyParams} {addr : DigestWords}
    (h : AuthConstStore p.index addr) : AuthConstStrictIn p addr := by
  obtain ⟨raw, pc, hread, hparse⟩ := h
  obtain ⟨hlk, hhash⟩ := readAuth_sound hread
  exact ⟨raw, pc, index_consts_mem hlk, hhash, hparse⟩

private theorem loadBlobsStore_authStrict {s : Store} :
    ∀ {ds : List DigestWords} {acc acc' : BlobTrie},
      BlobTrieAuthStrict s acc →
      loadBlobsStore s ds acc = some acc' →
      BlobTrieAuthStrict s acc'
  | [], _, _, hacc, h => by cases h; exact hacc
  | a :: rest, acc, acc', hacc, h => by
    unfold loadBlobsStore at h
    cases hlk : blobTrieLookup acc a with
    | some _ =>
      rw [hlk] at h; dsimp only at h
      exact loadBlobsStore_authStrict hacc h
    | none =>
      rw [hlk] at h; dsimp only at h
      cases hr : s.readBlob a with
      | none => rw [hr] at h; exact nomatch h
      | some bs =>
        rw [hr] at h; dsimp only at h
        apply loadBlobsStore_authStrict _ h
        intro addr bs' hfind
        rcases blobTrieLookup_insert_mem acc addr a bs hfind with ⟨rfl, rfl⟩ | hOld
        · exact hr
        · exact hacc addr bs' hOld

private theorem loadedEnvInv_withBlobs {s : Store} {st : LoadedEnv} {ds : List DigestWords}
    {blobs' : BlobTrie} (hinv : LoadedEnvInv s st)
    (hb : loadBlobsStore s ds st.blobs = some blobs') :
    LoadedEnvInv s { st with blobs := blobs' } where
  consts := hinv.consts
  blobs := loadBlobsStore_authStrict hinv.blobs hb
  recs := hinv.recs
  modelKeysAux := hinv.modelKeysAux
  modelKeysNoAdv := hinv.modelKeysNoAdv
  modelKeysFromAdvice := hinv.modelKeysFromAdvice
  assumedEmpty := hinv.assumedEmpty

private theorem recordLoadedConst_orderSet (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).orderSet = st.orderSet := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr <;> rfl

private theorem recordLoadedConst_modelKeys (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).modelKeys = st.modelKeys := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr <;> rfl

private theorem recordLoadedConst_inv {s : Store} {lc : LoadedConst} {st : LoadedEnv}
    (hinv : LoadedEnvInv s st)
    (hlc : AuthConstStoreEq s lc.addr lc.c) :
    LoadedEnvInv s (recordLoadedConst lc st) := by
  unfold recordLoadedConst
  cases hlk : constTrieLookup st.consts lc.addr with
  | some _ => exact hinv
  | none =>
    refine ⟨?_, hinv.blobs, ?_, hinv.modelKeysAux, hinv.modelKeysNoAdv, hinv.modelKeysFromAdvice, hinv.assumedEmpty⟩
    · intro addr lc' hfind
      rcases constTrieLookup_insert_mem st.consts addr lc.addr lc hfind with ⟨rfl, rfl⟩ | hOld
      · exact hlc
      · exact hinv.consts addr lc' hOld
    · intro k lc' hm
      cases hinfo : lc.c.info with
      | recr r =>
        rw [hinfo] at hm; dsimp only at hm
        cases hmaj : wRecMajorIndAddr? lc.c r with
        | none => rw [hmaj] at hm; exact hinv.recs k lc' hm
        | some indAddr =>
          rw [hmaj] at hm
          rcases recsTrieLookup_cons_mem st.recsByMajor k indAddr lc hm with ⟨_, rfl⟩ | hOld
          · exact ⟨hlc, Or.inl ⟨r, hinfo⟩⟩
          · exact hinv.recs k lc' hOld
      | muts ms =>
        rw [hinfo] at hm; dsimp only at hm
        cases hall : mutsAllRecr ms with
        | false => rw [hall] at hm; exact hinv.recs k lc' hm
        | true =>
          rw [hall] at hm; dsimp only at hm
          cases hmaj : firstMutsRecMajorAddr? lc.c ms with
          | none => rw [hmaj] at hm; exact hinv.recs k lc' hm
          | some indAddr =>
            rw [hmaj] at hm
            rcases recsTrieLookup_cons_mem st.recsByMajor k indAddr lc hm with ⟨_, rfl⟩ | hOld
            · exact ⟨hlc, Or.inr ⟨ms, hinfo, hall⟩⟩
            · exact hinv.recs k lc' hOld
      | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
        rw [hinfo] at hm; exact hinv.recs k lc' hm

private theorem recordLoadedConst_mk_inv {s : Store}
    {addr : DigestWords} {c : WConstant} {hintTag : Nat} {usedRefs : WConstRefs}
    {refsExact : Bool} {usedShare : Option IdxBoolTree} {st : LoadedEnv} {blobs' : BlobTrie}
    {ds : List DigestWords}
    (hinv : LoadedEnvInv s st)
    (hb : loadBlobsStore s ds st.blobs = some blobs')
    (hlc : AuthConstStoreEq s addr c) :
    LoadedEnvInv s
      (recordLoadedConst { addr, c, hintTag, usedRefs, refsExact, usedShare }
        { st with blobs := blobs' }) :=
  recordLoadedConst_inv (lc := { addr, c, hintTag, usedRefs, refsExact, usedShare })
    (st := { st with blobs := blobs' }) (loadedEnvInv_withBlobs hinv hb) hlc

private theorem loadOneEvOpt_sound {s : Store} {consts : ConstTrie} {a : DigestWords}
    {pc : ParsedWConst} {cached : Bool}
    (h : (match constTrieLookup consts a with
          | some existing =>
            some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
          | none =>
            match s.readConst a with
            | none => none
            | some cBytes =>
              match parseWConstantWithRefs cBytes with
              | none => none
              | some pc' => some (pc', false)) = some (pc, cached)) :
    cached = true ∨ AuthConstStoreEq s a pc.c := by
  cases hlk : constTrieLookup consts a with
  | some _ =>
    rw [hlk] at h; cases h; exact Or.inl rfl
  | none =>
    rw [hlk] at h; dsimp only at h
    cases hr : s.readConst a with
    | none => rw [hr] at h; exact nomatch h
    | some cBytes =>
      rw [hr] at h; dsimp only at h
      cases hp : parseWConstantWithRefs cBytes with
      | none => rw [hp] at h; exact nomatch h
      | some _ =>
        rw [hp] at h; cases h
        exact Or.inr ⟨cBytes, pc, hr, hp, rfl⟩

private theorem loadOneEvDPrj_authStrict {s : Store} {rt : WRoleTable}
    {blk : DigestWords} {baseDeps : List DigestWords} {st st1 : LoadedEnv} {r : EvProofLoad}
    (hr : (let blkOpt : Option (ParsedWConst × Bool) :=
             match constTrieLookup st1.consts blk with
             | some existing =>
               some ({ c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact }, true)
             | none =>
               match s.readConst blk with
               | none => none
               | some blkBytes =>
                 match parseWConstantWithRefs blkBytes with
                 | none => none
                 | some bpc => some (bpc, false)
           match blkOpt with
           | none => { ok := false, st := st1, childDeps := [] }
           | some (bpc, blkCached) =>
             let bc := bpc.c
             match wConstIsUnsafe bc with
             | true => { ok := false, st := st1, childDeps := [] }
             | false =>
               let bRefInfo := match bpc.refsExact with
                 | true => bpc.usedRefs
                 | false => usedRefIdxsOfWConst bc
               let bRefsTree := buildIdxDigestTree bc.refs
               match resolveRefAddrsTree bRefsTree bRefInfo.constRefs with
               | none => { ok := false, st := st1, childDeps := [] }
               | some bcDeps =>
                 match resolveRefAddrsTree bRefsTree bRefInfo.blobRefs with
                 | none => { ok := false, st := st1, childDeps := [] }
                 | some bbDeps =>
                   match loadBlobsStore s bbDeps st1.blobs with
                   | none => { ok := false, st := st1, childDeps := [] }
                   | some blobs2 =>
                     let st2 : LoadedEnv :=
                       match blkCached with
                       | true => { st1 with blobs := blobs2 }
                       | false =>
                         recordLoadedConst
                           { addr := blk, c := bc, hintTag := 0, usedRefs := bRefInfo, refsExact := true }
                           { st1 with blobs := blobs2 }
                     let bLitDeps := implicitDepsForConst rt blk bRefInfo.hasNatLit bRefInfo.hasStrLit
                     { ok := true, st := st2,
                       childDeps := listAppendDigestWords baseDeps (listAppendDigestWords bcDeps bLitDeps) })
          = r)
    (hinv1 : LoadedEnvInv s st1)
    (hord1 : st1.orderSet = st.orderSet)
    (hmk1 : st1.modelKeys = st.modelKeys) :
    LoadedEnvInv s r.st ∧ r.st.orderSet = st.orderSet ∧ r.st.modelKeys = st.modelKeys := by
  dsimp only at hr
  split at hr; · cases hr; exact ⟨hinv1, hord1, hmk1⟩
  rename_i bpc blkCached hblkOpt
  have hblk' := loadOneEvOpt_sound hblkOpt
  clear hblkOpt
  rcases bpc with ⟨_, _, bRefsExact⟩
  cases bRefsExact <;> dsimp only at hr
  all_goals
    split at hr; · cases hr; exact ⟨hinv1, hord1, hmk1⟩
    split at hr; · cases hr; exact ⟨hinv1, hord1, hmk1⟩
    split at hr; · cases hr; exact ⟨hinv1, hord1, hmk1⟩
    split at hr; · cases hr; exact ⟨hinv1, hord1, hmk1⟩
    rename_i _ hblobs2
    cases hr
    rcases hblk' with rfl | hblkSelf
    · exact ⟨loadedEnvInv_withBlobs hinv1 hblobs2, hord1, hmk1⟩
    · cases blkCached
      · exact ⟨recordLoadedConst_mk_inv hinv1 hblobs2 hblkSelf,
               (recordLoadedConst_orderSet _ _).trans hord1,
               (recordLoadedConst_modelKeys _ _).trans hmk1⟩
      · exact ⟨loadedEnvInv_withBlobs hinv1 hblobs2, hord1, hmk1⟩

private theorem loadOneEvConstStore_authStrict {s : Store} {rt : WRoleTable}
    {addr : DigestWords} {st : LoadedEnv}
    (hinv : LoadedEnvInv s st) :
    LoadedEnvInv s (loadOneEvConstStore s rt addr st).st ∧
    (loadOneEvConstStore s rt addr st).st.orderSet = st.orderSet ∧
    (loadOneEvConstStore s rt addr st).st.modelKeys = st.modelKeys := by
  suffices ∀ res, loadOneEvConstStore s rt addr st = res →
      LoadedEnvInv s res.st ∧ res.st.orderSet = st.orderSet ∧ res.st.modelKeys = st.modelKeys from this _ rfl
  intro res hres
  unfold loadOneEvConstStore at hres
  dsimp only at hres
  split at hres
  · cases hres; exact ⟨hinv, rfl, rfl⟩
  · rename_i pc alreadyCached hloaded
    have hloaded' := loadOneEvOpt_sound hloaded
    clear hloaded
    rcases pc with ⟨_, _, refsExact⟩
    cases alreadyCached
    · rcases hloaded' with hfalse | hself
      · exact nomatch hfalse
      · cases refsExact <;> dsimp only at hres
        all_goals
          split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
          split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
          split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
          split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
          rename_i _ hblobs1
          split at hres
          · exact loadOneEvDPrj_authStrict hres
              (recordLoadedConst_mk_inv hinv hblobs1 hself) (recordLoadedConst_orderSet _ _)
              (recordLoadedConst_modelKeys _ _)
          all_goals
            cases hres
            exact ⟨recordLoadedConst_mk_inv hinv hblobs1 hself, recordLoadedConst_orderSet _ _,
              recordLoadedConst_modelKeys _ _⟩
    · clear hloaded'
      cases refsExact <;> dsimp only at hres
      all_goals
        split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
        split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
        split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
        split at hres; · cases hres; exact ⟨hinv, rfl, rfl⟩
        rename_i blobs1 hblobs1
        have hinv1 := loadedEnvInv_withBlobs hinv hblobs1
        split at hres
        · exact loadOneEvDPrj_authStrict (st1 := { st with blobs := blobs1 }) hres hinv1 rfl rfl
        all_goals
          cases hres
          exact ⟨hinv1, rfl, rfl⟩

private theorem loadEvProofsStore_authStrict {s : Store} {rt : WRoleTable} :
    ∀ (ps : List DigestWords) {st : LoadedEnv},
      LoadedEnvInv s st →
      LoadedEnvInv s (loadEvProofsStore s rt ps st).st ∧
      (loadEvProofsStore s rt ps st).st.orderSet = st.orderSet ∧
      (loadEvProofsStore s rt ps st).st.modelKeys = st.modelKeys
  | [], _, hinv => ⟨hinv, rfl, rfl⟩
  | pAddr :: rest, st, hinv => by
    unfold loadEvProofsStore
    dsimp only
    obtain ⟨hinv1, hord1, hmk1⟩ := loadOneEvConstStore_authStrict (s := s) (rt := rt) (addr := pAddr) hinv
    cases hok1 : (loadOneEvConstStore s rt pAddr st).ok with
    | false => exact ⟨hinv, rfl, rfl⟩
    | true =>
      dsimp only
      obtain ⟨hinv2, hord2, hmk2⟩ := loadEvProofsStore_authStrict rest hinv1
      cases hok2 : (loadEvProofsStore s rt rest (loadOneEvConstStore s rt pAddr st).st).ok with
      | false => exact ⟨hinv, rfl, rfl⟩
      | true => exact ⟨hinv2, hord2.trans hord1, hmk2.trans hmk1⟩

private theorem loadEvProofsStore_blobs_authStrict {s : Store} {rt : WRoleTable}
    {ps ds : List DigestWords} {st : LoadedEnv} {blobs' : BlobTrie}
    (hinv : LoadedEnvInv s st)
    (hb : loadBlobsStore s ds st.blobs = some blobs') :
    LoadedEnvInv s (loadEvProofsStore s rt ps { st with blobs := blobs' }).st ∧
    (loadEvProofsStore s rt ps { st with blobs := blobs' }).st.orderSet = st.orderSet ∧
    (loadEvProofsStore s rt ps { st with blobs := blobs' }).st.modelKeys = st.modelKeys :=
  @loadEvProofsStore_authStrict s rt ps { st with blobs := blobs' } (loadedEnvInv_withBlobs hinv hb)

private theorem loadModelRecLoad_sound {s : Store} {rt : WRoleTable}
    {recBlock : DigestWords} {st : LoadedEnv}
    {recC : WConstant} {st1 : LoadedEnv} {recDeps : List DigestWords}
    (hinv : LoadedEnvInv s st)
    (h : (match constTrieLookup st.consts recBlock with
          | some existing =>
            let rRefInfo := match existing.refsExact with
              | true => existing.usedRefs
              | false => usedRefIdxsOfWConst existing.c
            let rRefsTree := buildIdxDigestTree existing.c.refs
            match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
            | none => none
            | some rcDeps =>
              let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
              some (existing.c, st, listAppendDigestWords rcDeps rImpl)
          | none =>
            match s.readConst recBlock with
            | none => none
            | some recBytes =>
              match parseWConstantWithRefs recBytes with
              | none => none
              | some recPC =>
                let recC' := recPC.c
                match wConstIsUnsafe recC' with
                | true => none
                | false =>
                  let rRefInfo := recPC.usedRefs
                  let rRefsTree := buildIdxDigestTree recC'.refs
                  match resolveRefAddrsTree rRefsTree rRefInfo.constRefs with
                  | none => none
                  | some rcDeps =>
                    match resolveRefAddrsTree rRefsTree rRefInfo.blobRefs with
                    | none => none
                    | some rbDeps =>
                      match loadBlobsStore s rbDeps st.blobs with
                      | none => none
                      | some blobs' =>
                        let recLC : LoadedConst :=
                          { addr := recBlock, c := recC', hintTag := 0,
                            usedRefs := rRefInfo, refsExact := true }
                        let st1' := recordLoadedConst recLC { st with blobs := blobs' }
                        let rImpl := implicitDepsForConst rt recBlock rRefInfo.hasNatLit rRefInfo.hasStrLit
                        some (recC', st1', listAppendDigestWords rcDeps rImpl))
          = some (recC, st1, recDeps)) :
    LoadedEnvInv s st1 ∧ st1.orderSet = st.orderSet ∧ st1.modelKeys = st.modelKeys ∧ AuthConstStoreEq s recBlock recC := by
  cases hlk : constTrieLookup st.consts recBlock with
  | some existing =>
    rw [hlk] at h; dsimp only at h
    cases hre : existing.refsExact <;> (rw [hre] at h; dsimp only at h)
    all_goals
      split at h
      · exact nomatch h
      · cases h; exact ⟨hinv, rfl, rfl, hinv.consts recBlock existing hlk⟩
  | none =>
    rw [hlk] at h; dsimp only at h
    cases hr : s.readConst recBlock with
    | none => rw [hr] at h; exact nomatch h
    | some recBytes =>
      rw [hr] at h; dsimp only at h
      cases hp : parseWConstantWithRefs recBytes with
      | none => rw [hp] at h; exact nomatch h
      | some recPC =>
        rw [hp] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        rename_i _ hblobs'
        cases h
        exact ⟨recordLoadedConst_mk_inv hinv hblobs' ⟨recBytes, recPC, hr, hp, rfl⟩,
          recordLoadedConst_orderSet _ _, recordLoadedConst_modelKeys _ _, ⟨recBytes, recPC, hr, hp, rfl⟩⟩

private theorem loadModelAdviceStore_authStrict {s : Store} {rt : WRoleTable}
    {blockAddr : DigestWords} {st : LoadedEnv}
    (hinv : LoadedEnvInv s st)
    (hdisj : ModelKeysDisjointRoles rt st.modelKeys) :
    LoadedEnvInv s (loadModelAdviceStore s rt blockAddr st).st ∧
    ModelKeysDisjointRoles rt (loadModelAdviceStore s rt blockAddr st).st.modelKeys ∧
    (loadModelAdviceStore s rt blockAddr st).st.orderSet = st.orderSet ∧
    (∀ a b, WorkItem.exit a b ∉ (loadModelAdviceStore s rt blockAddr st).nextWork) := by
  suffices ∀ res, loadModelAdviceStore s rt blockAddr st = res →
      LoadedEnvInv s res.st ∧
      ModelKeysDisjointRoles rt res.st.modelKeys ∧
      res.st.orderSet = st.orderSet ∧
      (∀ a b, WorkItem.exit a b ∉ res.nextWork) from this _ rfl
  intro res hres
  unfold loadModelAdviceStore at hres
  dsimp only at hres
  have hfail : LoadedEnvInv s st ∧ ModelKeysDisjointRoles rt st.modelKeys ∧ st.orderSet = st.orderSet ∧
      (∀ a b, WorkItem.exit a b ∉ ([] : List WorkItem)) :=
    ⟨hinv, hdisj, rfl, fun _ _ h => nomatch h⟩
  cases hlkBlk : constTrieLookup st.consts blockAddr with
  | none => rw [hlkBlk] at hres; cases hres; exact hfail
  | some lc =>
    rw [hlkBlk] at hres; dsimp only at hres
    cases hinfoBlk : lc.c.info with
    | muts ms =>
      rw [hinfoBlk] at hres; dsimp only at hres
      cases hmod : blockIsModeled blake3PureWords st blockAddr lc.c ms with
      | false => rw [hmod] at hres; cases hres; exact hfail
      | true =>
        rw [hmod] at hres; dsimp only at hres
        cases hreadAdv : s.readAdvice blockAddr with
        | none => rw [hreadAdv] at hres; cases hres; exact hfail
        | some payloadBytes =>
          rw [hreadAdv] at hres
          cases payloadBytes with
          | nil => cases hres; exact hfail
          | cons b bs =>
            dsimp only at hres
            set pHead := parseModelPayloadHead (.cons b bs)
            cases hHeadOk : pHead.ok with
            | false => rw [hHeadOk] at hres; cases hres; exact hfail
            | true =>
              rw [hHeadOk] at hres; dsimp only at hres
              split at hres; · cases hres; exact hfail
              rename_i recC st1 recDeps hrecLoad
              obtain ⟨hinv1, hord1, hmk1Eq, hrecAuth⟩ := loadModelRecLoad_sound hinv hrecLoad
              have hdisj1 : ModelKeysDisjointRoles rt st1.modelKeys := hmk1Eq ▸ hdisj
              cases hFirst : findFirstIndc 0 ms with
              | none => rw [hFirst] at hres; cases hres; exact hfail
              | some firstPair =>
                rw [hFirst] at hres; dsimp only at hres
                cases hMetas : collectRecBlockMeta rt blake3PureWords pHead.recBlock firstPair.2.lvls recC with
                | none => rw [hMetas] at hres; cases hres; exact hfail
                | some recMetas =>
                  rw [hMetas] at hres; dsimp only at hres
                  set tcKeys := collectBlockTypeAndCtorKeysAux rt blake3PureWords blockAddr 0 ms
                  set pTail := parseModelPayloadTail tcKeys.1.length tcKeys.2.length
                    recMetas.length (sumModelRecRules recMetas) pHead.tail
                  cases hTailOk : pTail.ok with
                  | false => rw [hTailOk] at hres; cases hres; exact hfail
                  | true =>
                    rw [hTailOk] at hres; dsimp only at hres
                    cases hmk1 : insertSimpleModels rt st1.modelKeys tcKeys.1 pTail.typeModels with
                    | none => rw [hmk1] at hres; cases hres; exact hfail
                    | some mk1 =>
                      rw [hmk1] at hres; dsimp only at hres
                      cases hmk2 : insertSimpleModels rt mk1 tcKeys.2 pTail.ctorModels with
                      | none => rw [hmk2] at hres; cases hres; exact hfail
                      | some mk2 =>
                        rw [hmk2] at hres; dsimp only at hres
                        cases hmk3 : insertRecAndIotaModels rt mk2 firstPair.2.lvls recMetas pTail.recModels pTail.iotas with
                        | none => rw [hmk3] at hres; cases hres; exact hfail
                        | some mk3 =>
                          rw [hmk3] at hres; dsimp only at hres
                          cases hmk4 : insertProjModelsIfPresent rt lc.c mk3 tcKeys.1 ms pTail.tail with
                          | none => rw [hmk4] at hres; cases hres; exact hfail
                          | some mk4 =>
                            rw [hmk4] at hres; cases hres
                            have hAux1 := insertSimpleModels_aux hinv1.modelKeysAux hmk1
                            have hAux2 := insertSimpleModels_aux hAux1 hmk2
                            have hAux3 := insertRecAndIotaModels_aux hAux2 hmk3
                            have hAux4 := insertProjModelsIfPresent_aux hAux3 hmk4
                            have hDisj1 := insertSimpleModels_disjointRoles hdisj1 hmk1
                            have hDisj2 := insertSimpleModels_disjointRoles hDisj1 hmk2
                            have hDisj3 := insertRecAndIotaModels_disjointRoles hDisj2 hmk3
                            have hDisj4 := insertProjModelsIfPresent_disjointRoles hDisj3 hmk4
                            have hNoAdv : s.advice = .empty → False := by
                              intro hemp
                              unfold Store.readAdvice at hreadAdv
                              rw [hemp] at hreadAdv
                              exact nomatch hreadAdv
                            obtain ⟨blkRaw, blkPC, hReadBlk, hParseBlk, hBlkCEq⟩ := hinv.consts blockAddr lc hlkBlk
                            obtain ⟨recRaw, recPC, hReadRec, hParseRec, hRecCEq⟩ := hrecAuth
                            have hCounts : recBlockCounts? recPC.c = some (recMetas.length, sumModelRecRules recMetas) := by
                              rw [hRecCEq]; exact collectRecBlockMeta_counts hMetas
                            have hLens := collectBlockTypeAndCtorKeysAux_lengths rt blake3PureWords blockAddr 0 ms
                            have hPTailEq : pTail = parseModelPayloadTail (mutsTypeAndCtorCounts ms).1
                                (mutsTypeAndCtorCounts ms).2 recMetas.length (sumModelRecRules recMetas) pHead.tail := by
                              dsimp only [pTail, tcKeys]
                              rw [hLens.1, hLens.2]
                            have hInPayload : ∀ a : DigestWords,
                                (a ∈ pTail.typeModels ∨ a ∈ pTail.ctorModels ∨ a ∈ pTail.recModels ∨
                                 a ∈ pTail.iotas ∨ a ∈ projModelAddrs lc.c ms pTail.tail) →
                                AdviceRemapsAddrStore s a := by
                              intro a ha
                              refine ⟨blockAddr, blkRaw, .cons b bs, blkPC, ms, recRaw, recPC,
                                recMetas.length, sumModelRecRules recMetas,
                                hReadBlk, hParseBlk, hBlkCEq.symm ▸ hinfoBlk,
                                hreadAdv, (fun h => nomatch h), hHeadOk, hReadRec, hParseRec, hCounts,
                                hPTailEq ▸ hTailOk, ?_⟩
                              rw [← hPTailEq, hBlkCEq]
                              exact ha
                            have hAdv1 := insertSimpleModels_preserves_pred hinv1.modelKeysFromAdvice
                              (fun a ha => hInPayload a (Or.inl ha)) hmk1
                            have hAdv2 := insertSimpleModels_preserves_pred hAdv1
                              (fun a ha => hInPayload a (Or.inr (Or.inl ha))) hmk2
                            have hAdv3 := insertRecAndIotaModels_preserves_pred hAdv2
                              (fun a ha => hInPayload a (Or.inr (Or.inr (Or.inl ha))))
                              (fun a ha => hInPayload a (Or.inr (Or.inr (Or.inr (Or.inl ha))))) hmk3
                            have hAdv4 := insertProjModelsLoop_preserves_pred hAdv3
                              (fun a ha => hInPayload a (Or.inr (Or.inr (Or.inr (Or.inr ha))))) hmk4
                            refine ⟨⟨hinv1.consts, hinv1.blobs, hinv1.recs, hAux4,
                                     fun hemp => absurd hemp hNoAdv, hAdv4, hinv1.assumedEmpty⟩,
                                    hDisj4, hord1, fun a b hmem => ?_⟩
                            rcases mem_listAppendWorkItem.mp hmem with h1 | h2
                            · exact not_exit_mem_mkWorkItems false _ a b h1
                            · exact not_exit_mem_mkWorkItems false _ a b h2
    | defn _ | axio _ | quot _ | recr _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfoBlk] at hres; cases hres; exact hfail

private theorem collectOwnedNodeStore_selfContained_authStrict
    {s : Store} {rt : WRoleTable} {asmSet ownedSet : AddrNatTrie}
    {addr : DigestWords} {pc : ParsedWConst} {alreadyCached childEnforce : Bool}
    {st : LoadedEnv} {todo : List WorkItem}
    (hinv : LoadedEnvInv s st)
    (hself : AuthConstStoreEq s addr pc.c)
    (hexit : ExitAuthStrict s todo)
    (hok : (collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo).ok = true) :
    let step := collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo
    LoadedEnvInv s step.st ∧
    step.st.orderSet = st.orderSet ∧
    step.st.modelKeys = st.modelKeys ∧
    ExitAuthStrict s step.nextTodo ∧
    (∀ x ∈ todo, x ∈ step.nextTodo) := by
  suffices ∀ step,
      collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo = step →
      step.ok = true →
      LoadedEnvInv s step.st ∧
      step.st.orderSet = st.orderSet ∧
      step.st.modelKeys = st.modelKeys ∧
      ExitAuthStrict s step.nextTodo ∧
      (∀ x ∈ todo, x ∈ step.nextTodo) from this _ rfl hok
  rcases pc with ⟨c, _, refsExact⟩
  intro step hstep hok'
  unfold collectOwnedNodeStore at hstep
  dsimp only at hstep
  cases huns : wConstIsUnsafe c with
  | true => rw [huns] at hstep; cases hstep; exact nomatch hok'
  | false =>
    rw [huns] at hstep; dsimp only at hstep
    cases refsExact <;> dsimp only at hstep
    all_goals
      split at hstep
      · cases hstep; exact nomatch hok'
      · try dsimp only at hstep
        split at hstep
        · cases hstep; exact nomatch hok'
        · split at hstep
          · cases hstep; exact nomatch hok'
          · rename_i blobs' hblobs'
            try dsimp only at hstep
            have hselfA : AuthConstStore s addr :=
              let ⟨raw, pc', hr, hp, _⟩ := hself; ⟨raw, pc', hr, hp⟩
            cases alreadyCached <;> try dsimp only at hstep
            all_goals
              split at hstep
              · cases hstep; exact nomatch hok'
              · cases hinfo : c.info <;>
                  (rw [hinfo] at hstep; try dsimp only at hstep)
                all_goals
                  try (split at hstep <;> try dsimp only at hstep)
                all_goals
                  cases hstep
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  · first
                    | exact (loadEvProofsStore_blobs_authStrict (rt := rt)
                        (ps := evProofAddrsForDivMod rt addr) (blobs' := blobs') hinv hblobs').1
                    | exact (loadEvProofsStore_authStrict _ (recordLoadedConst_mk_inv hinv hblobs' hself)).1
                  · first
                    | exact (loadEvProofsStore_blobs_authStrict (rt := rt)
                        (ps := evProofAddrsForDivMod rt addr) (blobs' := blobs') hinv hblobs').2.1
                    | exact (loadEvProofsStore_authStrict _ (recordLoadedConst_mk_inv hinv hblobs' hself)).2.1.trans
                        (recordLoadedConst_orderSet _ _)
                  · first
                    | exact (loadEvProofsStore_blobs_authStrict (rt := rt)
                        (ps := evProofAddrsForDivMod rt addr) (blobs' := blobs') hinv hblobs').2.2
                    | exact (loadEvProofsStore_authStrict _ (recordLoadedConst_mk_inv hinv hblobs' hself)).2.2.trans
                        (recordLoadedConst_modelKeys _ _)
                  · intro a b hmem
                    rcases mem_listAppendWorkItem.mp hmem with h1 | hrest1
                    · exact absurd h1 (not_exit_mem_mkWorkItems _ _ _ _)
                    · rcases mem_listAppendWorkItem.mp hrest1 with h2 | hrest2
                      · exact absurd h2 (not_exit_mem_mkWorkItems _ _ _ _)
                      · rcases mem_listAppendWorkItem.mp hrest2 with h3 | hrest3
                        · exact absurd h3 (not_exit_mem_mkWorkItems _ _ _ _)
                        · rcases mem_listAppendWorkItem.mp hrest3 with h4 | htail
                          · exact absurd h4 (not_exit_mem_mkWorkItems _ _ _ _)
                          · first
                            | (cases htail with
                               | head => exact ⟨rfl, hselfA⟩
                               | tail _ htodo => exact hexit a b htodo)
                            | (cases htail with
                               | tail _ htail' =>
                                 cases htail' with
                                 | head => exact ⟨rfl, hselfA⟩
                                 | tail _ htodo => exact hexit a b htodo)
                  · intro x hx
                    refine mem_listAppendWorkItem.mpr (Or.inr
                      (mem_listAppendWorkItem.mpr (Or.inr
                        (mem_listAppendWorkItem.mpr (Or.inr
                          (mem_listAppendWorkItem.mpr (Or.inr ?_)))))))
                    first
                    | exact List.Mem.tail _ hx
                    | exact List.Mem.tail _ (List.Mem.tail _ hx)

/-- Self-contained (`useAssumed = false`) collector authentication & isolation invariant:
establishes `LoadedEnvInv s st'` (all constants, blobs, recursors, model-key isolation,
empty model keys when advice is empty, and empty `assumedSet`), `ModelKeysDisjointRoles rt st'.modelKeys`
(`S8-07`), AND authenticates every root `.enter a e false` item in `todo`. -/
private theorem collectStoreFuel_selfContained_authStrict
    {s : Store} {rt : WRoleTable} {strictOwned : Bool} {asmSet ownedSet : AddrNatTrie} :
    ∀ (fuel : Nat) {todo : List WorkItem} {visiting : AddrNatTrie} {st st' : LoadedEnv},
      collectStoreFuel s rt false strictOwned asmSet ownedSet fuel todo visiting st = some st' →
      LoadedEnvInv s st →
      ModelKeysDisjointRoles rt st.modelKeys →
      VisitedAuthStrict s visiting st →
      ExitAuthStrict s todo →
      LoadedEnvInv s st' ∧
      ModelKeysDisjointRoles rt st'.modelKeys ∧
      (∀ a e, WorkItem.enter a e false ∈ todo → AuthConstStore s a)
  | 0, _, _, _, _, h, _, _, _, _ => nomatch h
  | _ + 1, [], _, _, _, h, hinv, hdisj, _, _ => by
    unfold collectStoreFuel at h
    cases h
    exact ⟨⟨hinv.consts, hinv.blobs, hinv.recs, hinv.modelKeysAux,
            hinv.modelKeysNoAdv, hinv.modelKeysFromAdvice, hinv.assumedEmpty⟩,
           hdisj, fun _ _ hm => nomatch hm⟩
  | fuel + 1, item :: todo, visiting, st, st', h, hinv, hdisj, hvis, hexit => by
    unfold collectStoreFuel at h
    cases item with
    | exit addr isAssumed =>
      dsimp only at h
      obtain ⟨hisF, haddr⟩ := hexit addr isAssumed (List.Mem.head todo)
      subst hisF
      have hexit' : ExitAuthStrict s todo := fun a b hm => hexit a b (List.Mem.tail _ hm)
      cases hord : addrSetContains st.orderSet addr with
      | true =>
        rw [hord] at h; dsimp only at h
        obtain ⟨hinv', hdisj', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hinv hdisj hvis hexit'
        refine ⟨hinv', hdisj', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e htl
      | false =>
        rw [hord] at h; dsimp only at h
        have hinvNext : LoadedEnvInv s
            { st with
              orderSet := addrSetInsert st.orderSet addr
              order := addr :: st.order
              assumedSet := st.assumedSet } :=
          ⟨hinv.consts, hinv.blobs, hinv.recs, hinv.modelKeysAux, hinv.modelKeysNoAdv,
           hinv.modelKeysFromAdvice, hinv.assumedEmpty⟩
        have hvis' : VisitedAuthStrict s visiting
            { st with
              orderSet := addrSetInsert st.orderSet addr
              order := addr :: st.order
              assumedSet := st.assumedSet } := by
          intro a ha
          rcases ha with ho | hv
          · rcases addrSetContains_insert_mem st.orderSet a addr ho with rfl | hOld
            · exact haddr
            · exact hvis a (Or.inl hOld)
          · exact hvis a (Or.inr hv)
        obtain ⟨hinv', hdisj', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hinvNext hdisj hvis' hexit'
        refine ⟨hinv', hdisj', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e htl
    | checkModel addr =>
      dsimp only at h
      set mStep := loadModelAdviceStore s rt addr st
      cases hmok : mStep.ok with
      | false => rw [hmok] at h; exact nomatch h
      | true =>
        rw [hmok] at h; dsimp only at h
        obtain ⟨hinv1, hdisj1, hord1, hnoExit⟩ := loadModelAdviceStore_authStrict (s := s) (rt := rt) (blockAddr := addr) hinv hdisj
        have hvis1 : VisitedAuthStrict s visiting mStep.st := by
          intro a ha
          rw [hord1] at ha
          exact hvis a ha
        have hexit1 : ExitAuthStrict s (listAppendWorkItem mStep.nextWork todo) := by
          intro a b hm
          rcases mem_listAppendWorkItem.mp hm with h1 | h2
          · exact absurd h1 (hnoExit a b)
          · exact hexit a b (List.Mem.tail _ h2)
        obtain ⟨hinv', hdisj', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hinv1 hdisj1 hvis1 hexit1
        refine ⟨hinv', hdisj', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e (mem_listAppendWorkItem.mpr (Or.inr htl))
    | enter addr enforceOwned fromAssumed =>
      dsimp only at h
      have hexitTail : ExitAuthStrict s todo := fun a b hm => hexit a b (List.Mem.tail _ hm)
      split at h
      · exact nomatch h
      · try dsimp only at h
        cases hseen : (addrSetContains st.orderSet addr || addrSetContains visiting addr) with
        | true =>
          rw [hseen] at h; dsimp only at h
          have haddr : AuthConstStore s addr := by
            rcases (Bool.or_eq_true _ _).mp hseen with ho | hv
            · exact hvis addr (Or.inl ho)
            · exact hvis addr (Or.inr hv)
          obtain ⟨hinv', hdisj', hent⟩ := collectStoreFuel_selfContained_authStrict fuel h hinv hdisj hvis hexitTail
          refine ⟨hinv', hdisj', fun a e hm => ?_⟩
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
              LoadedEnvInv s st' ∧
              ModelKeysDisjointRoles rt st'.modelKeys ∧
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
              obtain ⟨hinv1, hord1, hmk1Eq, hexit1, hsub1⟩ :=
                collectOwnedNodeStore_selfContained_authStrict hinv hself hexitTail hsok
              have hdisj1 : ModelKeysDisjointRoles rt step.st.modelKeys := hmk1Eq ▸ hdisj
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
              obtain ⟨hinv', hdisj', hent⟩ := collectStoreFuel_selfContained_authStrict fuel hgo hinv1 hdisj1 hvis1 hexit1
              refine ⟨hinv', hdisj', fun a e hm => ?_⟩
              cases hm with
              | head => exact haddr
              | tail _ htl => exact hent a e (hsub1 _ htl)
          cases hlk : constTrieLookup st.consts addr with
          | some existing =>
            rw [hlk] at h; dsimp only at h
            exact hstep { c := existing.c, usedRefs := existing.usedRefs, refsExact := existing.refsExact } true
              (hinv.consts addr existing hlk) h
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

private theorem default_loadedEnv_inv (s : Store) :
    LoadedEnvInv s (default : LoadedEnv) where
  consts := fun _ _ h => nomatch h
  blobs := fun _ _ h => nomatch h
  recs := fun _ _ h => nomatch h
  modelKeysAux := modelKeysOnlyAux_empty
  modelKeysNoAdv := fun _ => rfl
  modelKeysFromAdvice := modelKeysFromAdviceStore_empty
  assumedEmpty := rfl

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
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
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
      cases m with
      | indc ind =>
        dsimp only at h
        cases hct : seedCtorsStored rt blake3PureWords trie blockAddr base ind.ctors with
        | false => rw [hct] at h; exact nomatch h
        | true =>
          rw [hct] at h
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            rw [Nat.add_zero]
            rw [hfind] at hs
            exact ⟨Option.isSome_iff_exists.mp hs, seedCtorsStored_sound hfind hct⟩
          | succ j =>
            simp only [List.getElem?_cons_succ] at hget
            have ih := seedMutsStored_sound hfind (Nat.succ base) h j m' hget
            have heq : Nat.succ base + j = base + Nat.succ j := by omega
            rw [heq] at ih
            exact ih
      | defn _ | recr _ =>
        dsimp only at h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rw [Nat.add_zero]
          rw [hfind] at hs
          exact ⟨Option.isSome_iff_exists.mp hs, trivial⟩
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
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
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

/-! ## Section 3B: Byte-Tied Kept-In Provenance (`§3.2` / `A2 N1`) & Claim-Bytes Frontier (`A2 N5`) -/

/-- Concrete BLAKE3 collision witness against byte string `raw`: a distinct byte string `raw'`
whose pure BLAKE3-256 digest equals `blake3PureWords raw`. -/
def Blake3CollisionAt (raw : ByteList) : Prop :=
  ∃ raw' : ByteList, raw' ≠ raw ∧ blake3PureWords raw' = blake3PureWords raw

/-- `ci` is one of the 19 pinned kernel basis constants (`Nat`, `Eq`, `PUnit`, `Empty`, `False`, `Quot`). -/
def PinnedBasis (ci : ConstantInfo .anon) : Prop :=
  ∃ kind : BasisKind, ci ∈ kind.declsA

theorem pinnedBasis_reserved {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    reservedBasisNames.contains ci.name = true := by
  obtain ⟨kind, hmem⟩ := h
  have hall : ∀ k : BasisKind,
      (k.declsA (md := .anon)).all (fun (c : ConstantInfo .anon) => reservedBasisNames.contains c.name) = true := by
    intro k; cases k <;> decide
  exact List.all_eq_true.mp (hall kind) ci hmem

/-- Exact kernel backward-provenance relation linking a constant `ci` stored in the checked
environment back to the input `Declaration .anon` that installed it. -/
def StoredFromDecl (d : Declaration .anon) (ci : ConstantInfo .anon) : Prop :=
  match d with
  | .defnDecl cv val hint =>
    ∃ type' val',
      ci = .defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 val val'
  | .thmDecl cv val =>
    ∃ type' val',
      ci = .thmInfo ⟨cv.name, cv.levelParams, type'⟩ val' ∧
      Rules.Annot 0 cv.type type' ∧
      Rules.Annot 0 val val'
  | .opaqueDecl cv _ =>
    ∃ type',
      ci = .axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ∧
      Rules.Annot 0 cv.type type'
  | .axiomDecl cv =>
    ∃ type',
      ci = .axiomInfo ⟨cv.name, cv.levelParams, type'⟩ ∧
      Rules.Annot 0 cv.type type' ∧
      (cv.name = propextName ∨ cv.name = choiceName)
  | .basisDecl kind => ci ∈ kind.declsA
  | .quotDecl _ _ => ci ∈ BasisKind.quotK.declsA
  | .indDecl block _ =>
    PinnedBasis ci ∨
    ci.name.isAux = true ∨
    (∃ c₀ ∈ block, ci.name = c₀.name ∧
      ((∃ cv caps, ci = .indInfo cv caps) ∨
       (∃ cv nP nF, ci = .ctorInfo cv nP nF) ∨
       (∃ cv mI rP rs, ci = .recInfo cv mI rP rs)))

private theorem basisInstallRun_mem {env env₂ : Env .anon} {cs : List (ConstantInfo .anon)}
    (h : BasisInstallRun env cs env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ci ∈ cs := by
  induction cs generalizing env with
  | nil =>
    cases h
    intro ci hci
    exact Or.inl hci
  | cons c rest ih =>
    obtain ⟨_, hrest⟩ := h
    intro ci hci
    rcases ih hrest ci hci with h1 | h2
    · cases h1 with
      | head => exact Or.inr List.mem_cons_self
      | tail _ htl => exact Or.inl htl
    · exact Or.inr (List.mem_cons_of_mem c h2)

private theorem consSumCtors_mem {nP : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consSumCtors nP cs env).consts →
      ci ∈ env.consts ∨ ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, _, h => Or.inl h
  | c :: rest, env, ci, h => by
    unfold consSumCtors at h
    rcases consSumCtors_mem h with h1 | ⟨c', hc', heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨c, List.mem_cons_self, rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', heq⟩

private theorem checkNativeTable_mem {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)}
    {env env₂ : Env .anon}
    (h : checkNativeTable (m := CheckM .anon) p ctorsA sortss env = .ok env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ci.name.isAux = true := by
  unfold checkNativeTable at h
  cases ctorsA with
  | nil =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hci; exact Or.inl hci
  | cons _ restC =>
    cases restC with
    | cons _ _ =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h; intro _ hci; exact Or.inl hci
    | nil =>
      cases sortss with
      | nil =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; intro _ hci; exact Or.inl hci
      | cons _ restS =>
        cases restS with
        | cons _ _ =>
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h; intro _ hci; exact Or.inl hci
        | nil =>
          dsimp only at h
          split at h
          · obtain ⟨_, _, _, _, _, rfl⟩ := checkStructProjTable_inv h
            intro ci hci
            cases hci with
            | head => exact Or.inr rfl
            | tail _ htl => exact Or.inl htl
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            subst h; intro _ hci; exact Or.inl hci

private theorem sumSplit_mem :
    ∀ {rest : List (ConstantInfo .anon)}
      {cs : List (ConstantVal .anon × Nat × Nat)}
      {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)},
      sumSplit rest = some (cs, cvR, mI, rP, rules) →
      (∀ c ∈ cs, ∃ c₀ ∈ rest, c₀.name = c.1.name) ∧
      (∃ c₀ ∈ rest, c₀.name = cvR.name)
  | [], _, _, _, _, _, h => nomatch h
  | .recInfo _ _ _ _ :: [], _, _, _, _, _, h => by
    unfold sumSplit at h
    cases h
    exact ⟨(fun _ hc => nomatch hc), ⟨_, List.mem_cons_self, rfl⟩⟩
  | .recInfo _ _ _ _ :: _ :: _, _, _, _, _, _, h => nomatch h
  | .ctorInfo cvC nP nF :: rest, cs, cvR, mI, rP, rules, h => by
    unfold sumSplit at h
    cases hsub : sumSplit rest with
    | none => rw [hsub] at h; exact nomatch h
    | some q =>
      rw [hsub] at h
      rcases q with ⟨qCs, qCv, qMi, qRp, qRs⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hcs, hrec⟩ := sumSplit_mem hsub
      refine ⟨fun c hc => ?_, ?_⟩
      · cases hc with
        | head => exact ⟨.ctorInfo cvC nP nF, List.mem_cons_self, rfl⟩
        | tail _ htl =>
          obtain ⟨c₀, hm0, hn0⟩ := hcs c htl
          exact ⟨c₀, List.mem_cons_of_mem _ hm0, hn0⟩
      · obtain ⟨c₀, hm0, hn0⟩ := hrec
        exact ⟨c₀, List.mem_cons_of_mem _ hm0, hn0⟩
  | .axiomInfo _ :: _, _, _, _, _, _, h => nomatch h
  | .defnInfo _ _ _ :: _, _, _, _, _, _, h => nomatch h
  | .thmInfo _ _ :: _, _, _, _, _, _, h => nomatch h
  | .indInfo _ _ :: _, _, _, _, _, _, h => nomatch h
  | .projInfo _ :: _, _, _, _, _, _, h => nomatch h

private theorem nativeParts?_mem {nP : Nat} {block : List (ConstantInfo .anon)}
    {p₀ : NativeParts .anon} (h : nativeParts? nP block = some p₀) :
    (∃ c₀ ∈ block, c₀.name = p₀.cvT.name) ∧
    (∀ c ∈ p₀.ctors, ∃ c₀ ∈ block, c₀.name = c.1.name) ∧
    (∃ c₀ ∈ block, c₀.name = p₀.cvR.name) := by
  unfold nativeParts? at h
  cases hsh : nativeShape? nP block with
  | none => rw [hsh] at h; exact nomatch h
  | some sh =>
    rw [hsh] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    unfold nativeShape? at hsh
    cases block with
    | nil => exact nomatch hsh
    | cons hd rest =>
      cases hd with
      | indInfo cvT caps =>
        dsimp only at hsh
        cases hsp : sumSplit rest with
        | none => rw [hsp] at hsh; exact nomatch hsh
        | some q =>
          obtain ⟨cs, cvR, mI, rP, rules⟩ := q
          rw [hsp] at hsh; dsimp only at hsh
          cases hcnt : nativeCounts? nP cvT cs mI rP with
          | none => rw [hcnt] at hsh; exact nomatch hsh
          | some _ =>
            rw [hcnt] at hsh; dsimp only at hsh
            split at hsh
            · obtain ⟨hcs, hrec⟩ := sumSplit_mem hsp
              split at hsh <;> (
                cases hsh
                refine ⟨⟨.indInfo cvT caps, List.mem_cons_self, rfl⟩, ?_, ?_⟩
                · intro c hc
                  obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc
                  obtain ⟨c₀, hm0, hn0⟩ := hcs c1 hc1
                  exact ⟨c₀, List.mem_cons_of_mem _ hm0, hn0⟩
                · obtain ⟨c₀, hm0, hn0⟩ := hrec
                  exact ⟨c₀, List.mem_cons_of_mem _ hm0, hn0⟩)
            · exact nomatch hsh
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch hsh

private theorem indMembersRunJ_mem {J : Judgements .anon} {bNames : List (Key .anon)}
    {caps : IndCaps .anon} :
    ∀ {env env₂ : Env .anon} {ms : List (ConstantInfo .anon)},
      IndMembersRunJ J bNames caps env ms env₂ →
      ∀ ci ∈ env₂.consts,
        ci ∈ env.consts ∨
        (∃ c₀ ∈ ms, ci.name = c₀.name ∧
          ((∃ cv cp, ci = .indInfo cv cp) ∨ (∃ cv nP nF, ci = .ctorInfo cv nP nF)))
  | _, _, [], h, ci, hci => by cases h; exact Or.inl hci
  | _, _, m :: _, h, ci, hci => by
    obtain ⟨cvA, ⟨_, _, hcvA, _, _⟩, hstep⟩ := h
    cases m with
    | indInfo cvM _ =>
      rcases indMembersRunJ_mem hstep ci hci with h1 | ⟨c₀, hm0, hn0, hk0⟩
      · cases h1 with
        | head =>
          exact Or.inr ⟨.indInfo cvM _, List.mem_cons_self, by rw [hcvA]; rfl, Or.inl ⟨cvA, caps, rfl⟩⟩
        | tail _ htl => exact Or.inl htl
      · exact Or.inr ⟨c₀, List.mem_cons_of_mem _ hm0, hn0, hk0⟩
    | ctorInfo cvM nP nF =>
      rcases indMembersRunJ_mem hstep ci hci with h1 | ⟨c₀, hm0, hn0, hk0⟩
      · cases h1 with
        | head =>
          exact Or.inr ⟨.ctorInfo cvM nP nF, List.mem_cons_self, by rw [hcvA]; rfl, Or.inr ⟨cvA, nP, nF, rfl⟩⟩
        | tail _ htl => exact Or.inl htl
      · exact Or.inr ⟨c₀, List.mem_cons_of_mem _ hm0, hn0, hk0⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact False.elim hstep

private theorem provisionRecsRunJ_mem {J : Judgements .anon} {bNames : List (Key .anon)} :
    ∀ {envAcc envSelf : Env .anon} {recs : List (ConstantInfo .anon)}
      {checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      ProvisionRecsRunJ J bNames envAcc recs envSelf checked →
      ∀ p ∈ checked, ∃ c₀ ∈ recs, p.1.name = c₀.name
  | _, _, [], _, h, _, hp => by rw [h.2] at hp; exact nomatch hp
  | _, _, r :: _, _, h, p, hp => by
    obtain ⟨_, _, _, _, _, _, ⟨_, _, hcvA, _, _⟩, hrest, hchk⟩ := h
    rw [hchk] at hp
    cases hp with
    | head => exact ⟨r, List.mem_cons_self, by rw [hcvA]; rfl⟩
    | tail _ htl =>
      obtain ⟨c₀, hm0, hn0⟩ := provisionRecsRunJ_mem hrest p htl
      exact ⟨c₀, List.mem_cons_of_mem r hm0, hn0⟩

private theorem indRecsFoldRunJ_mem {J : Judgements .anon} {bNames : List (Key .anon)}
    {envBase envSelf : Env .anon} :
    ∀ {acc out : Env .anon}
      {checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      IndRecsFoldRunJ J bNames envBase envSelf acc checked out →
      ∀ ci ∈ out.consts,
        ci ∈ acc.consts ∨
        (∃ p ∈ checked, ∃ rules', ci = .recInfo p.1 p.2.1 p.2.2.1 rules')
  | _, _, [], h, ci, hci => by cases h; exact Or.inl hci
  | _, _, p :: _, h, ci, hci => by
    obtain ⟨rules', _, hrest⟩ := h
    rcases indRecsFoldRunJ_mem hrest ci hci with h1 | ⟨p', hp', rs', heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨p, List.mem_cons_self, rules', rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨p', List.mem_cons_of_mem p hp', rs', heq⟩

private theorem stdAxiomOk_name_cases {env : Env .anon} {cvA : ConstantVal .anon}
    (h : stdAxiomOk env cvA = true) :
    cvA.name = propextName ∨ cvA.name = choiceName := by
  unfold stdAxiomOk at h
  by_cases h1 : cvA.name = propextName
  · exact Or.inl h1
  · rw [ite_eq_right h1] at h
    by_cases h2 : cvA.name = choiceName
    · exact Or.inr h2
    · rw [ite_eq_right h2] at h; exact nomatch h

private theorem declRunJ_keptIn {env env₂ : Env .anon} {d : Declaration .anon}
    (hrun : DeclRunJ Model.rulesJ
      (fun b nP e₂ =>
        (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ Model.rulesJ env p₀ e₂) ∨
        DeclIndRunJ Model.rulesJ env b e₂)
      env d env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ StoredFromDecl d ci := by
  cases d with
  | defnDecl _ _ _ =>
    obtain ⟨type', val', hcv, hvf, rfl, _, _⟩ := hrun
    intro ci hci
    cases hci with
    | head => exact Or.inr ⟨type', val', rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
    | tail _ htl => exact Or.inl htl
  | thmDecl _ _ =>
    obtain ⟨type', val', hcv, _, hvf, rfl⟩ := hrun
    intro ci hci
    cases hci with
    | head => exact Or.inr ⟨type', val', rfl, hcv.2.2.2.2.2.2.1, hvf.2.2.1⟩
    | tail _ htl => exact Or.inl htl
  | opaqueDecl _ _ =>
    obtain ⟨type', _, hcv, _, rfl⟩ := hrun
    intro ci hci
    cases hci with
    | head => exact Or.inr ⟨type', rfl, hcv.2.2.2.2.2.2.1⟩
    | tail _ htl => exact Or.inl htl
  | axiomDecl _ =>
    rcases hrun with ⟨_, rfl⟩ | ⟨type', hcv, hstd⟩
    · intro _ hci; exact Or.inl hci
    · rcases hstd with ⟨hok, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · intro ci hci
        cases hci with
        | head =>
          have hname := stdAxiomOk_name_cases hok
          exact Or.inr ⟨type', rfl, hcv.2.2.2.2.2.2.1, hname⟩
        | tail _ htl => exact Or.inl htl
      · intro _ hci; exact Or.inl hci
  | basisDecl _ =>
    exact basisInstallRun_mem hrun.2
  | quotDecl k _ =>
    cases k with
    | type => exact basisInstallRun_mem hrun.2
    | ctor | lift | ind | sound =>
      cases hrun; intro _ hci; exact Or.inl hci
  | indDecl block nP =>
    dsimp only [DeclRunJ] at hrun
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at hrun
      intro ci hci
      rcases basisInstallRun_mem hrun.2 ci hci with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨kind, h2⟩)
    | none =>
      rw [hpin] at hrun
      rcases hrun with ⟨p₀, hnat, hN⟩ | hM
      · obtain ⟨hmemT, hmemCs, hmemR⟩ := nativeParts?_mem hnat
        obtain ⟨_, _, env₁, cvTa, _, p, ctorsA, _, _, cvRa, _, _, _, _,
          hSumInd, hpEq, hSumCtors, _, _, _, _, _, _, hNatRec, hTab, _⟩ := hN
        obtain ⟨cvTa₀, _, _, cvS, hcvT0, hcvTa, _, hForm, hp1Eq, rfl⟩ := hSumInd
        subst hp1Eq; subst hpEq
        intro ci hci
        rcases checkNativeTable_mem hTab ci hci with h1 | hAux
        · cases h1 with
          | head =>
            obtain ⟨cvRg, _, hRecRun, hRecStored⟩ := hNatRec
            have hcvRaName : cvRa.name = p₀.cvR.name := by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hcvRgEq⟩ := hRecRun
              have hcvRgName : cvRg.name = p₀.cvR.name := by rw [hcvRgEq]; rfl
              rcases hRecStored with ⟨rfl, _⟩ | ⟨_, _, hRa, _⟩
              · exact hcvRgName
              · rw [hRa]; rfl
            obtain ⟨c₀, hm0, hn0⟩ := hmemR
            exact Or.inr (Or.inr (Or.inr ⟨c₀, hm0, hcvRaName.trans hn0.symm, Or.inr (Or.inr ⟨_, _, _, _, rfl⟩)⟩))
          | tail _ hctors =>
            rcases consSumCtors_mem hctors with h2 | ⟨cA, hcA, rfl⟩
            · cases h2 with
              | head =>
                have hcvT0Name : cvTa₀.name = p₀.cvT.name := by
                  obtain ⟨_, _, hEq⟩ := hcvT0; rw [hEq]
                have hcvTaName : cvTa.name = p₀.cvT.name := by
                  rcases hcvTa with rfl | ⟨_, _, _, hEq⟩
                  · exact hcvT0Name
                  · rw [hEq]
                have hcvSName : cvS.name = p₀.cvT.name := by
                  rcases hForm with rfl | ⟨rfl, _, _⟩
                  · exact hcvTaName
                  · exact hcvT0Name
                obtain ⟨c₀, hm0, hn0⟩ := hmemT
                exact Or.inr (Or.inr (Or.inr ⟨c₀, hm0, hcvSName.trans hn0.symm, Or.inl ⟨_, _, rfl⟩⟩))
              | tail _ htl => exact Or.inl htl
            · obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hcA
              have hjSome : ctorsA[j]? = some cA := by rw [List.getElem?_eq_getElem hjLt, hjEq]
              have hlen : p₀.ctors.length = ctorsA.length := hSumCtors.1.symm
              have hjLtCs : j < p₀.ctors.length := by rw [hlen]; exact hjLt
              have hcsSome : p₀.ctors[j]? = some p₀.ctors[j] := List.getElem?_eq_getElem hjLtCs
              obtain ⟨_, _, _, hCtorRun⟩ := hSumCtors.2.2 j p₀.ctors[j] cA hcsSome hjSome
              obtain ⟨cvCa₀, hcvC0, hcvCa⟩ := hCtorRun.1
              have hName0 : cvCa₀.name = p₀.ctors[j].1.name := by
                obtain ⟨_, _, hEq⟩ := hcvC0; rw [hEq]
              have hNameA : cA.1.name = p₀.ctors[j].1.name := by
                rcases hcvCa with rfl | ⟨_, _, _, hEq⟩
                · exact hName0
                · rw [hEq]
              obtain ⟨c₀, hm0, hn0⟩ := hmemCs p₀.ctors[j] (List.getElem_mem hjLtCs)
              exact Or.inr (Or.inr (Or.inr ⟨c₀, hm0, hNameA.trans hn0.symm, Or.inr (Or.inl ⟨_, _, _, rfl⟩)⟩))
        · exact Or.inr (Or.inr (Or.inl hAux))
      · unfold DeclIndRunJ at hM
        dsimp only at hM
        obtain ⟨_, envMid, hMems, hRecs⟩ := hM
        intro ci hci
        have hMid : ci ∈ envMid.consts ∨ StoredFromDecl (.indDecl block nP) ci := by
          rcases hRecs with ⟨_, rfl⟩ | ⟨_, _, _, checked, hProv, hFold⟩
          · exact Or.inl hci
          · rcases indRecsFoldRunJ_mem hFold ci hci with h1 | ⟨p, hp, _, rfl⟩
            · exact Or.inl h1
            · obtain ⟨c₀, hm0, hn0⟩ := provisionRecsRunJ_mem hProv p hp
              exact Or.inr (Or.inr (Or.inr ⟨c₀, (List.mem_filter.mp hm0).1, hn0, Or.inr (Or.inr ⟨_, _, _, _, rfl⟩)⟩))
        rcases hMid with h1 | h2
        · rcases indMembersRunJ_mem hMems ci h1 with hOld | ⟨c₀, hm0, hn0, hk0⟩
          · exact Or.inl hOld
          · rcases hk0 with hInd | hCtor
            · exact Or.inr (Or.inr (Or.inr ⟨c₀, (List.mem_filter.mp hm0).1, hn0, Or.inl hInd⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨c₀, (List.mem_filter.mp hm0).1, hn0, Or.inr (Or.inl hCtor)⟩))
        · exact Or.inr h2

private theorem checkDeclsTrieFinalLoop_keptIn {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon} :
    ∀ {ds : List (Declaration .anon)} {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelT V .verified env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ∀ ci ∈ env'.consts, ci ∈ env.consts ∨ ∃ d ∈ ds, StoredFromDecl d ci
  | [], _, _, _, _, env, env', _, _, _, _, _, _, _, h, _, hci => by
    have heEq : env = env' := congrArg (fun p => p.2.2) (SilentM.ok.inj h)
    subst heEq
    exact Or.inl hci
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, h, ci, hci => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      have ⟨⟨mp, _⟩, _⟩ := h0
      obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
        checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnlaLim0 hcaps mp.base2.wf hrc
          mp.toEnvFacts.nat_op_guard hprim hd
      obtain ⟨_, _, _, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelT hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      rcases checkDeclsTrieFinalLoop_keptIn hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 h ci hci with
        hIn1 | ⟨d', hd', hSt'⟩
      · rcases hstep with rfl | hrun
        · exact Or.inl hIn1
        · rcases declRunJ_keptIn hrun ci hIn1 with hIn0 | hSt
          · exact Or.inl hIn0
          · exact Or.inr ⟨d, List.mem_cons_self, hSt⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', hSt'⟩

private theorem checkDeclsTrieFinalFromWithFinal_keptIn (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env₀ env : Env .anon} {plannedNew : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {ctx : FinalEnv .anon}
    (hrc0 : RecCtorsResolved env₀)
    (h0 : EnvModelT V .verified env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx, env)) :
    ∀ ci ∈ env.consts, ci ∈ env₀.consts ∨ ∃ d ∈ ds, StoredFromDecl d ci := by
  unfold checkDeclsTrieFinalFromWithFinal at h
  dsimp only at h
  by_cases hrcOk :
      addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnv (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length,
        env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨ctx1, limit1, env1⟩ := st
    simp only [hl] at h
    split at h
    · rename_i hlim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hlimEq : limit1 = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlim
      have hinv := mkFinalTrieFrom_inv env₀ plannedNew
      have hag0 := mkFinalTrieFrom_agree env₀ plannedNew
      have hcaps0 := FinalCapsMatch.mkFinalEnv hag0
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      exact checkDeclsTrieFinalLoop_keptIn (V := V) hinv hag0 hnlaEnd hcaps0
        hrc0 (PrimEnableValid.none env₀) h0 hl
    · exact nomatch h

/-- **Kernel backward provenance (`§3.2`):** every constant `ci ∈ env.consts` installed by an
accepted `runCertifiedKernelTrie pre ev ds = some (ctx, env)` comes from `StoredFromDecl d ci`
for some declaration `d ∈ ds`. -/
theorem runCertifiedKernelTrie_keptIn (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    ∀ ci ∈ env.consts, ∃ d ∈ ds, StoredFromDecl d ci := by
  unfold runCertifiedKernelTrie at h
  cases hp : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hp] at h; exact nomatch h
  | some planned =>
    rw [hp] at h; dsimp only at h
    cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => rw [hc] at h; exact nomatch h
    | ok _ =>
      rw [hc] at h; cases h
      intro ci hci
      rcases checkDeclsTrieFinalFromWithFinal_keptIn V RecCtorsResolved.empty EnvModelT.empty hc ci hci with
        hEmpty | hFound
      · exact nomatch hEmpty
      · exact hFound

/-! ### Builder Backward Provenance (`buildDeclsFromLoaded_decl_source`) -/

/-- Concrete provenance of a `.muts` block projection image `serWProjConstant v idx optCidx blk`:
`blk` is a `.muts ms` block loaded in `st.consts` (or `st.recsByMajor`), and `(v, idx, optCidx)`
identifies an actual member `ms[idx]?` (or constructor `ct ∈ ind.ctors`) of that block. -/
def LoadedBlockProjOrigin (st : LoadedEnv) (v idx : Nat) (optCidx : Option Nat) (blk : DigestWords) : Prop :=
  ∃ (blkLC : LoadedConst) (ms : List WMutConst),
    (constTrieLookup st.consts blk = some blkLC ∨
     ∃ k, blkLC ∈ recsTrieLookup st.recsByMajor k ∧ blkLC.addr = blk) ∧
    blkLC.c.info = .muts ms ∧
    ((v = 4 ∧ ∃ (ind : WInd) (ct : WCtor), ms[idx]? = some (.indc ind) ∧ ct ∈ ind.ctors ∧ optCidx = some ct.cidx) ∨
     (v = 5 ∧ (∃ r, ms[idx]? = some (.recr r)) ∧ optCidx = none) ∨
     (v = 6 ∧ (∃ ind, ms[idx]? = some (.indc ind)) ∧ optCidx = none) ∨
     (v = 7 ∧ (∃ wd, ms[idx]? = some (.defn wd)) ∧ optCidx = none))

/-- Exact provenance of every `ConstantInfo` member placed inside an `.indDecl block _` built
by `convertMutsIndBlock rt blake3PureWords st`. -/
def IndBlockMemberOrigin (rt : WRoleTable) (st : LoadedEnv) (c₀ : ConstantInfo .anon) : Prop :=
  c₀.name.isAux = true ∨
  reservedBasisNames.contains c₀.name = true ∨
  (∃ v idx optCidx blk, (v = 4 ∨ v = 5 ∨ v = 6) ∧
    LoadedBlockProjOrigin st v idx optCidx blk ∧
    (c₀.name = keyOfAddr rt (blake3PureWords (serWProjConstant v idx optCidx blk)) ∨
     c₀.name = keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant v idx optCidx blk)))) ∨
  (∃ recAddr recLC r, constTrieLookup st.consts recAddr = some recLC ∧
    recLC.c.info = .recr r ∧
    c₀.name = keyOfAddrWith rt st.modelKeys recAddr) ∨
  (∃ k recLC r, recLC ∈ recsTrieLookup st.recsByMajor k ∧
    recLC.c.info = .recr r ∧
    c₀.name = keyOfAddrWith rt st.modelKeys recLC.addr)

/-- Exact provenance of every `Declaration .anon` emitted by `buildDeclsFromLoaded rt blake3PureWords st`. -/
def DeclFromLoaded (rt : WRoleTable) (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  d = .basisDecl .punitK ∨
  (∃ (srcAddr : DigestWords) (lc : LoadedConst) (d₀ : Declaration .anon) (pre1 : Bool),
    constTrieLookup st.consts srcAddr = some lc ∧
    (match lc.c.info with | .defn _ | .axio _ | .quot _ => True | _ => False) ∧
    wSingletonToDeclPreWith rt st.modelKeys srcAddr lc.c (hintOfTag lc.hintTag) st.blobs = some (d₀, pre1) ∧
    (d = d₀ ∨
      ∃ wd pTgt cv valE valR hint,
        lc.c.info = .defn wd ∧ wProjDefnTarget? lc.c wd = some pTgt ∧
        d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint)) ∨
  (∃ (block : List (ConstantInfo .anon)) (nP : Nat),
    d = .indDecl block nP ∧ ∀ c₀ ∈ block, IndBlockMemberOrigin rt st c₀) ∨
  (∃ (idx : Nat) (blk : DigestWords) (cv : ConstantVal .anon),
    LoadedBlockProjOrigin st 7 idx none blk ∧
    cv.name = keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant 7 idx none blk)) ∧
    ((∃ val hint, d = .defnDecl cv val hint) ∨
     (∃ val, d = .thmDecl cv val) ∨
     (∃ val, d = .opaqueDecl cv val)))

private theorem mem_listAppendConstInfo {xs ys : List (ConstantInfo .anon)} {x : ConstantInfo .anon} :
    x ∈ listAppendConstInfo xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp [listAppendConstInfo]
  | cons hd tl ih => simp only [listAppendConstInfo, List.mem_cons, ih, or_assoc]

private theorem mem_listRevPrependDecl {xs acc : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons hd tl ih =>
    unfold listRevPrependDecl
    rw [ih]
    simp only [List.mem_cons]
    tauto

private theorem mem_listReverseDecl {xs : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [mem_listRevPrependDecl]
  simp

private theorem convertWCtors_origin {rt : WRoleTable} {st : LoadedEnv} {blockAddr : DigestWords}
    {indIdx : Nat} {shareTree : IdxExprTree} {ctx : ConvCtx}
    {blkLC : LoadedConst} {ms : List WMutConst} {ind : WInd}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (hAt : ms[indIdx]? = some (.indc ind)) :
    ∀ {cs : List WCtor} {out : List (ConstantInfo .anon)},
      (∀ ct ∈ cs, ct ∈ ind.ctors) →
      convertWCtors rt blake3PureWords blockAddr indIdx shareTree ctx cs = some out →
      ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀
  | [], _, _, h, _, hm => by unfold convertWCtors at h; cases h; exact nomatch hm
  | ct :: _, _, hSub, h, c₀, hm => by
    unfold convertWCtors at h
    dsimp only at h
    split at h; · exact nomatch h
    split at h
    · rename_i _ hrest
      cases h
      cases hm with
      | head =>
        exact Or.inr (Or.inr (Or.inl ⟨4, indIdx, some ct.cidx, blockAddr, Or.inl rfl,
          ⟨blkLC, ms, Or.inl hBlkLk, hBlkInfo, Or.inl ⟨rfl, ind, ct, hAt, hSub ct List.mem_cons_self, rfl⟩⟩,
          Or.inl rfl⟩))
      | tail _ htl =>
        exact convertWCtors_origin hBlkLk hBlkInfo hAt
          (fun x hx => hSub x (List.mem_cons_of_mem ct hx)) hrest c₀ htl
    · exact nomatch h

private theorem convertWRec_name {recKey : Key .anon} {indLvls : Nat} {ctorKeys : List (Key .anon)}
    {r : WRec} {sharing : List WExpr} {refsTree : IdxDigestTree} {refKeysTree recurKeysTree : IdxKeyTree}
    {rawUnivs : List WUniv} {blobs : BlobTrie} {rInfo : ConstantInfo .anon}
    (h : convertWRec recKey indLvls ctorKeys r sharing refsTree refKeysTree recurKeysTree rawUnivs blobs = some rInfo) :
    rInfo.name = recKey := by
  unfold convertWRec at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases h; rfl

private theorem filterOwnedStandaloneRecs_mem {asm : AddrNatTrie} :
    ∀ {lcs : List LoadedConst} {lc : LoadedConst},
      lc ∈ filterOwnedStandaloneRecs asm lcs → lc ∈ lcs
  | [], _, h => nomatch h
  | hd :: _, _, h => by
    unfold filterOwnedStandaloneRecs at h
    cases hb : addrSetContains asm hd.addr with
    | true => rw [hb] at h; exact List.mem_cons_of_mem hd (filterOwnedStandaloneRecs_mem h)
    | false =>
      rw [hb] at h
      cases h with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem hd (filterOwnedStandaloneRecs_mem htl)

private theorem findFirstCanonicalAssumedRec_mem {asm : AddrNatTrie}
    {indLvls numParams indIndices numCtors : Nat} :
    ∀ {lcs : List LoadedConst} {lc : LoadedConst},
      findFirstCanonicalAssumedRec asm indLvls numParams indIndices numCtors lcs = some lc → lc ∈ lcs
  | [], _, h => nomatch h
  | hd :: _, _, h => by
    unfold findFirstCanonicalAssumedRec at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem hd (findFirstCanonicalAssumedRec_mem h)

private theorem selectStandaloneRecsForInd_mem {asm : AddrNatTrie} {hasBlockRecs : Bool}
    {indLvls numParams indIndices numCtors : Nat} {lcs : List LoadedConst} {lc : LoadedConst}
    (h : lc ∈ selectStandaloneRecsForInd asm hasBlockRecs indLvls numParams indIndices numCtors lcs) :
    lc ∈ lcs := by
  unfold selectStandaloneRecsForInd at h
  dsimp only at h
  cases hasBlockRecs with
  | true => exact filterOwnedStandaloneRecs_mem h
  | false =>
    dsimp only at h
    cases hown : filterOwnedStandaloneRecs asm lcs with
    | cons _ _ =>
      rw [hown] at h; dsimp only at h
      rw [← hown] at h
      exact filterOwnedStandaloneRecs_mem h
    | nil =>
      rw [hown] at h
      cases hfind : findFirstCanonicalAssumedRec asm indLvls numParams indIndices numCtors lcs with
      | none => rw [hfind] at h; exact nomatch h
      | some _ =>
        rw [hfind] at h
        cases h with
        | head => exact findFirstCanonicalAssumedRec_mem hfind
        | tail _ hm => exact nomatch hm

private theorem collectStandaloneRecs_origin {rt : WRoleTable} {st : LoadedEnv}
    {indLvls : Nat} {ctorKeys : List (Key .anon)} {k : DigestWords} :
    ∀ {lcs : List LoadedConst} {out : List (ConstantInfo .anon)},
      (∀ lc ∈ lcs, lc ∈ recsTrieLookup st.recsByMajor k) →
      collectStandaloneRecs rt blake3PureWords st.modelKeys indLvls ctorKeys st.blobs lcs = some out →
      ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀
  | [], _, _, h, _, hm => by unfold collectStandaloneRecs at h; cases h; exact nomatch hm
  | lc :: rest, _, hsub, h, c₀, hm => by
    unfold collectStandaloneRecs at h
    have hsubRest : ∀ lc' ∈ rest, lc' ∈ recsTrieLookup st.recsByMajor k :=
      fun lc' h' => hsub lc' (List.mem_cons_of_mem lc h')
    cases hinfo : lc.c.info with
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      split at h; · exact nomatch h
      rename_i _ hrInfo
      split at h
      · rename_i _ hrest
        cases h
        cases hm with
        | head =>
          exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨k, lc, r, hsub lc List.mem_cons_self, hinfo, convertWRec_name hrInfo⟩)))
        | tail _ htl => exact collectStandaloneRecs_origin hsubRest hrest c₀ htl
      · exact nomatch h
    | muts ms =>
      rw [hinfo] at h; dsimp only at h
      cases ms with
      | nil => dsimp only at h; exact collectStandaloneRecs_origin hsubRest h c₀ hm
      | cons m more =>
        cases more with
        | cons _ _ => cases m <;> exact collectStandaloneRecs_origin hsubRest h c₀ hm
        | nil =>
          cases m with
          | recr r =>
            dsimp only at h
            split at h; · exact nomatch h
            rename_i _ hrInfo
            split at h
            · rename_i _ hrest
              cases h
              cases hm with
              | head =>
                exact Or.inr (Or.inr (Or.inl ⟨5, 0, none, lc.addr, Or.inr (Or.inl rfl),
                  ⟨lc, [.recr r], Or.inr ⟨k, hsub lc List.mem_cons_self, rfl⟩, hinfo,
                    Or.inr (Or.inl ⟨rfl, ⟨r, rfl⟩, rfl⟩)⟩,
                  Or.inr (convertWRec_name hrInfo)⟩))
              | tail _ htl => exact collectStandaloneRecs_origin hsubRest hrest c₀ htl
            · exact nomatch h
          | indc _ | defn _ => exact collectStandaloneRecs_origin hsubRest h c₀ hm
    | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at h
      exact collectStandaloneRecs_origin hsubRest h c₀ hm

private theorem basisRecFallback?_reserved {k : Key .anon} {ci : ConstantInfo .anon}
    (h : basisRecFallback? k = some ci) : reservedBasisNames.contains ci.name = true := by
  unfold basisRecFallback? at h
  cases k with
  | id _ | aux _ _ => exact nomatch h
  | role r =>
    cases r <;> (cases h <;> decide)

private theorem synthRecFromParts_aux {cvT : ConstantVal .anon} {tty : Ix.Kernel.Expr .anon}
    {numParams indIndices : Nat} {cs : List (ConstantVal .anon × Nat)}
    {out : List (ConstantInfo .anon)}
    (h : synthRecFromParts cvT tty numParams indIndices cs = some out) :
    ∀ c₀ ∈ out, c₀.name.isAux = true := by
  unfold synthRecFromParts at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases h
  intro c₀ hm
  cases hm with
  | head => rfl
  | tail _ htl => exact nomatch htl

private theorem synthRecIfMissingFallback_aux {trie : FinalTrie .anon} {cvT : ConstantVal .anon}
    {cs : List (ConstantVal .anon × Nat)} {numParams indIndices : Nat}
    {out : List (ConstantInfo .anon)}
    (h : synthRecIfMissingFallback trie cvT cs numParams indIndices = some out) :
    ∀ c₀ ∈ out, c₀.name.isAux = true := by
  unfold synthRecIfMissingFallback at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h
  · rename_i hsp
    cases h; exact synthRecFromParts_aux hsp
  · split at h; · exact nomatch h
    exact synthRecFromParts_aux h

private theorem synthRecIfMissing_origin {rt : WRoleTable} {st : LoadedEnv}
    {trieOpt : Option (FinalTrie .anon)} {indInfos ctorInfos : List (ConstantInfo .anon)}
    {numParams indIndices : Nat} {out : List (ConstantInfo .anon)}
    (h : synthRecIfMissing trieOpt indInfos ctorInfos numParams indIndices = some out) :
    ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀ := by
  unfold synthRecIfMissing at h
  cases indInfos with
  | nil => exact nomatch h
  | cons firstCi moreInds =>
    cases moreInds with
    | cons _ _ => exact nomatch h
    | nil =>
      cases firstCi with
      | indInfo cvT _ =>
        dsimp only at h
        cases hfb : basisRecFallback? cvT.name with
        | some _ =>
          rw [hfb] at h; cases h
          intro c₀ hm
          cases hm with
          | head => exact Or.inr (Or.inl (basisRecFallback?_reserved hfb))
          | tail _ htl => exact nomatch htl
        | none =>
          rw [hfb] at h; dsimp only at h
          cases hl : hasLetFO cvT.type with
          | true =>
            rw [hl] at h; dsimp only at h
            cases trieOpt with
            | none => exact nomatch h
            | some _ => intro c₀ hm; exact Or.inl (synthRecIfMissingFallback_aux h c₀ hm)
          | false =>
            rw [hl] at h; dsimp only at h
            cases hfast : synthRecFromParts cvT cvT.type numParams indIndices (extractCtorList ctorInfos) with
            | some _ =>
              rw [hfast] at h; cases h
              intro c₀ hm; exact Or.inl (synthRecFromParts_aux hfast c₀ hm)
            | none =>
              rw [hfast] at h; dsimp only at h
              cases trieOpt with
              | none => exact nomatch h
              | some _ => intro c₀ hm; exact Or.inl (synthRecIfMissingFallback_aux h c₀ hm)
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        exact nomatch h

private theorem convertModelRecBlock_origin {rt : WRoleTable} {st : LoadedEnv}
    {recBlock : DigestWords} {indLvls : Nat} {fallbackCtors : List (Key .anon)}
    {out : List (ConstantInfo .anon)}
    (h : convertModelRecBlock rt blake3PureWords st recBlock indLvls fallbackCtors = some out) :
    ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀ := by
  unfold convertModelRecBlock at h
  cases hlk : constTrieLookup st.consts recBlock with
  | none => rw [hlk] at h; exact nomatch h
  | some recLC =>
    rw [hlk] at h; dsimp only at h
    cases hinfo : recLC.c.info with
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rename_i _ hrInfo
      cases h
      intro c₀ hm
      cases hm with
      | head =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨recBlock, recLC, r, hlk, hinfo, convertWRec_name hrInfo⟩)))
      | tail _ htl => exact nomatch htl
    | muts rms =>
      rw [hinfo] at h; dsimp only at h
      set rRefsTree := buildIdxDigestTree recLC.c.refs
      set rRefKeysTree := buildRefKeysTreeWith rt st.modelKeys recLC.c.refs
      set rRecurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords recBlock 0 rms)
      generalize hrms : rms = rms' at h
      have hShift0 : ∀ k x, rms'[k]? = some x → rms[0 + k]? = some x :=
        fun k x hx => by rw [← hrms] at hx; simpa using hx
      clear hrms
      generalize (0 : Nat) = j at h hShift0
      revert h; revert hShift0; revert out; revert j
      induction rms' with
      | nil =>
        intro _ _ _ h
        unfold convertModelRecBlock.go at h
        cases h; intro _ hm; exact nomatch hm
      | cons m rest ih =>
        intro j _ hShift h
        have hShiftNext : ∀ k x, rest[k]? = some x → rms[Nat.succ j + k]? = some x := fun k x hx => by
          have := hShift (k + 1) x hx
          rwa [show j + (k + 1) = Nat.succ j + k by omega] at this
        unfold convertModelRecBlock.go at h
        cases m with
        | recr r =>
          dsimp only at h
          split at h; · exact nomatch h
          split at h
          · rename_i _ _ hrInfo hrest
            cases h
            have hAt : rms[j]? = some (.recr r) := hShift 0 (.recr r) rfl
            intro c₀ hm
            cases hm with
            | head =>
              exact Or.inr (Or.inr (Or.inl ⟨5, j, none, recBlock, Or.inr (Or.inl rfl),
                ⟨recLC, rms, Or.inl hlk, hinfo, Or.inr (Or.inl ⟨rfl, ⟨r, hAt⟩, rfl⟩)⟩,
                Or.inr (convertWRec_name hrInfo)⟩))
            | tail _ htl => exact ih (Nat.succ j) hShiftNext hrest c₀ htl
          · exact nomatch h
        | indc _ | defn _ => exact nomatch h
    | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at h; exact nomatch h

private theorem convertMutsIndBlock_origin {rt : WRoleTable} {st : LoadedEnv}
    {trieOpt : Option (FinalTrie .anon)} {blockAddr : DigestWords}
    {blkLC : LoadedConst} {c : WConstant} {ms : List WMutConst} {d : Declaration .anon}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (h : convertMutsIndBlock rt blake3PureWords st trieOpt blockAddr c ms = some d) :
    ∃ block nP, d = .indDecl block nP ∧ ∀ c₀ ∈ block, IndBlockMemberOrigin rt st c₀ := by
  unfold convertMutsIndBlock at h
  dsimp only at h
  set refsTree := buildIdxDigestTree c.refs
  set refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
  set recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
  set univsTree := buildIdxLevelTree (mapWUnivs c.univs)
  set ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs := st.blobs }
  split at h; · exact nomatch h
  rename_i indInfos ctorInfos ctorKeys numParams indIndices indLvls firstIndAddr hInds
  have hIndsOrig : (∀ c₀ ∈ indInfos, IndBlockMemberOrigin rt st c₀) ∧
      (∀ c₀ ∈ ctorInfos, IndBlockMemberOrigin rt st c₀) := by
    clear h
    generalize hms : ms = ms' at hInds
    have hShift0 : ∀ k x, ms'[k]? = some x → ms[Nat.add 0 0 + k]? = some x :=
      fun k x hx => by rw [← hms] at hx; simpa using hx
    clear hms
    rw (occs := .pos [2]) [show (0 : Nat) = Nat.add 0 0 from rfl] at hInds
    generalize (Nat.add 0 0) = idx at hInds hShift0
    revert hInds; revert hShift0; revert firstIndAddr; revert indLvls; revert indIndices
    revert numParams; revert ctorKeys; revert ctorInfos; revert indInfos; revert idx
    induction ms' with
    | nil =>
      intro _ _ _ _ _ _ _ _ _ hInds
      unfold convertMutsIndBlock.collectInds at hInds; cases hInds
      exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    | cons m rest ih =>
      intro idx _ _ _ _ _ _ _ hShift hInds
      have hShiftNext : ∀ k x, rest[k]? = some x → ms[Nat.succ idx + k]? = some x := fun k x hx => by
        have := hShift (k + 1) x hx
        rwa [show idx + (k + 1) = Nat.succ idx + k by omega] at this
      unfold convertMutsIndBlock.collectInds at hInds
      cases m with
      | indc ind =>
        dsimp only at hInds
        split at hInds; · exact nomatch hInds
        split at hInds; · exact nomatch hInds
        rename_i _ hctors
        split at hInds; · exact nomatch hInds
        rename_i _ _ _ _ _ _ _ hrest
        cases hInds
        have hAt : ms[idx]? = some (.indc ind) := hShift 0 (.indc ind) rfl
        obtain ⟨hI, hC⟩ := ih _ _ _ _ _ _ _ _ hShiftNext hrest
        refine ⟨fun c₀ hm => ?_, fun c₀ hm => ?_⟩
        · cases hm with
          | head =>
            exact Or.inr (Or.inr (Or.inl ⟨6, idx, none, blockAddr, Or.inr (Or.inr rfl),
              ⟨blkLC, ms, Or.inl hBlkLk, hBlkInfo, Or.inr (Or.inr (Or.inl ⟨rfl, ⟨ind, hAt⟩, rfl⟩))⟩,
              Or.inl rfl⟩))
          | tail _ htl => exact hI c₀ htl
        · rcases mem_listAppendConstInfo.mp hm with h1 | h2
          · exact convertWCtors_origin hBlkLk hBlkInfo hAt (fun _ hct => hct) hctors c₀ h1
          · exact hC c₀ h2
      | defn _ | recr _ =>
        dsimp only at hInds
        exact ih _ _ _ _ _ _ _ _ hShiftNext hInds
  cases hmod : addrDigestLookup st.modelRecBlocks blockAddr with
  | some recBlock =>
    rw [hmod] at h; dsimp only at h
    cases hmrec : convertModelRecBlock rt blake3PureWords st recBlock indLvls ctorKeys with
    | none => rw [hmrec] at h; exact nomatch h
    | some _ =>
      rw [hmrec] at h; cases h
      refine ⟨_, numParams, rfl, fun c₀ hm => ?_⟩
      rcases mem_listAppendConstInfo.mp hm with h1 | h23
      · exact hIndsOrig.1 c₀ h1
      · rcases mem_listAppendConstInfo.mp h23 with h2 | h3
        · exact hIndsOrig.2 c₀ h2
        · exact convertModelRecBlock_origin hmrec c₀ h3
  | none =>
    rw [hmod] at h; dsimp only at h
    split at h; · exact nomatch h
    rename_i blockRecs hBRecs
    have hBRecsOrig : ∀ c₀ ∈ blockRecs, IndBlockMemberOrigin rt st c₀ := by
      clear h
      generalize hms : ms = ms' at hBRecs
      have hShift0 : ∀ k x, ms'[k]? = some x → ms[0 + k]? = some x :=
        fun k x hx => by rw [← hms] at hx; simpa using hx
      clear hms
      generalize (0 : Nat) = idx at hBRecs hShift0
      revert hBRecs; revert hShift0; revert blockRecs; revert idx
      induction ms' with
      | nil =>
        intro _ _ _ hBRecs
        unfold convertMutsIndBlock.collectBlockRecs at hBRecs; cases hBRecs
        intro _ hm; exact nomatch hm
      | cons m rest ih =>
        intro idx _ hShift hBRecs
        have hShiftNext : ∀ k x, rest[k]? = some x → ms[Nat.succ idx + k]? = some x := fun k x hx => by
          have := hShift (k + 1) x hx
          rwa [show idx + (k + 1) = Nat.succ idx + k by omega] at this
        unfold convertMutsIndBlock.collectBlockRecs at hBRecs
        cases m with
        | recr r =>
          dsimp only at hBRecs
          split at hBRecs
          · rename_i _ _ hrInfo hrest
            cases hBRecs
            have hAt : ms[idx]? = some (.recr r) := hShift 0 (.recr r) rfl
            intro c₀ hm
            cases hm with
            | head =>
              exact Or.inr (Or.inr (Or.inl ⟨5, idx, none, blockAddr, Or.inr (Or.inl rfl),
                ⟨blkLC, ms, Or.inl hBlkLk, hBlkInfo, Or.inr (Or.inl ⟨rfl, ⟨r, hAt⟩, rfl⟩)⟩,
                Or.inl (convertWRec_name hrInfo)⟩))
            | tail _ htl => exact ih _ _ hShiftNext hrest c₀ htl
          · exact nomatch hBRecs
        | indc _ | defn _ =>
          dsimp only at hBRecs
          exact ih _ _ hShiftNext hBRecs
    try dsimp only at h
    split at h; · exact nomatch h
    rename_i extRecs hExtRecs
    have hExtOrig : ∀ c₀ ∈ extRecs, IndBlockMemberOrigin rt st c₀ :=
      collectStandaloneRecs_origin (fun _ hsel => selectStandaloneRecsForInd_mem hsel) hExtRecs
    try dsimp only at h
    cases hall : listAppendConstInfo blockRecs extRecs with
    | nil =>
      rw [hall] at h; dsimp only at h
      cases hsyn : synthRecIfMissing trieOpt indInfos ctorInfos numParams indIndices with
      | none => rw [hsyn] at h; exact nomatch h
      | some _ =>
        rw [hsyn] at h; cases h
        refine ⟨_, numParams, rfl, fun c₀ hm => ?_⟩
        rcases mem_listAppendConstInfo.mp hm with h1 | h23
        · exact hIndsOrig.1 c₀ h1
        · rcases mem_listAppendConstInfo.mp h23 with h2 | h3
          · exact hIndsOrig.2 c₀ h2
          · exact synthRecIfMissing_origin hsyn c₀ h3
    | cons _ _ =>
      rw [hall] at h; cases h
      refine ⟨_, numParams, rfl, fun c₀ hm => ?_⟩
      rcases mem_listAppendConstInfo.mp hm with h1 | h23
      · exact hIndsOrig.1 c₀ h1
      · rcases mem_listAppendConstInfo.mp h23 with h2 | h3
        · exact hIndsOrig.2 c₀ h2
        · rw [← hall] at h3
          rcases mem_listAppendConstInfo.mp h3 with hB | hE
          · exact hBRecsOrig c₀ hB
          · exact hExtOrig c₀ hE

private def MutsDefnDeclShape (rt : WRoleTable) (st : LoadedEnv) (blockAddr : DigestWords)
    (d : Declaration .anon) : Prop :=
  ∃ (idx : Nat) (cv : ConstantVal .anon),
    LoadedBlockProjOrigin st 7 idx none blockAddr ∧
    cv.name = keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant 7 idx none blockAddr)) ∧
    ((∃ val hint, d = .defnDecl cv val hint) ∨
     (∃ val, d = .thmDecl cv val) ∨
     (∃ val, d = .opaqueDecl cv val))

private theorem convertMutsDefnBlock_origin {rt : WRoleTable} {st : LoadedEnv}
    {blockAddr : DigestWords} {blkLC : LoadedConst} {c : WConstant} {ms : List WMutConst}
    {ds : List (Declaration .anon)} {pre : Bool}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (h : convertMutsDefnBlock rt blake3PureWords st blockAddr c ms = some (ds, pre)) :
    ∀ d ∈ ds, MutsDefnDeclShape rt st blockAddr d := by
  unfold convertMutsDefnBlock at h
  dsimp only at h
  set conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTreeWith rt st.modelKeys c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt blake3PureWords blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
  set rctx := mkRootConvCtx conv c.binders false 0 c.sharing
  generalize hms : ms = ms' at h
  have hShift0 : ∀ k x, ms'[k]? = some x → ms[0 + k]? = some x :=
    fun k x hx => by rw [← hms] at hx; simpa using hx
  clear hms
  rw (occs := .pos [2]) [show (0 : Nat) = Nat.add 0 0 from rfl] at h
  generalize (Nat.add 0 0) = rootOff at h
  generalize (0 : Nat) = idx at h hShift0
  revert h; revert hShift0; revert pre; revert ds; revert rootOff; revert idx
  induction ms' with
  | nil =>
    intro _ _ _ _ _ h
    unfold convertMutsDefnBlock.go at h
    cases h; intro _ hm; exact nomatch hm
  | cons m rest ih =>
    intro idx rootOff _ _ hShift h
    have hShiftNext : ∀ k x, rest[k]? = some x → ms[Nat.succ idx + k]? = some x := fun k x hx => by
      have := hShift (k + 1) x hx
      rwa [show idx + (k + 1) = Nat.succ idx + k by omega] at this
    unfold convertMutsDefnBlock.go at h
    cases m with
    | indc _ | recr _ => exact nomatch h
    | defn wd =>
      dsimp only at h
      split at h; · exact nomatch h
      rename_i decl _ hdOpt
      split at h; · exact nomatch h
      rename_i _ _ hrest
      cases h
      have hProj : LoadedBlockProjOrigin st 7 idx none blockAddr :=
        ⟨blkLC, ms, Or.inl hBlkLk, hBlkInfo, Or.inr (Or.inr (Or.inr ⟨rfl, ⟨wd, hShift 0 (.defn wd) rfl⟩, rfl⟩))⟩
      have hdeclShape : MutsDefnDeclShape rt st blockAddr decl := by
        split at hdOpt; · exact nomatch hdOpt
        split at hdOpt; · exact nomatch hdOpt
        cases hdk : wd.kind with
        | defn =>
          rw [hdk] at hdOpt
          cases hds : wd.safety with
          | safe =>
            rw [hds] at hdOpt; cases hdOpt
            exact ⟨idx, _, hProj, rfl, Or.inl ⟨_, _, rfl⟩⟩
          | unsaf | part => rw [hds] at hdOpt; exact nomatch hdOpt
        | thm =>
          rw [hdk] at hdOpt; cases hdOpt
          exact ⟨idx, _, hProj, rfl, Or.inr (Or.inl ⟨_, rfl⟩)⟩
        | opaq =>
          rw [hdk] at hdOpt
          cases hds : wd.safety with
          | unsaf => rw [hds] at hdOpt; exact nomatch hdOpt
          | safe | part =>
            rw [hds] at hdOpt; cases hdOpt
            exact ⟨idx, _, hProj, rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩
      intro d hm
      cases hm with
      | head => exact hdeclShape
      | tail _ htl => exact ih (Nat.succ idx) (Nat.add rootOff 2) hShiftNext hrest d htl

private theorem rewriteMutsDefnDecls_origin {rt : WRoleTable} {st : LoadedEnv}
    {trie : FinalTrie .anon} {blockAddr : DigestWords} {c : WConstant} :
    ∀ (ms : List WMutConst) (ds : List (Declaration .anon)) (pre needPU : Bool),
      (∀ d ∈ ds, MutsDefnDeclShape rt st blockAddr d) →
      ∀ d ∈ (rewriteMutsDefnDecls rt blake3PureWords st trie c ms ds pre needPU).1,
        MutsDefnDeclShape rt st blockAddr d
  | [], _, _, _, hds, d, hm => hds d hm
  | _ :: _, [], _, _, _, _, hm => nomatch hm
  | m :: msRest, d₀ :: dsRest, pre, needPU, hds, d, hm => by
    unfold rewriteMutsDefnDecls at hm
    dsimp only at hm
    have hhd : MutsDefnDeclShape rt st blockAddr d₀ := hds d₀ List.mem_cons_self
    have htl : ∀ x ∈ dsRest, MutsDefnDeclShape rt st blockAddr x :=
      fun x hx => hds x (List.mem_cons_of_mem d₀ hx)
    have hih := rewriteMutsDefnDecls_origin (trie := trie) (c := c) msRest dsRest pre needPU htl
    cases m with
    | indc _ | recr _ =>
      cases hm with
      | head => exact hhd
      | tail _ hrest => exact hih d hrest
    | defn wd =>
      cases d₀ with
      | defnDecl cv valE hint =>
        dsimp only at hm
        cases htry : tryProjRewriteDefn rt blake3PureWords st trie c wd cv valE with
        | none =>
          rw [htry] at hm
          cases hm with
          | head => exact hhd
          | tail _ hrest => exact hih d hrest
        | some valR =>
          rw [htry] at hm
          cases hm with
          | head =>
            obtain ⟨idx, _, hproj, hname, hcases⟩ := hhd
            rcases hcases with ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
            · cases heq; exact ⟨idx, cv, hproj, hname, Or.inl ⟨valR, hint, rfl⟩⟩
            · exact nomatch heq
            · exact nomatch heq
          | tail _ hrest => exact hih d hrest
      | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
        cases hm with
        | head => exact hhd
        | tail _ hrest => exact hih d hrest

/-- **Builder backward provenance (`§3.2`):** every `Declaration .anon` emitted by
`buildDeclsFromLoaded rt blake3PureWords st` satisfies `DeclFromLoaded rt st d`. -/
theorem buildDeclsFromLoaded_decl_source {rt : WRoleTable} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (h : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk)) :
    ∀ d ∈ ds, DeclFromLoaded rt st d := by
  unfold buildDeclsFromLoaded at h
  dsimp only at h
  split at h; · exact nomatch h
  rename_i ds' pre1 hbl
  cases h
  have hrevInv : ∀ d ∈ ([] : List (Declaration .anon)), DeclFromLoaded rt st d :=
    fun _ hm => nomatch hm
  generalize (.empty : AddrNatTrie) = emitted at hbl
  generalize ([] : List (Declaration .anon)) = revDs at hbl hrevInv
  generalize true = pre0 at hbl
  generalize false = pu0 at hbl
  generalize st.order = ord at hbl
  revert hrevInv; revert hbl; revert pu0; revert pre0; revert revDs; revert emitted
  induction ord with
  | nil =>
    intro _ _ _ _ hbl hrevInv
    unfold buildDeclsFromLoaded.buildList at hbl
    cases hbl
    intro d hm
    exact hrevInv d (mem_listReverseDecl.mp hm)
  | cons addr rest ih =>
    intro emitted revDs _ _ hbl hrevInv
    unfold buildDeclsFromLoaded.buildList at hbl
    cases hasm : addrSetContains st.assumedSet addr with
    | true => rw [hasm] at hbl; exact ih _ _ _ _ hbl hrevInv
    | false =>
      rw [hasm] at hbl; dsimp only at hbl
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at hbl; exact nomatch hbl
      | some lc =>
        rw [hlk] at hbl; dsimp only at hbl
        cases hinfo : lc.c.info with
        | defn wd =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hsing : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hsing] at hbl; exact nomatch hbl
          | some res =>
            rw [hsing] at hbl; dsimp only at hbl
            have hOrigD : DeclFromLoaded rt st res.1 :=
              Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing, Or.inl rfl⟩)
            have hCons : ∀ x ∈ res.1 :: revDs, DeclFromLoaded rt st x := by
              intro x hx; cases hx with | head => exact hOrigD | tail _ ht => exact hrevInv x ht
            cases hmod : isModeledProjDefn st lc.c wd with
            | false => rw [hmod] at hbl; exact ih _ _ _ _ hbl hCons
            | true =>
              rw [hmod] at hbl; dsimp only at hbl
              cases hd : res.1 with
              | defnDecl cv valE hint =>
                rw [hd] at hbl; dsimp only at hbl
                split at hbl; · exact nomatch hbl
                split at hbl
                · rename_i valR _
                  have hpTgt : ∃ pTgt, wProjDefnTarget? lc.c wd = some pTgt := by
                    unfold isModeledProjDefn at hmod
                    cases hpt : wProjDefnTarget? lc.c wd with
                    | none => rw [hpt] at hmod; exact nomatch hmod
                    | some pTgt => exact ⟨pTgt, rfl⟩
                  obtain ⟨pTgt, hpt⟩ := hpTgt
                  have hOrigR : DeclFromLoaded rt st (.defnDecl cv valR hint) :=
                    Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing,
                      Or.inr ⟨wd, pTgt, cv, valE, valR, hint, hinfo, hpt, hd, rfl⟩⟩)
                  split at hbl
                  · apply ih _ _ _ _ hbl
                    intro x hx
                    cases hx with
                    | head => exact hOrigR
                    | tail _ ht1 =>
                      cases ht1 with
                      | head => exact Or.inl rfl
                      | tail _ ht2 => exact hrevInv x ht2
                  · apply ih _ _ _ _ hbl
                    intro x hx
                    cases hx with
                    | head => exact hOrigR
                    | tail _ ht => exact hrevInv x ht
                · rw [hd] at hCons; exact ih _ _ _ _ hbl hCons
              | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
                rw [hd] at hbl hCons; exact ih _ _ _ _ hbl hCons
        | axio _ =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hsing : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hsing] at hbl; exact nomatch hbl
          | some res =>
            rw [hsing] at hbl; dsimp only at hbl
            apply ih _ _ _ _ hbl
            intro x hx
            cases hx with
            | head => exact Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing, Or.inl rfl⟩)
            | tail _ ht => exact hrevInv x ht
        | quot _ =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hsing : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hsing] at hbl; exact nomatch hbl
          | some res =>
            rw [hsing] at hbl; dsimp only at hbl
            apply ih _ _ _ _ hbl
            intro x hx
            cases hx with
            | head => exact Or.inr (Or.inl ⟨addr, lc, res.1, res.2, hlk, by rw [hinfo]; trivial, hsing, Or.inl rfl⟩)
            | tail _ ht => exact hrevInv x ht
        | recr _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at hbl; exact ih _ _ _ _ hbl hrevInv
        | muts ms =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hemit : addrSetContains emitted addr with
          | true => rw [hemit] at hbl; exact ih _ _ _ _ hbl hrevInv
          | false =>
            rw [hemit] at hbl; dsimp only at hbl
            cases hindc : mutsHasIndc ms with
            | true =>
              rw [hindc] at hbl; dsimp only at hbl
              split at hbl
              · exact ih _ _ _ _ hbl hrevInv
              · cases h1 : convertMutsIndBlock rt blake3PureWords st none addr lc.c ms with
                | some dInd =>
                  rw [h1] at hbl; dsimp only at hbl
                  obtain ⟨blk, nP, rfl, horig⟩ := convertMutsIndBlock_origin hlk hinfo h1
                  apply ih _ _ _ _ hbl
                  intro x hx
                  cases hx with
                  | head => exact Or.inr (Or.inr (Or.inl ⟨blk, nP, rfl, horig⟩))
                  | tail _ ht => exact hrevInv x ht
                | none =>
                  rw [h1] at hbl; dsimp only at hbl
                  cases hplan : planDeclsFinalLoop false
                      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                      (listReverseDecl revDs) with
                  | none => rw [hplan] at hbl; exact nomatch hbl
                  | some acc =>
                    rw [hplan] at hbl; dsimp only at hbl
                    cases h2 : convertMutsIndBlock rt blake3PureWords st (some acc.trie) addr lc.c ms with
                    | none => rw [h2] at hbl; exact nomatch hbl
                    | some dInd =>
                      rw [h2] at hbl; dsimp only at hbl
                      obtain ⟨blk, nP, rfl, horig⟩ := convertMutsIndBlock_origin hlk hinfo h2
                      apply ih _ _ _ _ hbl
                      intro x hx
                      cases hx with
                      | head => exact Or.inr (Or.inr (Or.inl ⟨blk, nP, rfl, horig⟩))
                      | tail _ ht => exact hrevInv x ht
            | false =>
              rw [hindc] at hbl; dsimp only at hbl
              cases hallR : mutsAllRecr ms with
              | true => rw [hallR] at hbl; exact ih _ _ _ _ hbl hrevInv
              | false =>
                rw [hallR] at hbl; dsimp only at hbl
                cases hdef : convertMutsDefnBlock rt blake3PureWords st addr lc.c ms with
                | none => rw [hdef] at hbl; exact nomatch hbl
                | some res =>
                  rw [hdef] at hbl; dsimp only at hbl
                  have hDefOrig : ∀ x ∈ res.1, MutsDefnDeclShape rt st addr x :=
                    convertMutsDefnBlock_origin hlk hinfo hdef
                  cases hmp : mutsHasModeledProjDefn st lc.c ms with
                  | false =>
                    rw [hmp] at hbl; dsimp only at hbl
                    apply ih _ _ _ _ hbl
                    intro x hx
                    rcases mem_listRevPrependDecl.mp hx with h1 | h2
                    · obtain ⟨idx, cv, hproj, hname, hcs⟩ := hDefOrig x h1
                      exact Or.inr (Or.inr (Or.inr ⟨idx, addr, cv, hproj, hname, hcs⟩))
                    · exact hrevInv x h2
                  | true =>
                    rw [hmp] at hbl; dsimp only at hbl
                    split at hbl; · exact nomatch hbl
                    rename_i acc _
                    have hRwOrig : ∀ x ∈ (rewriteMutsDefnDecls rt blake3PureWords st acc.trie lc.c ms res.1 res.2 false).1,
                        MutsDefnDeclShape rt st addr x :=
                      rewriteMutsDefnDecls_origin ms res.1 res.2 false hDefOrig
                    split at hbl
                    · apply ih _ _ _ _ hbl
                      intro x hx
                      rcases mem_listRevPrependDecl.mp hx with h1 | h2
                      · obtain ⟨idx, cv, hproj, hname, hcs⟩ := hRwOrig x h1
                        exact Or.inr (Or.inr (Or.inr ⟨idx, addr, cv, hproj, hname, hcs⟩))
                      · cases h2 with
                        | head => exact Or.inl rfl
                        | tail _ ht => exact hrevInv x ht
                    · apply ih _ _ _ _ hbl
                      intro x hx
                      rcases mem_listRevPrependDecl.mp hx with h1 | h2
                      · obtain ⟨idx, cv, hproj, hname, hcs⟩ := hRwOrig x h1
                        exact Or.inr (Or.inr (Or.inr ⟨idx, addr, cv, hproj, hname, hcs⟩))
                      · exact hrevInv x h2

/-! ### Master Byte-Tied Kept-In Theorem (`singleton_keptIn_of_origin`) -/

/-- Combined builder + kernel provenance of a constant `ci` stored in an accepted environment `env`. -/
def ConstOriginInLoaded (rt : WRoleTable) (st : LoadedEnv) (ci : ConstantInfo .anon) : Prop :=
  ∃ d : Declaration .anon, DeclFromLoaded rt st d ∧ StoredFromDecl d ci

/-- Exact byte-tied singleton match: `ci` was installed directly from `wSingletonToDeclPreWith`
on `(addr, c)` with `addrModelLookup modelKeys addr = none` (exact `levelParams`, exact kind,
and `Rules.Annot 0 declTy ci.toConstantVal.type`, plus `Rules.Annot 0 declVal ciVal` whenever
not projection-rewritten). -/
def DeclMatchesSingleton (rt : WRoleTable) (modelKeys : AddrModelTrie) (blobs : BlobTrie)
    (addr : DigestWords) (c : WConstant) (ci : ConstantInfo .anon) : Prop :=
  addrModelLookup modelKeys addr = none ∧
  ∃ (hintTag : Nat) (d₀ d : Declaration .anon) (pre1 : Bool),
    wSingletonToDeclPreWith rt modelKeys addr c (hintOfTag hintTag) blobs = some (d₀, pre1) ∧
    (d = d₀ ∨
      ∃ wd pTgt cv valE valR hint,
        c.info = .defn wd ∧ wProjDefnTarget? c wd = some pTgt ∧
        d₀ = .defnDecl cv valE hint ∧ d = .defnDecl cv valR hint) ∧
    StoredFromDecl d ci

theorem serWProjConstant_parse_ne_defn_axio {v idx : Nat} {optCidx : Option Nat}
    {blk : DigestWords} {pc : ParsedWConst}
    (hv : v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7)
    (hp : parseWConstantWithRefs (serWProjConstant v idx optCidx blk) = some pc) :
    (∀ wd, pc.c.info ≠ .defn wd) ∧ (∀ a, pc.c.info ≠ .axio a) := by
  have hvTag : ∀ (rest : ByteList),
      (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 v rest)).ok = true →
      (∀ wd, (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 v rest)).val ≠ .defn wd) ∧
      (∀ a, (parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 v rest)).val ≠ .axio a) := by
    intro rest hok
    rcases hv with rfl | rfl | rfl | rfl
    · have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 4 rest) =
          parseWConstFlag13 wireParseFuel 4 emptyWConstRefs rest := rfl
      rw [hred] at hok ⊢
      unfold parseWConstFlag13 at hok ⊢
      dsimp only at hok ⊢
      cases h1 : (parseTagN0Small rest).ok <;> rw [h1] at hok
      · exact nomatch hok
      · dsimp only at hok ⊢
        cases h2 : (parseTagN0Small (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
        · exact nomatch hok
        · dsimp only at hok ⊢
          cases h3 : (parseAddrWords (parseTagN0Small (parseTagN0Small rest).rest).rest).ok <;> rw [h3] at hok
          · exact nomatch hok
          · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 5 rest) =
          parseWConstFlag13 wireParseFuel 5 emptyWConstRefs rest := rfl
      rw [hred] at hok ⊢
      unfold parseWConstFlag13 at hok ⊢
      dsimp only at hok ⊢
      cases h1 : (parseTagN0Small rest).ok <;> rw [h1] at hok
      · exact nomatch hok
      · dsimp only at hok ⊢
        cases h2 : (parseAddrWords (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
        · exact nomatch hok
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 6 rest) =
          parseWConstFlag13 wireParseFuel 6 emptyWConstRefs rest := rfl
      rw [hred] at hok ⊢
      unfold parseWConstFlag13 at hok ⊢
      dsimp only at hok ⊢
      cases h1 : (parseTagN0Small rest).ok <;> rw [h1] at hok
      · exact nomatch hok
      · dsimp only at hok ⊢
        cases h2 : (parseAddrWords (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
        · exact nomatch hok
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · have hred : parseWConstInfo wireParseFuel emptyWConstRefs (prependTagN4 13 7 rest) =
          parseWConstFlag13 wireParseFuel 7 emptyWConstRefs rest := rfl
      rw [hred] at hok ⊢
      unfold parseWConstFlag13 at hok ⊢
      dsimp only at hok ⊢
      cases h1 : (parseTagN0Small rest).ok <;> rw [h1] at hok
      · exact nomatch hok
      · dsimp only at hok ⊢
        cases h2 : (parseAddrWords (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
        · exact nomatch hok
        · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  unfold parseWConstantWithRefs at hp
  dsimp only at hp
  unfold serWProjConstant at hp
  cases optCidx with
  | none =>
    dsimp only at hp
    split at hp; · exact nomatch hp
    rename_i hok
    have hneq := hvTag _ hok
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp
    · cases hp; exact hneq
    · exact nomatch hp
  | some _ =>
    dsimp only at hp
    split at hp; · exact nomatch hp
    rename_i hok
    have hneq := hvTag _ hok
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp; · exact nomatch hp
    split at hp
    · cases hp; exact hneq
    · exact nomatch hp

private theorem find?_name_eq {env : Env .anon} {k : Key .anon} {ci : ConstantInfo .anon}
    (h : env.find? k = some ci) : ci.name = k := by
  have hs := List.find?_some h
  exact beq_iff_eq.mp hs

theorem wSingletonToDeclPreWith_decl_name {rt : WRoleTable} {mk : AddrModelTrie}
    {srcAddr : DigestWords} {c : WConstant} {hint : ReducibilityHint} {blobs : BlobTrie}
    {d₀ : Declaration .anon} {pre1 : Bool}
    (h : wSingletonToDeclPreWith rt mk srcAddr c hint blobs = some (d₀, pre1)) :
    match d₀ with
    | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
      cv.name = keyOfAddrWith rt mk srcAddr
    | .quotDecl _ _ => True
    | .basisDecl _ | .indDecl _ _ => False := by
  unfold wSingletonToDeclPreWith at h
  dsimp only at h
  have hself : (match addrModelLookup mk srcAddr with
      | some entry => (entry.key, entry.remapLarge, entry.indLvls)
      | none => (keyOfAddr rt srcAddr, false, 0)).1 = keyOfAddrWith rt mk srcAddr := by
    unfold keyOfAddrWith
    cases addrModelLookup mk srcAddr <;> rfl
  cases hinfo : c.info with
  | defn wd =>
    rw [hinfo] at h; dsimp only at h
    cases hk : wd.kind with
    | defn =>
      rw [hk] at h; dsimp only at h
      cases hs : wd.safety with
      | safe =>
        rw [hs] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases h; exact hself
      | unsaf | part => rw [hs] at h; exact nomatch h
    | thm =>
      rw [hk] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases h; exact hself
    | opaq =>
      rw [hk] at h; dsimp only at h
      cases hs : wd.safety with
      | unsaf => rw [hs] at h; exact nomatch h
      | safe | part =>
        rw [hs] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases h; exact hself
  | axio a =>
    rw [hinfo] at h; dsimp only at h
    cases hu : a.isUnsafe with
    | true => rw [hu] at h; exact nomatch h
    | false =>
      rw [hu] at h; dsimp only at h
      split at h; · exact nomatch h
      · cases h; exact hself
      · cases h; exact hself
  | quot _ =>
    rw [hinfo] at h; dsimp only at h
    split at h; · exact nomatch h
    · cases h; trivial
    · cases h; trivial
  | recr _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ | muts _ =>
    rw [hinfo] at h; exact nomatch h

/-- **Master Byte-Tied Kept-In Theorem (`§3.2` / `A2 N1`):**
for ANY singleton `.defn` (`.defn`/`.thm`/`.opaq`) or `.axio` constant `(addr, raw)` with
`blake3PureWords raw = addr` and `parseWConstantWithRefs raw = some pc` that is stored at
`env.find? (keyOfAddr rt addr) = some ci` in a verified environment with `ConstOriginInLoaded`:
EITHER
1. `DeclMatchesSingleton rt st.modelKeys st.blobs addr pc.c ci` (exact byte-tied constant:
   exact kind, `levelParams`, and `Rules.Annot 0 declTy ci.toConstantVal.type`), OR
2. `reservedBasisNames.contains (keyOfAddr rt addr) = true` (one of the 19 pinned basis roles —
   impossible for every `.id _` key and all 89 non-basis roles), OR
3. `Blake3CollisionAt raw` (`∃ raw', raw' ≠ raw ∧ blake3PureWords raw' = blake3PureWords raw`). -/
theorem singleton_keptIn_of_origin {p : VerifyParams} {rAddr addr : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {raw : ByteList} {pc : ParsedWConst}
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hOrig : ConstOriginInLoaded rt st ci)
    (hHash : blake3PureWords raw = addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a)) :
    DeclMatchesSingleton rt st.modelKeys st.blobs addr pc.c ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    Blake3CollisionAt raw := by
  have hciName : ci.name = keyOfAddr rt addr := find?_name_eq hFind
  have hOkAddr : DigestWordsOk addr := hHash ▸ digestWordsOk_blake3PureWords raw
  have hNotAux : ci.name.isAux = false := hciName ▸ keyOfAddr_isAux_false rt addr
  have hProjColl : ∀ (v idx : Nat) (optCidx : Option Nat) (blk : DigestWords),
      (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) →
      (keyOfAddr rt (blake3PureWords (serWProjConstant v idx optCidx blk)) = keyOfAddr rt addr ∨
       keyOfAddrWith rt st.modelKeys (blake3PureWords (serWProjConstant v idx optCidx blk)) = keyOfAddr rt addr) →
      Blake3CollisionAt raw := by
    intro v idx optCidx blk hv hkey
    have hkeyDirect : keyOfAddr rt (blake3PureWords (serWProjConstant v idx optCidx blk)) = keyOfAddr rt addr := by
      rcases hkey with h1 | h2
      · exact h1
      · exact (modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux h2).2
    have hEqAddr : blake3PureWords (serWProjConstant v idx optCidx blk) = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (digestWordsOk_blake3PureWords _) hOkAddr hkeyDirect
    refine ⟨serWProjConstant v idx optCidx blk, ?_, hEqAddr.trans hHash.symm⟩
    intro hRawEq
    have hpProj : parseWConstantWithRefs (serWProjConstant v idx optCidx blk) = some pc :=
      hRawEq ▸ hParse
    obtain ⟨hNoDefn, hNoAxio⟩ := serWProjConstant_parse_ne_defn_axio hv hpProj
    rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
    · exact hNoDefn wd hwd
    · exact hNoAxio a ha
  have hRecColl : ∀ (recAddr : DigestWords) (recC : WConstant) (r : WRec),
      AuthConstStoreEq p.index recAddr recC →
      recC.info = .recr r →
      keyOfAddrWith rt st.modelKeys recAddr = keyOfAddr rt addr →
      Blake3CollisionAt raw := by
    intro recAddr recC r hAuth hRecInfo hkey
    have hkeyDirect := (modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux hkey).2
    obtain ⟨recRaw, recPC, hRead, hRecParse, hRecCEq⟩ := hAuth
    obtain ⟨_, hRecHash⟩ := readAuth_sound hRead
    have hAddrEq : recAddr = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (hRecHash ▸ digestWordsOk_blake3PureWords recRaw) hOkAddr hkeyDirect
    refine ⟨recRaw, ?_, hRecHash.trans (hAddrEq.trans hHash.symm)⟩
    intro hRawEq
    subst hRawEq
    rw [hParse] at hRecParse
    cases hRecParse
    rw [← hRecCEq] at hRecInfo
    rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
    · rw [hwd] at hRecInfo; exact nomatch hRecInfo
    · rw [ha] at hRecInfo; exact nomatch hRecInfo
  obtain ⟨d, hdFrom, hStored⟩ := hOrig
  rcases hdFrom with rfl | ⟨srcAddr, lc, d₀, pre1, hlk, _, hsing, hdEq⟩ | ⟨block, nP, rfl, hBlk⟩ | ⟨idx, blk, cv, _, hcvName, hdMuts⟩
  · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved ⟨.punitK, hStored⟩))
  · have hd0Name := wSingletonToDeclPreWith_decl_name hsing
    have hSelfOrBasis : ci.name = keyOfAddrWith rt st.modelKeys srcAddr ∨ PinnedBasis ci := by
      rcases hdEq with rfl | ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩
      · cases d with
        | defnDecl _ _ _ =>
          obtain ⟨_, _, rfl, _, _⟩ := hStored
          exact Or.inl hd0Name
        | thmDecl _ _ =>
          obtain ⟨_, _, rfl, _, _⟩ := hStored
          exact Or.inl hd0Name
        | opaqueDecl _ _ =>
          obtain ⟨_, rfl, _⟩ := hStored
          exact Or.inl hd0Name
        | axiomDecl _ =>
          obtain ⟨_, rfl, _, _⟩ := hStored
          exact Or.inl hd0Name
        | quotDecl _ _ =>
          exact Or.inr ⟨.quotK, hStored⟩
        | basisDecl _ | indDecl _ _ => exact False.elim hd0Name
      · obtain ⟨_, _, rfl, _, _⟩ := hStored
        exact Or.inl hd0Name
    rcases hSelfOrBasis with hEqKey | hPin
    · rw [hciName] at hEqKey
      obtain ⟨hNoMod, hKeyEq⟩ := modelKeys_keyOfAddrWith_eq_keyOfAddr hInv.modelKeysAux hEqKey.symm
      obtain ⟨srcRaw, srcPC, hSrcRead, hSrcParse, hSrcCEq⟩ := hInv.consts srcAddr lc hlk
      obtain ⟨_, hSrcHash⟩ := readAuth_sound hSrcRead
      have hSrcAddrEq : srcAddr = addr :=
        keyOfAddr_inj_of_authRoleTable hRT (hSrcHash ▸ digestWordsOk_blake3PureWords srcRaw) hOkAddr hKeyEq
      subst hSrcAddrEq
      by_cases hRawEq : srcRaw = raw
      · subst hRawEq
        rw [hParse] at hSrcParse
        cases hSrcParse
        rw [← hSrcCEq] at hsing hdEq
        exact Or.inl ⟨hNoMod, lc.hintTag, d₀, d, pre1, hsing, hdEq, hStored⟩
      · exact Or.inr (Or.inr ⟨srcRaw, hRawEq, hSrcHash.trans hHash.symm⟩)
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
  · rcases hStored with hPin | hAux | ⟨c₀, hc₀Mem, hc₀Name, _⟩
    · exact Or.inr (Or.inl (hciName ▸ pinnedBasis_reserved hPin))
    · rw [hAux] at hNotAux; exact nomatch hNotAux
    · rcases hBlk c₀ hc₀Mem with hAux | hRes | ⟨v, idx, optCidx, blk, hv, _, hkey⟩ | ⟨recAddr, recLC, r, hlk, hRecInfo, hkey⟩ | ⟨k, recLC, r, hm, hRecInfo, hkey⟩
      · rw [← hc₀Name, hNotAux] at hAux; exact nomatch hAux
      · rw [← hc₀Name, hciName] at hRes; exact Or.inr (Or.inl hRes)
      · rw [← hc₀Name, hciName] at hkey
        have hv' : v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by
          rcases hv with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        exact Or.inr (Or.inr (hProjColl v idx optCidx blk hv' (hkey.imp Eq.symm Eq.symm)))
      · rw [← hc₀Name, hciName] at hkey
        exact Or.inr (Or.inr (hRecColl recAddr recLC.c r (hInv.consts recAddr recLC hlk) hRecInfo hkey.symm))
      · rw [← hc₀Name, hciName] at hkey
        exact Or.inr (Or.inr (hRecColl recLC.addr recLC.c r (hInv.recs k recLC hm).1 hRecInfo hkey.symm))
  · have hciCv : ci.name = cv.name := by
      rcases hdMuts with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, _, rfl, _, _⟩ := hStored; rfl
      · obtain ⟨_, rfl, _⟩ := hStored; rfl
    rw [hciName] at hciCv
    exact Or.inr (Or.inr (hProjColl 7 idx none blk (Or.inr (Or.inr (Or.inr rfl)))
      (Or.inr (hcvName.symm.trans hciCv.symm))))

/-- Exact annotation rigidity for constant references (`False`, `Empty`, alias `P`, etc.). -/
theorem rulesAnnot_const_eq {d : Nat} {k : Key .anon} {us : List Level} {e' : Ix.Kernel.Expr .anon}
    (h : Rules.Annot d (.const k us) e') : e' = .const k us := by
  cases h; rfl

/-- When `p.advice = []`, `st.modelKeys = .empty`, so `wSingletonToDeclPreWith` reduces
definitionally to plain `wSingletonToDeclPre`. -/
theorem wSingletonToDeclPreWith_eq_plain_of_empty {rt : WRoleTable} {addr : DigestWords}
    {c : WConstant} {hint : ReducibilityHint} {blobs : BlobTrie} :
    wSingletonToDeclPreWith rt .empty addr c hint blobs =
      wSingletonToDeclPre rt addr c hint blobs := rfl

/-- Extract the exact annotated type of a matched singleton constant (`DeclMatchesSingleton`). -/
theorem declMatchesSingleton_type_annot {rt : WRoleTable} {mk : AddrModelTrie} {blobs : BlobTrie}
    {addr : DigestWords} {c : WConstant} {ci : ConstantInfo .anon}
    (h : DeclMatchesSingleton rt mk blobs addr c ci)
    (hKind : (∃ wd, c.info = .defn wd) ∨ (∃ a, c.info = .axio a)) :
    ∃ (hintTag : Nat) (d₀ : Declaration .anon) (pre1 : Bool) (cv₀ : ConstantVal .anon),
      wSingletonToDeclPreWith rt mk addr c (hintOfTag hintTag) blobs = some (d₀, pre1) ∧
      (match d₀ with
       | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv => cv = cv₀
       | _ => False) ∧
      ci.toConstantVal.name = cv₀.name ∧
      ci.toConstantVal.levelParams = cv₀.levelParams ∧
      Rules.Annot 0 cv₀.type ci.toConstantVal.type := by
  obtain ⟨_, hintTag, d₀, d, pre1, hsing, hdEq, hStored⟩ := h
  have hd0Kind : match d₀ with
      | .defnDecl _ _ _ | .thmDecl _ _ | .opaqueDecl _ _ | .axiomDecl _ => True
      | _ => False := by
    unfold wSingletonToDeclPreWith at hsing
    dsimp only at hsing
    rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
    · rw [hwd] at hsing; dsimp only at hsing
      cases hk : wd.kind with
      | defn =>
        rw [hk] at hsing; dsimp only at hsing
        cases hs : wd.safety with
        | safe =>
          rw [hs] at hsing; dsimp only at hsing
          split at hsing; · exact nomatch hsing
          split at hsing; · exact nomatch hsing
          cases hsing; trivial
        | unsaf | part => rw [hs] at hsing; exact nomatch hsing
      | thm =>
        rw [hk] at hsing; dsimp only at hsing
        split at hsing; · exact nomatch hsing
        split at hsing; · exact nomatch hsing
        cases hsing; trivial
      | opaq =>
        rw [hk] at hsing; dsimp only at hsing
        cases hs : wd.safety with
        | unsaf => rw [hs] at hsing; exact nomatch hsing
        | safe | part =>
          rw [hs] at hsing; dsimp only at hsing
          split at hsing; · exact nomatch hsing
          split at hsing; · exact nomatch hsing
          cases hsing; trivial
    · rw [ha] at hsing; dsimp only at hsing
      cases hu : a.isUnsafe with
      | true => rw [hu] at hsing; exact nomatch hsing
      | false =>
        rw [hu] at hsing; dsimp only at hsing
        split at hsing; · exact nomatch hsing
        · cases hsing; trivial
        · cases hsing; trivial
  rcases hdEq with rfl | ⟨_, _, cv, _, _, _, _, _, rfl, rfl⟩
  · cases d with
    | defnDecl cv _ _ =>
      obtain ⟨_, _, rfl, hAnn, _⟩ := hStored
      exact ⟨hintTag, _, pre1, cv, hsing, rfl, rfl, rfl, hAnn⟩
    | thmDecl cv _ =>
      obtain ⟨_, _, rfl, hAnn, _⟩ := hStored
      exact ⟨hintTag, _, pre1, cv, hsing, rfl, rfl, rfl, hAnn⟩
    | opaqueDecl cv _ =>
      obtain ⟨_, rfl, hAnn⟩ := hStored
      exact ⟨hintTag, _, pre1, cv, hsing, rfl, rfl, rfl, hAnn⟩
    | axiomDecl cv =>
      obtain ⟨_, rfl, hAnn, _⟩ := hStored
      exact ⟨hintTag, _, pre1, cv, hsing, rfl, rfl, rfl, hAnn⟩
    | basisDecl _ | indDecl _ _ | quotDecl _ _ => exact False.elim hd0Kind
  · obtain ⟨_, _, rfl, hAnn, _⟩ := hStored
    exact ⟨hintTag, _, pre1, cv, hsing, rfl, rfl, rfl, hAnn⟩

/-- Extract the exact annotated type AND value of a matched non-projection singleton `.defn`
(`wd.kind = .defn`, `wd.safety = .safe`, `wProjDefnTarget? c wd = none`). -/
theorem declMatchesSingleton_defn_annot {rt : WRoleTable} {mk : AddrModelTrie} {blobs : BlobTrie}
    {addr : DigestWords} {c : WConstant} {wd : WDef} {ci : ConstantInfo .anon}
    (h : DeclMatchesSingleton rt mk blobs addr c ci)
    (hInfo : c.info = .defn wd) (hKind : wd.kind = .defn) (hSafe : wd.safety = .safe)
    (hNoProj : wProjDefnTarget? c wd = none) :
    ∃ (hintTag : Nat) (pre1 : Bool) (cv₀ : ConstantVal .anon) (val₀ type' val' : Ix.Kernel.Expr .anon),
      wSingletonToDeclPreWith rt mk addr c (hintOfTag hintTag) blobs =
        some (.defnDecl cv₀ val₀ (hintOfTag hintTag), pre1) ∧
      ci = .defnInfo { cv₀ with type := type' } val' (hintOfTag hintTag) ∧
      Rules.Annot 0 cv₀.type type' ∧
      Rules.Annot 0 val₀ val' := by
  obtain ⟨_, hintTag, d₀, d, pre1, hsing, hdEq, hStored⟩ := h
  have hdEq0 : d = d₀ := by
    rcases hdEq with rfl | ⟨wd', _, _, _, _, _, hInfo', hpt, _, _⟩
    · rfl
    · rw [hInfo] at hInfo'; cases hInfo'; rw [hNoProj] at hpt; exact nomatch hpt
  rw [hdEq0] at hStored
  have hd0Shape : ∃ cv₀ val₀, d₀ = .defnDecl cv₀ val₀ (hintOfTag hintTag) := by
    unfold wSingletonToDeclPreWith at hsing
    rw [hInfo] at hsing; dsimp only at hsing
    rw [hKind, hSafe] at hsing; dsimp only at hsing
    split at hsing; · exact nomatch hsing
    split at hsing; · exact nomatch hsing
    cases hsing; exact ⟨_, _, rfl⟩
  obtain ⟨cv₀, val₀, rfl⟩ := hd0Shape
  obtain ⟨type', val', rfl, hAnnTy, hAnnVal⟩ := hStored
  exact ⟨hintTag, pre1, cv₀, val₀, type', val', hsing, rfl, hAnnTy, hAnnVal⟩

/-! ### Claim-Bytes Self-Contained Frontier Discharge (`A2 N5`) -/

/-- Purely syntactic claim-byte predicate asserting that a claim carries no assumption tree
(`optAsm = none` for `Check`/`CheckEnv`/`Eval`, or `Binding`/`Reveal`/`Contains`).
Inspects ONLY `claim` bytes, never `p.index`. -/
def ClaimBytesSelfContained (claim : ByteList) : Prop :=
  let hdr := parseClaimHeader claim
  match hdr.kind with
  | .check | .checkEnv =>
    let pCtx := parseClaimContext hdr.rest
    let pA := parseAddrWords pCtx.rest
    (parseOptAddrWords pA.rest).hasAddr = false
  | .eval =>
    let pCtx := parseClaimContext hdr.rest
    let pIn := parseAddrWords pCtx.rest
    let pOut := parseAddrWords pIn.rest
    (parseOptAddrWords pOut.rest).hasAddr = false
  | .binding | .reveal | .contains | .retired | .unknown => True

/-- **Claim-bytes discharge of `claimStoreFrontier = none` (`A2 N5`):**
any verifier consumer holding ONLY the claim bytes with `ClaimBytesSelfContained p.claim`
(i.e. `optAsm = none`, or a `Binding`/`Reveal`/`Contains` claim) unconditionally gets
`claimStoreFrontier p.index d0..d7 = none` without inspecting `p.index`. -/
theorem claimStoreFrontier_eq_none_of_claimBytes {p : VerifyParams}
    {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (hSC : ClaimBytesSelfContained p.claim) :
    claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none := by
  unfold claimStoreFrontier
  cases hrc : p.index.readClaim ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ with
  | none => rfl
  | some _ =>
    obtain ⟨hcb, _⟩ := readClaim_sound hrc
    have hclaimEq : p.index.claim = p.claim := rfl
    rw [hclaimEq] at hcb
    subst hcb
    dsimp only
    unfold ClaimBytesSelfContained at hSC
    dsimp only at hSC
    set hdr := parseClaimHeader p.claim with hhdr
    cases hok : hdr.ok with
    | false => rfl
    | true =>
      dsimp only
      cases hk : hdr.kind with
      | reveal | contains | binding | retired | unknown => rfl
      | check =>
        rw [hk] at hSC; dsimp only at hSC
        unfold checkStoreFrontier
        suffices ∀ x, prepareCheckStore p.index hdr.validator hdr.rest = x →
            (match x with
             | some (.compositional rt st _) => some (rt, st)
             | some (.selfContained ..) | none => none) = none from
          this _ rfl
        intro x hx
        unfold prepareCheckStore at hx; dsimp only at hx
        rw [hSC] at hx; dsimp only at hx
        repeat (split at hx <;> try (cases hx; rfl))
      | checkEnv =>
        rw [hk] at hSC; dsimp only at hSC
        unfold checkEnvStoreFrontier
        suffices ∀ x, prepareCheckEnvStore p.index hdr.validator hdr.rest = x →
            (match x with
             | some (.compositional rt st _) => some (rt, st)
             | some (.selfContained ..) | none => none) = none from
          this _ rfl
        intro x hx
        unfold prepareCheckEnvStore at hx; dsimp only at hx
        rw [hSC] at hx; dsimp only at hx
        repeat (split at hx <;> try (cases hx; rfl))
      | eval =>
        rw [hk] at hSC; dsimp only at hSC
        unfold evalStoreFrontier
        suffices ∀ x, prepareEvalStore p.index hdr.validator hdr.rest = x →
            (match x with
             | some pe =>
               match pe.kernel with
               | .compositional rt st _ => some (rt, st)
               | .selfContained .. => none
             | none => none) = none from
          this _ rfl
        intro x hx
        unfold prepareEvalStore at hx; dsimp only at hx
        rw [hSC] at hx; dsimp only at hx
        repeat (split at hx <;> try (cases hx; rfl))

theorem claimStoreFrontier_eq_none_of_binding {p : VerifyParams}
    {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (hKind : (parseClaimHeader p.claim).kind = .binding) :
    claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 = none :=
  claimStoreFrontier_eq_none_of_claimBytes (by unfold ClaimBytesSelfContained; dsimp only; rw [hKind]; trivial)

/-! ## Section 4: Direct Per-Variant Semantic Soundness of `IxCCAiur.IxVM.verify` -/

/-- Full non-vacuous semantic conclusion for an accepted self-contained `Check` claim
under `IxCCAiur.IxVM.verify p d0..d7 = 1` (`H2` + `M1` + `§3.2`). -/
def CheckSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pTarget : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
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
    evalRootOkStore p.index hdr.validator pAsm.rest = true ∧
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
    SeedStoredInEnv rt p env pTarget.addr ∧
    LoadedEnvInv p.index st ∧
    ModelKeysDisjointRoles rt st.modelKeys ∧
    BlobTrieAuthIn p st.blobs ∧
    (p.advice = [] → st.modelKeys = .empty) ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Full non-vacuous semantic conclusion for an accepted self-contained `CheckEnv` claim
under `IxCCAiur.IxVM.verify p d0..d7 = 1` (`H2` + `M1` + `§3.2`). -/
def CheckEnvSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pRoot : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (st : LoadedEnv)
    (seeds : List DigestWords) (env : Env .anon),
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
    evalRootOkStore p.index hdr.validator pAsm.rest = true ∧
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
    (∀ a ∈ seeds, addrIsInertRole rt a = false ∧ SeedStoredInEnv rt p env a) ∧
    LoadedEnvInv p.index st ∧
    ModelKeysDisjointRoles rt st.modelKeys ∧
    BlobTrieAuthIn p st.blobs ∧
    (p.advice = [] → st.modelKeys = .empty) ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Full non-vacuous semantic conclusion for an accepted self-contained `Eval` claim
under `IxCCAiur.IxVM.verify p d0..d7 = 1` (`M2` + `A2-F7` + `B2-4` + `§3.2`). -/
def EvalSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pIn pOut : ParseAddrWords)
    (pAsm : ParseOptAddrWords) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon)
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
        (.const (keyOfAddr rt pIn.addr) []) (.const (keyOfAddr rt pOut.addr) []) hsem.cvIn.type) ∧
    LoadedEnvInv p.index st ∧
    ModelKeysDisjointRoles rt st.modelKeys ∧
    BlobTrieAuthIn p st.blobs ∧
    (p.advice = [] → st.modelKeys = .empty) ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Full non-vacuous semantic conclusion for an accepted `Binding` claim under
`IxCCAiur.IxVM.verify p d0..d7 = 1` (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`): unconditionally
delivers `BindingRoleShapes env`, `PrimEqnEnv env`, `PrimEqnEnv env.eraseThmVals`,
`∀ pe, PrimEnableValid pe env`, and `∀ pe, PrimEnableValidND pe env` alongside full
`LoadedEnvInv` and `ConstOriginInLoaded` provenance. -/
def BindingSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pSpec pBind : ParseAddrWords) (rt : WRoleTable) (st : LoadedEnv)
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
    ctx.trie.WF ∧
    ctx.prim = PrimEnable.none ∧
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
    (checkRoleEquationsStrictFO ctx rt ev = true ∧
     ctx.hasStr = true ∧
     checkBindingRoleShapesFO ctx = true ∧
     PrimEqnsBridge.checkRoleEquationsStrict ctx rt ev = true ∧
     PrimEqnsBridge.checkBindingRoleShapesMinFinal ctx = true) ∧
    PrimEqnsBridge.BindingRoleShapes env ∧
    Ix.Kernel.Binding.PrimEqnEnv env ∧
    Ix.Kernel.Binding.PrimEqnEnv env.eraseThmVals ∧
    (∀ pe : PrimEnable, PrimEnableValid pe env) ∧
    (∀ pe : PrimEnable, PrimEnableValidND pe env) ∧
    LoadedEnvInv p.index st ∧
    ModelKeysDisjointRoles rt st.modelKeys ∧
    BlobTrieAuthIn p st.blobs ∧
    (p.advice = [] → st.modelKeys = .empty) ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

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

/-- Semantic conclusion for an accepted `Reveal` claim under `IxCCAiur.IxVM.verify p d0..d7 = 1`
(`S8-08` part 2): authenticates the claim header (`.reveal`, validator `0`), commitment address
`pComm.addr`, reveal-info payload `pInfo.val`, optional binding address `pBind`, and exhibits a
genuine BLAKE3 commitment preimage `cBytes` present in `p.consts` (`p.index.readConst pComm.addr =
some cBytes` and `blake3PureWords cBytes = pComm.addr`) satisfying `verifyRevealStreamWith`. -/
def RevealSemantic (p : VerifyParams) (d : DigestWords) : Prop :=
  blake3PureWords p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pComm : ParseAddrWords) (pInfo : ParseRevealInfo)
    (pBind : ParseOptAddrWords) (cBytes : ByteList),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .reveal ∧
    hdr.validator = 0 ∧
    parseAddrWords hdr.rest = pComm ∧
    pComm.ok = true ∧
    parseRevealInfo pComm.rest = pInfo ∧
    pInfo.ok = true ∧
    parseOptAddrWords pInfo.rest = pBind ∧
    pBind.ok = true ∧
    pBind.rest = .nil ∧
    (pComm.addr, cBytes) ∈ p.consts ∧
    p.index.readConst pComm.addr = some cBytes ∧
    blake3PureWords cBytes = pComm.addr ∧
    verifyRevealStreamWith blake3PureWords cBytes pInfo.val pBind.hasAddr pBind.addr = true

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
        rw [hprep] at h
        cases prep with
        | compositional rt st _ =>
          have hsome : checkStoreFrontier p.index hdr.validator hdr.rest = some (rt, st) := by
            unfold checkStoreFrontier; rw [hprep]
          rw [hNoAsmC] at hsome; exact nomatch hsome
        | selfContained rt st seeds ds ev preOk =>
          dsimp only at h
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
                        have heval : evalRootOkStore p.index hdr.validator pAsm.rest = true := by
                          cases h' : evalRootOkStore p.index hdr.validator pAsm.rest with
                          | false => rw [h'] at hprep; exact nomatch hprep
                          | true => rfl
                        rw [heval] at hprep; dsimp only at hprep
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
                                rw [hasm] at hprep; try dsimp only at hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                split at hprep; · exact nomatch hprep
                                cases hprep
                              | false =>
                                rw [hasm] at hprep; try dsimp only at hprep
                                split at hprep
                                · exact nomatch hprep
                                · split at hprep
                                  · exact nomatch hprep
                                  · rename_i hcol
                                    split at hprep
                                    · exact nomatch hprep
                                    · split at hprep
                                      · exact nomatch hprep
                                      · rename_i hbd
                                        cases hprep
                                        obtain ⟨_, _, hfind, _, _, _, _, hEnv, _⟩ :=
                                          PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
                                        have hB := kernelModelBundle_of_envModelT V hEnv
                                        obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
                                        obtain ⟨hInv, hDisj, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                          (default_loadedEnv_inv p.index)
                                          (modelKeysDisjointRoles_empty rt)
                                          (default_loadedEnv_visitedStrict p.index)
                                          (fun _ _ hm => by cases hm with | tail _ hm' => exact nomatch hm')
                                        have hTargetStored : SeedStoredInEnv rt p env pTarget.addr :=
                                          seedsStored_sound hInv.consts hfind hseeds pTarget.addr (List.Mem.head [])
                                        have hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci := by
                                          intro ci hci
                                          obtain ⟨d, hdMem, hStored⟩ := runCertifiedKernelTrie_keptIn V hrun ci hci
                                          exact ⟨d, buildDeclsFromLoaded_decl_source hbd d hdMem, hStored⟩
                                        refine ⟨hhash, hdr, pCtx, pTarget, pAsm, rt, st, env,
                                          hhdr.symm, hok, hKind, hval, hpCtx.symm, hcok,
                                          hpTarget.symm, htok, hpAsm.symm, haok, hasm, htr, heval,
                                          ?_, loadRoleTableStore_sound hrt, ?_, hinert,
                                          hEnv, hB, hMod, hCons, hTargetStored,
                                          hInv, hDisj, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                          fun hadv => hInv.modelKeysNoAdv (index_advice_empty hadv),
                                          hOrig⟩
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
        rw [hprep] at h
        cases prep with
        | compositional rt st _ =>
          have hsome : checkEnvStoreFrontier p.index hdr.validator hdr.rest = some (rt, st) := by
            unfold checkEnvStoreFrontier; rw [hprep]
          rw [hNoAsmC] at hsome; exact nomatch hsome
        | selfContained rt st seeds ds ev preOk =>
          dsimp only at h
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
                        have heval : evalRootOkStore p.index hdr.validator pAsm.rest = true := by
                          cases h' : evalRootOkStore p.index hdr.validator pAsm.rest with
                          | false => rw [h'] at hprep; exact nomatch hprep
                          | true => rfl
                        rw [heval] at hprep; dsimp only at hprep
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
                                    rw [hasm] at hprep; try dsimp only at hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    split at hprep; · exact nomatch hprep
                                    cases hprep
                                  | false =>
                                    rw [hasm] at hprep; try dsimp only at hprep
                                    split at hprep
                                    · exact nomatch hprep
                                    · split at hprep
                                      · exact nomatch hprep
                                      · rename_i hcol
                                        split at hprep
                                        · exact nomatch hprep
                                        · split at hprep
                                          · exact nomatch hprep
                                          · rename_i hbd
                                            have hprep' := Option.some.inj hprep
                                            injection hprep' with hrtEq hstEq hseedsEq hdsEq hevEq hpreEq
                                            rw [hrtEq] at hcol hrt hinert hbd
                                            rw [hstEq] at hcol hbd
                                            rw [hdsEq, hevEq, hpreEq] at hbd
                                            rw [← hseedsEq] at hseeds
                                            obtain ⟨_, _, hfind, _, _, _, _, hEnv, _⟩ :=
                                              PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
                                            have hB := kernelModelBundle_of_envModelT V hEnv
                                            obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
                                            obtain ⟨hInv, hDisj, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                              (default_loadedEnv_inv p.index)
                                              (modelKeysDisjointRoles_empty rt)
                                              (default_loadedEnv_visitedStrict p.index)
                                              (fun a b hm => absurd hm (not_exit_mem_mkWorkItems false ownedList a b))
                                            have hAuthTree : AuthATreeIn p pRoot.addr ownedList := by
                                              have ht := loadAssumptionTreeStore_sound hrootRes.symm hrootOk
                                              rw [hleaves] at ht
                                              exact ht
                                            have hSeedsNe : ownedList ≠ [] := by
                                              change hdLeaf :: digestWordsListToList tlLeaf ≠ []
                                              simp
                                            have hAllStored := seedsStored_sound hInv.consts hfind hseeds
                                            have hAllNonInert := anyAddrIsInertRole_eq_false hinert
                                            have hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci := by
                                              intro ci hci
                                              obtain ⟨d, hdMem, hStored⟩ := runCertifiedKernelTrie_keptIn V hrun ci hci
                                              exact ⟨d, buildDeclsFromLoaded_decl_source hbd d hdMem, hStored⟩
                                            refine ⟨hhash, hdr, pCtx, pRoot, pAsm, rt, st, ownedList, env,
                                              hhdr.symm, hok, hKind, hval, hpCtx.symm, hcok,
                                              hpRoot.symm, hrok, hpAsm.symm, haok, hasm, htr, heval,
                                              ?_, loadRoleTableStore_sound hrt, ?_, hAuthTree, hSeedsNe,
                                              hEnv, hB, hMod, hCons,
                                              fun a ha => ⟨hAllNonInert a ha, hAllStored a ha⟩,
                                              hInv, hDisj, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                              fun hadv => hInv.modelKeysNoAdv (index_advice_empty hadv),
                                              hOrig⟩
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
                              rw [hasm] at hprep; try dsimp only at hprep
                              split at hprep; · exact nomatch hprep
                              split at hprep; · exact nomatch hprep
                              split at hprep; · exact nomatch hprep
                              split at hprep; · exact nomatch hprep
                              split at hprep; · exact nomatch hprep
                              split at hprep; · exact nomatch hprep
                              cases hprep
                              dsimp only at hk0
                              cases hk0
                            | false =>
                              rw [hasm] at hprep; try dsimp only at hprep
                              split at hprep
                              · exact nomatch hprep
                              · split at hprep
                                · exact nomatch hprep
                                · rename_i hcol
                                  split at hprep
                                  · exact nomatch hprep
                                  · split at hprep
                                    · exact nomatch hprep
                                    · rename_i hbd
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
                                      obtain ⟨hInv, hDisj, hEnt⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                        (default_loadedEnv_inv p.index)
                                        (modelKeysDisjointRoles_empty rt)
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
                                      have hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci := by
                                        intro ci hci
                                        obtain ⟨d, hdMem, hStored⟩ := runCertifiedKernelTrie_keptIn V hrun ci hci
                                        exact ⟨d, buildDeclsFromLoaded_decl_source hbd d hdMem, hStored⟩
                                      refine ⟨hhash, hdr, pCtx, pIn, pOut, pAsm, rt, st, env, hsem,
                                        hhdr.symm, hok, hKind, hvalEq, hpCtx.symm, hcok,
                                        hpIn.symm, hiok, hpOut.symm, hook, hpAsm.symm, haok, hasm, hprest,
                                        ?_, loadRoleTableStore_sound hrt, ?_, hAuthIn, hAuthOut,
                                        hEnv, hB, hMod, hCons, hTT, hdef, hmodEq,
                                        fun hlps => hsem.groundedEval_of_mono_uncond hTT hlps,
                                        hInv, hDisj, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                        fun hadv => hInv.modelKeysNoAdv (index_advice_empty hadv),
                                        hOrig⟩
                                      · intro hByteOk
                                        have hDe := wireEval_refines_claimDe hByteOk hhdr.symm hok hKind hvalEq
                                          hpCtx.symm hcok hpIn.symm hiok hpOut.symm hook hpAsm.symm haok hprest
                                        simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                      · intro hhasAx
                                        rw [hhasAx] at hax
                                        exact axiomsTreeOkStore_sound hax

/-- **Headline Theorem 4 (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`): `Binding` semantic soundness
directly on `IxCCAiur.IxVM.verify p d0..d7 = 1`.** Unconditionally delivers `BindingRoleShapes env`,
`PrimEqnEnv env`, `PrimEqnEnv env.eraseThmVals`, `∀ pe, PrimEnableValid pe env`, and
`∀ pe, PrimEnableValidND pe env` alongside full `LoadedEnvInv` and `ConstOriginInLoaded`. -/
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
        hallR, hallE, hcol, hbd, hrun, _, hwfT, hprimNone, hfa, hfind, hwf, _, hrcEnv, hnop,
        hEnv, _, hchk, hseeds, hbrS, hpe, hpeE, hPVal, hPValND⟩ :=
        PrimEqnsBridge.verifyBindingStore_semantic_bridge V h
      have hB := kernelModelBundle_of_envModelT V hEnv
      obtain ⟨hMod, hCons⟩ := model_and_consistent_of_bundle V hB
      obtain ⟨hInv, hDisj, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
        (default_loadedEnv_inv p.index)
        (modelKeysDisjointRoles_empty rt)
        (default_loadedEnv_visitedStrict p.index)
        (fun a b hm => by
          rcases mem_listAppendWorkItem.mp hm with h1 | h2
          · exact absurd h1 (not_exit_mem_mkWorkItems false _ a b)
          · exact absurd h2 (not_exit_mem_mkWorkItems false _ a b))
      have hAllSeeds := seedsStored_sound hInv.consts hfind hseeds
      have hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci := by
        intro ci hci
        obtain ⟨d, hdMem, hStored⟩ := runCertifiedKernelTrie_keptIn V hrun ci hci
        exact ⟨d, buildDeclsFromLoaded_decl_source hbd d hdMem, hStored⟩
      refine ⟨hhash, hdr, pSpec, pBind, rt, st, ctx, env, ev,
        hhdr.symm, hok, hKind, hvalEq, hpSpec, hSpecOk, hSpecAddr,
        hpBind, hBindOk, hBindRest, ?_, loadRoleTableStore_sound hrt, hallB,
        hallR, hallE, hwfT, hprimNone, hfa, hfind, hwf, hrcEnv, hnop, hEnv, hB, hMod, hCons,
        fun b hb hni => hAllSeeds b.addr (mem_nonInertBindingAddrs hb hni),
        hchk, hbrS, hpe, hpeE, hPVal, hPValND,
        hInv, hDisj, blobTrieAuthStrict_to_verifyParams hInv.blobs,
        fun hadv => hInv.modelKeysNoAdv (index_advice_empty hadv),
        hOrig⟩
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

/-- Theorem-value-blind (`Red.deltaThm`-free) downstream composition (`B2b-2` / `A2 N3`):
any environment `envT` extending `envB` up to `EnvExtThmBlind envB envT` (zero `PrimOpsPreserved`!)
inherits `Ix.Kernel.PrimEnableValidND pe envT` for every `PrimEnable` configuration `pe`. -/
theorem verify_binding_primEnableValidND_weaken {envB envT : Env .anon}
    (hpeE : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals)
    (hext : EnvExtThmBlind envB envT) (pe : PrimEnable) :
    PrimEnableValidND pe envT :=
  PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpeE hext pe

/-- Theorem-value-blind downstream composition for standard `PrimEnableValid` (`B2b-2` / `A2 N3`):
any environment `envT` extending `envB` up to `EnvExtThmBlind envB envT` (zero `PrimOpsPreserved`!)
inherits `Ix.Kernel.PrimEnableValid pe envT` for every `PrimEnable` configuration `pe`. -/
theorem verify_binding_primEnableValid_thmBlind_weaken {envB envT : Env .anon}
    (hpeE : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals)
    (hext : EnvExtThmBlind envB envT) (pe : PrimEnable) :
    PrimEnableValid pe envT :=
  PrimEqnsBridge.primEnableValid_of_primEqnEnv_erase_weaken hpeE hext pe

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

/-- **Headline Theorem 6 (`S8-08` part 2): `Reveal` commitment-preimage semantic soundness directly
on `IxCCAiur.IxVM.verify p d0..d7 = 1`.** -/
theorem verify_reveal_semantic
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .reveal) :
    RevealSemantic p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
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
      unfold verifyRevealStore at h
      cases hval : Nat.beq hdr.validator 0 with
      | false => rw [hval] at h; exact nomatch h
      | true =>
        rw [hval] at h; dsimp only at h
        have hvalEq : hdr.validator = 0 := Nat.eq_of_beq_eq_true hval
        set pComm := parseAddrWords hdr.rest with hpComm
        cases hcok : pComm.ok with
        | false => rw [hcok] at h; exact nomatch h
        | true =>
          rw [hcok] at h; dsimp only at h
          set pInfo := parseRevealInfo pComm.rest with hpInfo
          cases hiok : pInfo.ok with
          | false => rw [hiok] at h; exact nomatch h
          | true =>
            rw [hiok] at h; dsimp only at h
            set pBind := parseOptAddrWords pInfo.rest with hpBind
            cases hbok : pBind.ok with
            | false => rw [hbok] at h; exact nomatch h
            | true =>
              rw [hbok] at h; dsimp only at h
              cases hrest : pBind.rest with
              | cons _ _ => rw [hrest] at h; exact nomatch h
              | nil =>
                rw [hrest] at h; dsimp only at h
                cases hread : p.index.readConst pComm.addr with
                | none => rw [hread] at h; exact nomatch h
                | some cBytes =>
                  rw [hread] at h; dsimp only at h
                  cases hrev : verifyRevealStreamWith blake3PureWords cBytes pInfo.val pBind.hasAddr pBind.addr with
                  | false => rw [hrev] at h; exact nomatch h
                  | true =>
                    obtain ⟨hlk, hchash⟩ := readAuth_sound hread
                    exact ⟨hhash, hdr, pComm, pInfo, pBind, cBytes,
                      hhdr.symm, hok, hKind, hvalEq, hpComm.symm, hcok,
                      hpInfo.symm, hiok, hpBind.symm, hbok, hrest,
                      index_consts_mem hlk, hread, hchash, hrev⟩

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
    obtain ⟨_, _, _, _, _, _, _, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hEnv, hB, hM, hC, hSeed, _, _, _, _, _⟩ := hc
    exact ⟨env, seedStoredInEnv_env_nonempty hSeed, hEnv, hB, hM, hC⟩
  | checkEnv hce =>
    obtain ⟨_, _, _, _, _, _, _, seeds, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hNe, hEnv, hB, hM, hC, hAll, _, _, _, _, _⟩ := hce
    cases seeds with
    | nil => exact absurd rfl hNe
    | cons s0 _ =>
      exact ⟨env, seedStoredInEnv_env_nonempty (hAll s0 (List.Mem.head _)).2, hEnv, hB, hM, hC⟩
  | eval he =>
    obtain ⟨_, _, _, _, _, _, _, _, env, hsem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hEnv, hB, hM, hC, _, _, _, _, _, _, _, _, _⟩ := he
    have hne : env.consts ≠ [] := by
      intro hemp
      cases env with
      | mk consts =>
        dsimp only at hemp
        subst hemp
        exact nomatch hsem.findOut
    exact ⟨env, hne, hEnv, hB, hM, hC⟩
  | binding hb =>
    obtain ⟨_, _, _, _, rt, _, _, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hallR, _,
      _, _, _, _, _, _, _, hEnv, hB, hM, hC, hSeeds, _, _, _, _, _, _, _, _, _, _, _⟩ := hb
    obtain ⟨bNat, hbNat, hidxNat⟩ := hallR .nat
    have hni : roleIdxIsNeverInstalled bNat.roleIdx = false := by
      rw [hidxNat]; decide
    exact ⟨env, seedStoredInEnv_env_nonempty (hSeeds bNat hbNat hni), hEnv, hB, hM, hC⟩

/-! ## Section 5B: Byte-Tied `no-False`, `SeedsInhabited`, and Alias-`False` Refutations (`§3.2`, `A2 N1/N5`) -/

/-- **Anti-vacuity (aliased `P := False; t : P`):** no `Ix.Kernel.Model V env` exists in any
`SetTheory V` for an environment that defines `P := False` (zero level parameters) and contains
a constant `t : P`. Exercises both `Model.defn_value` (δ) and `Model.false_empty`. -/
theorem no_model_of_alias_False (V : Type w) [SetTheory V]
    {env : Env .anon} {pName : Key .anon} {cvP : ConstantVal .anon}
    {hint : ReducibilityHint} {ciT : ConstantInfo .anon}
    (hfindP : env.find? pName = some (.defnInfo cvP (.const falseName []) hint))
    (hlpsP : cvP.levelParams = [])
    (hciT : ciT ∈ env.consts)
    (htyT : ciT.toConstantVal.type = .const pName []) :
    IsEmpty (Ix.Kernel.Model V env) := by
  refine ⟨fun M => ?_⟩
  let φ : LevelParam → Nat := fun _ => 0
  let ρ : BVarIdx → V := fun _ => SetTheory.empty
  obtain ⟨T, hDenT, hmem⟩ := M.mem ciT hciT φ ρ
  rw [htyT] at hDenT
  have hDenP : Denotes M.cval env φ ρ (.const pName [])
      (M.cval pName (Level.substFn φ cvP.levelParams [])) :=
    Denotes.const hfindP (by simp [ConstantInfo.toConstantVal, hlpsP])
  have hTeq : T = M.cval pName (Level.substFn φ cvP.levelParams []) :=
    Denotes_functional hDenT hDenP
  have hparams : M.cval pName (Level.substFn φ cvP.levelParams []) = M.cval pName φ :=
    M.cval_params pName _ hfindP _ φ
      (fun p hp => by simp only [ConstantInfo.toConstantVal, hlpsP] at hp; cases hp)
  have hmemP : ConstantInfo.defnInfo cvP (.const falseName []) hint ∈ env.consts :=
    List.mem_of_find?_eq_some hfindP
  have hnameP : cvP.name = pName := find?_name_eq hfindP
  have hDenFalse : Denotes M.cval env φ ρ (.const falseName []) (M.cval cvP.name φ) :=
    M.defn_value cvP (.const falseName []) hint hmemP φ ρ
  have hEmpty : M.cval cvP.name φ = SetTheory.empty :=
    M.false_empty φ ρ (M.cval cvP.name φ) hDenFalse
  rw [hTeq, hparams, ← hnameP, hEmpty] at hmem
  exact SetTheory.not_mem_empty _ hmem

/-- Every constant covered by seed `addr` is stored in `env`, carries full byte-tied builder +
kernel provenance `ConstOriginInLoaded rt st ci`, and in EVERY `Model V env` at every level/bvar
assignment its type denotes a set inhabited by `M.cval ci.name φ`. -/
def SeedAllInhabited (V : Type w) [SetTheory V]
    (rt : WRoleTable) (p : VerifyParams) (st : LoadedEnv) (env : Env .anon)
    (addr : DigestWords) : Prop :=
  ∃ raw pc,
    (addr, raw) ∈ p.consts ∧
    blake3PureWords raw = addr ∧
    parseWConstantWithRefs raw = some pc ∧
    match pc.c.info with
    | .muts ms =>
      ms ≠ [] ∧
      (∀ (idx : Nat) (m : WMutConst), ms[idx]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr blake3PureWords addr idx m)) = some ci ∧
          ConstOriginInLoaded rt st ci ∧
          ∀ (M : Ix.Kernel.Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
            ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
              SetTheory.Mem (M.cval ci.name φ) T) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr blake3PureWords addr idx ct.cidx)) = some ci ∧
              ConstOriginInLoaded rt st ci ∧
              ∀ (M : Ix.Kernel.Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
                ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
                  SetTheory.Mem (M.cval ci.name φ) T
        | .defn _ | .recr _ => True)
    | _ =>
      ∃ ci, env.find? (keyOfAddr rt addr) = some ci ∧
        ConstOriginInLoaded rt st ci ∧
        ∀ (M : Ix.Kernel.Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
            SetTheory.Mem (M.cval ci.name φ) T

private theorem seedAllInhabited_of_stored (V : Type w) [SetTheory V]
    {rt : WRoleTable} {p : VerifyParams} {st : LoadedEnv} {env : Env .anon} {addr : DigestWords}
    (hSeed : SeedStoredInEnv rt p env addr)
    (hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci) :
    SeedAllInhabited V rt p st env addr := by
  obtain ⟨raw, pc, hmem, hhash, hparse, hstore⟩ := hSeed
  refine ⟨raw, pc, hmem, hhash, hparse, ?_⟩
  cases hinfo : pc.c.info with
  | muts ms =>
    rw [hinfo] at hstore
    obtain ⟨hne, hall⟩ := hstore
    refine ⟨hne, fun idx m hget => ?_⟩
    obtain ⟨⟨ci, hf⟩, hctors⟩ := hall idx m hget
    have hciMem := List.mem_of_find?_eq_some hf
    refine ⟨⟨ci, hf, hOrig ci hciMem, fun M φ ρ => M.mem ci hciMem φ ρ⟩, ?_⟩
    cases m with
    | indc ind =>
      intro ct hct
      obtain ⟨ciC, hfC⟩ := hctors ct hct
      have hciCMem := List.mem_of_find?_eq_some hfC
      exact ⟨ciC, hfC, hOrig ciC hciCMem, fun M φ ρ => M.mem ciC hciCMem φ ρ⟩
    | defn _ | recr _ => trivial
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at hstore
    obtain ⟨ci, hf⟩ := hstore
    have hciMem := List.mem_of_find?_eq_some hf
    exact ⟨ci, hf, hOrig ci hciMem, fun M φ ρ => M.mem ci hciMem φ ρ⟩

private theorem seedStoredInEnv_singleton_find_or_collision {rt : WRoleTable} {p : VerifyParams}
    {env : Env .anon} {addr : DigestWords} {raw : ByteList} {pc : ParsedWConst}
    (hSeed : SeedStoredInEnv rt p env addr)
    (hHash : blake3PureWords raw = addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a)) :
    (∃ ci, env.find? (keyOfAddr rt addr) = some ci) ∨ Blake3CollisionAt raw := by
  obtain ⟨raw', pc', _, hHash', hParse', hStore⟩ := hSeed
  by_cases hRawEq : raw' = raw
  · subst hRawEq
    rw [hParse] at hParse'
    cases hParse'
    rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
    · rw [hwd] at hStore; exact Or.inl hStore
    · rw [ha] at hStore; exact Or.inl hStore
  · exact Or.inr ⟨raw', hRawEq, hHash'.trans hHash.symm⟩

private theorem singleton_false_collision {p : VerifyParams} {rAddr addr : DigestWords}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {raw : ByteList} {pc : ParsedWConst}
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)
    (hCons : Ix.Kernel.Consistent env)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hHash : blake3PureWords raw = addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (hTypeFalse : ∀ hintTag d₀ pre1,
      wSingletonToDeclPreWith rt st.modelKeys addr pc.c (hintOfTag hintTag) st.blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    Blake3CollisionAt raw := by
  have hciMem := List.mem_of_find?_eq_some hFind
  rcases singleton_keptIn_of_origin hRT hInv hFind (hOrig ci hciMem) hHash hParse hKind with
    hMatch | hRes | hCol
  · obtain ⟨hintTag, d₀, pre1, cv₀, hsing, hcv0, _, _, hAnn⟩ :=
      declMatchesSingleton_type_annot hMatch hKind
    have hty0 := hTypeFalse hintTag d₀ pre1 hsing
    have hcv0Ty : cv₀.type = .const falseName [] := by
      cases d₀ with
      | defnDecl cv _ _ => subst hcv0; exact hty0
      | thmDecl cv _ => subst hcv0; exact hty0
      | opaqueDecl cv _ => subst hcv0; exact hty0
      | axiomDecl cv => subst hcv0; exact hty0
      | basisDecl _ | indDecl _ _ | quotDecl _ _ => exact False.elim hcv0
    rw [hcv0Ty] at hAnn
    exact False.elim (hCons ci hciMem (rulesAnnot_const_eq hAnn))
  · rw [hNotRes] at hRes; exact nomatch hRes
  · exact hCol

private theorem wSingletonToDeclPre_defn_lps_nil {rt : WRoleTable} {addr : DigestWords}
    {c : WConstant} {wd : WDef} {hint : ReducibilityHint} {blobs : BlobTrie}
    {cv₀ : ConstantVal .anon} {val₀ : Ix.Kernel.Expr .anon} {hint' : ReducibilityHint} {pre1 : Bool}
    (hInfo : c.info = .defn wd) (hKind : wd.kind = .defn) (hSafe : wd.safety = .safe)
    (hLvls : wd.lvls = 0)
    (h : wSingletonToDeclPre rt addr c hint blobs = some (.defnDecl cv₀ val₀ hint', pre1)) :
    cv₀.levelParams = [] := by
  unfold wSingletonToDeclPre wSingletonToDeclPreWith at h
  rw [hInfo] at h; dsimp only at h
  rw [hKind, hSafe, hLvls] at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases h; rfl

/-- **Byte-Tied `Check` `no-False` Refutation (arbitrary `p.advice`, `§3.2` / `A2 N1` + `N5`):**
if `IxCCAiur.IxVM.verify p d0..d7 = 1` accepts a self-contained `Check` claim (`ClaimBytesSelfContained p.claim`)
whose target address matches raw singleton bytes `raw` (non-reserved key, declaring type `False`
under any auxiliary model-key table and authenticated blob trie), then `Blake3CollisionAt raw`. -/
theorem verify_check_no_False_bytes_anyAdvice (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {raw : ByteList} {pc : ParsedWConst}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim)
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt mk blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      ModelKeysOnlyAux mk →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPreWith rt mk (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    Blake3CollisionAt raw := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSC
  obtain ⟨_, hdr, pCtx, pTarget, _, rt, st, env, hhdr, _, _, _, hpCtx, _, hpTarget, _,
    _, _, _, _, _, _, hRT, _, _, _, _, _, hCons, hSeed, hInv, _, hBlobs, _, hOrig⟩ :=
    verify_check_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpTarget
  rcases seedStoredInEnv_singleton_find_or_collision hSeed hRawHash hParse hSing with
    ⟨ci, hFind⟩ | hCol
  · exact singleton_false_collision hRT hInv hOrig hCons hFind hRawHash hParse hSing
      (hRawHash ▸ hNotRes rt hRT)
      (fun hintTag d₀ pre1 hsing =>
        hTypeFalse rt st.modelKeys st.blobs hintTag d₀ pre1 hRT hInv.modelKeysAux hBlobs
          (hRawHash.symm ▸ hsing))
  · exact hCol

/-- **Byte-Tied `Check` `no-False` Refutation (`§3.2` / `A2 N1` + `N5`):**
for any accepted self-contained `Check` claim (`ClaimBytesSelfContained p.claim`, `p.advice = []`)
targeting `raw` (a non-reserved singleton `.defn`/`.thm`/`.opaq`/`.axio` declaring type `False`
under plain `wSingletonToDeclPre`), `Blake3CollisionAt raw` holds. -/
theorem verify_check_no_False_bytes (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {raw : ByteList} {pc : ParsedWConst}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim)
    (hNoAdv : p.advice = [])
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    Blake3CollisionAt raw := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSC
  obtain ⟨_, hdr, pCtx, pTarget, _, rt, st, env, hhdr, _, _, _, hpCtx, _, hpTarget, _,
    _, _, _, _, _, _, hRT, _, _, _, _, _, hCons, hSeed, hInv, _, hBlobs, hNoAdvEq, hOrig⟩ :=
    verify_check_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpTarget
  have hMkEmpty : st.modelKeys = .empty := hNoAdvEq hNoAdv
  rcases seedStoredInEnv_singleton_find_or_collision hSeed hRawHash hParse hSing with
    ⟨ci, hFind⟩ | hCol
  · exact singleton_false_collision hRT hInv hOrig hCons hFind hRawHash hParse hSing
      (hRawHash ▸ hNotRes rt hRT)
      (fun hintTag d₀ pre1 hsing => by
        rw [hMkEmpty, wSingletonToDeclPreWith_eq_plain_of_empty] at hsing
        exact hTypeFalse rt st.blobs hintTag d₀ pre1 hRT hBlobs (hRawHash.symm ▸ hsing))
  · exact hCol

/-- **Byte-Tied `CheckEnv` `no-False` Refutation (`§3.2` / `A2 N1` + `N5`):**
for any accepted self-contained `CheckEnv` claim (`ClaimBytesSelfContained p.claim`, `p.advice = []`)
whose authenticated seed tree includes `blake3PureWords raw` (a non-reserved singleton
`.defn`/`.thm`/`.opaq`/`.axio` declaring type `False`), `Blake3CollisionAt raw` holds. -/
theorem verify_checkEnv_no_False_bytes (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {raw : ByteList} {pc : ParsedWConst}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim)
    (hNoAdv : p.advice = [])
    (hSeedMem : ∀ seeds,
      AuthATreeIn p (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds →
      blake3PureWords raw ∈ seeds)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    Blake3CollisionAt raw := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSC
  obtain ⟨_, hdr, pCtx, pRoot, _, rt, st, seeds, env, hhdr, _, _, _, hpCtx, _, hpRoot, _,
    _, _, _, _, _, _, hRT, _, hAuthTree, _, _, _, _, hCons, hAll, hInv, _, hBlobs, hNoAdvEq, hOrig⟩ :=
    verify_checkEnv_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpRoot
  have hMkEmpty : st.modelKeys = .empty := hNoAdvEq hNoAdv
  have hInSeeds := hSeedMem seeds hAuthTree
  rcases seedStoredInEnv_singleton_find_or_collision (hAll _ hInSeeds).2 rfl hParse hSing with
    ⟨ci, hFind⟩ | hCol
  · exact singleton_false_collision hRT hInv hOrig hCons hFind rfl hParse hSing
      (hNotRes rt hRT)
      (fun hintTag d₀ pre1 hsing => by
        rw [hMkEmpty, wSingletonToDeclPreWith_eq_plain_of_empty] at hsing
        exact hTypeFalse rt st.blobs hintTag d₀ pre1 hRT hBlobs hsing)
  · exact hCol

/-- **Byte-Tied `Check` `SeedsInhabited` Theorem (`§3.2` / `A2 N1` + `N5`):**
every accepted self-contained `Check` claim yields an authenticated role table `rt`, collector
state `st`, and verified environment `env` with `Nonempty (Ix.Kernel.Model V env)`,
`Ix.Kernel.Consistent env`, and `SeedAllInhabited V rt p st env targetAddr` (storing every
covered constant with `ConstOriginInLoaded rt st ci` and set-theoretic type inhabitation in EVERY
`Model V env`). -/
theorem verify_check_seeds_inhabited (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      (p.advice = [] → st.modelKeys = .empty) ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      SeedAllInhabited V rt p st env
        (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSC
  obtain ⟨_, hdr, pCtx, pTarget, _, rt, st, env, hhdr, _, _, _, hpCtx, _, hpTarget, _,
    _, _, _, _, _, _, hRT, _, _, _, _, hMod, hCons, hSeed, hInv, _, hBlobs, hNoAdvEq, hOrig⟩ :=
    verify_check_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpTarget
  exact ⟨rt, st, env, hRT, hInv, hBlobs, hNoAdvEq, hMod, hCons,
    seedAllInhabited_of_stored V hSeed hOrig⟩

/-- **Byte-Tied `CheckEnv` `SeedsInhabited` Theorem (`§3.2` / `A2 N1` + `N5`):**
every accepted self-contained `CheckEnv` claim yields an authenticated role table `rt`, collector
state `st`, non-empty authenticated seed list `seeds`, and verified environment `env` with
`Nonempty (Ix.Kernel.Model V env)`, `Ix.Kernel.Consistent env`, and `SeedAllInhabited V rt p st env a`
for EVERY `a ∈ seeds`. -/
theorem verify_checkEnv_seeds_inhabited (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      AuthATreeIn p (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds ∧
      seeds ≠ [] ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      (p.advice = [] → st.modelKeys = .empty) ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ a ∈ seeds, SeedAllInhabited V rt p st env a) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSC
  obtain ⟨_, hdr, pCtx, pRoot, _, rt, st, seeds, env, hhdr, _, _, _, hpCtx, _, hpRoot, _,
    _, _, _, _, _, _, hRT, _, hAuthTree, hNe, _, _, hMod, hCons, hAll, hInv, _, hBlobs, hNoAdvEq, hOrig⟩ :=
    verify_checkEnv_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpRoot
  exact ⟨rt, st, seeds, env, hRT, hAuthTree, hNe, hInv, hBlobs, hNoAdvEq, hMod, hCons,
    fun a ha => seedAllInhabited_of_stored V (hAll a ha).2 hOrig⟩

/-- **Byte-Tied Alias-`False` Refutation (`def P : Prop := False; t : P`) on `IxCCAiur.IxVM.verify` (`§3.2`):**
if `IxCCAiur.IxVM.verify p d0..d7 = 1` accepts a self-contained `CheckEnv` claim (`p.advice = []`)
whose authenticated seed tree covers both a zero-level safe non-projection definition `P := False`
(`rawP`, non-reserved) and a singleton constant `t : P` (`rawT`, non-reserved), then
`Blake3CollisionAt rawP ∨ Blake3CollisionAt rawT`. Exercises both `Model.defn_value` (δ) and
`Model.false_empty` through the full byte-tied `singleton_keptIn_of_origin` pipeline. -/
theorem verify_checkEnv_no_alias_False_bytes (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {rawP rawT : ByteList} {pcP pcT : ParsedWConst} {wdP : WDef}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim)
    (hNoAdv : p.advice = [])
    (hSeedsMem : ∀ seeds,
      AuthATreeIn p (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds →
      blake3PureWords rawP ∈ seeds ∧ blake3PureWords rawT ∈ seeds)
    (hParseP : parseWConstantWithRefs rawP = some pcP)
    (hInfoP : pcP.c.info = .defn wdP) (hKindP : wdP.kind = .defn) (hSafeP : wdP.safety = .safe)
    (hLvlsP : wdP.lvls = 0) (hNoProjP : wProjDefnTarget? pcP.c wdP = none)
    (hParseT : parseWConstantWithRefs rawT = some pcT)
    (hSingT : (∃ wd, pcT.c.info = .defn wd) ∨ (∃ a, pcT.c.info = .axio a))
    (hNotResP : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords rawP)) = false)
    (hNotResT : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords rawT)) = false)
    (hValP : ∀ rt blobs hintTag cv₀ val₀ hint pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords rawP) pcP.c (hintOfTag hintTag) blobs =
        some (.defnDecl cv₀ val₀ hint, pre1) →
      val₀ = .const falseName [])
    (hTypeT : ∀ rt blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords rawT) pcT.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const (keyOfAddr rt (blake3PureWords rawP)) []
      | _ => False) :
    Blake3CollisionAt rawP ∨ Blake3CollisionAt rawT := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7) hSC
  obtain ⟨_, hdr, pCtx, pRoot, _, rt, st, seeds, env, hhdr, _, _, _, hpCtx, _, hpRoot, _,
    _, _, _, _, _, _, hRT, _, hAuthTree, _, _, _, hMod, _, hAll, hInv, _, hBlobs, hNoAdvEq, hOrig⟩ :=
    verify_checkEnv_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpRoot
  have hMkEmpty : st.modelKeys = .empty := hNoAdvEq hNoAdv
  obtain ⟨hMemP, hMemT⟩ := hSeedsMem seeds hAuthTree
  rcases seedStoredInEnv_singleton_find_or_collision (hAll _ hMemP).2 rfl hParseP (Or.inl ⟨wdP, hInfoP⟩) with
    ⟨ciP, hFindP⟩ | hColP
  · rcases seedStoredInEnv_singleton_find_or_collision (hAll _ hMemT).2 rfl hParseT hSingT with
      ⟨ciT, hFindT⟩ | hColT
    · have hciPMem := List.mem_of_find?_eq_some hFindP
      have hciTMem := List.mem_of_find?_eq_some hFindT
      rcases singleton_keptIn_of_origin hRT hInv hFindP (hOrig ciP hciPMem) rfl hParseP (Or.inl ⟨wdP, hInfoP⟩) with
        hMatchP | hResP | hColP
      · rcases singleton_keptIn_of_origin hRT hInv hFindT (hOrig ciT hciTMem) rfl hParseT hSingT with
          hMatchT | hResT | hColT
        · obtain ⟨hintTagP, pre1P, cv0P, val0P, ty'P, val'P, hsingP, hciPEq, _, hAnnValP⟩ :=
            declMatchesSingleton_defn_annot hMatchP hInfoP hKindP hSafeP hNoProjP
          rw [hMkEmpty, wSingletonToDeclPreWith_eq_plain_of_empty] at hsingP
          have hlps0P : cv0P.levelParams = [] :=
            wSingletonToDeclPre_defn_lps_nil hInfoP hKindP hSafeP hLvlsP hsingP
          have hval0Eq : val0P = .const falseName [] := hValP rt st.blobs hintTagP cv0P val0P _ pre1P hRT hBlobs hsingP
          rw [hval0Eq] at hAnnValP
          have hval'Eq : val'P = .const falseName [] := rulesAnnot_const_eq hAnnValP
          rw [hciPEq, hval'Eq] at hFindP
          obtain ⟨hintTagT, d0T, pre1T, cv0T, hsingT, hcv0T, _, _, hAnnTyT⟩ :=
            declMatchesSingleton_type_annot hMatchT hSingT
          rw [hMkEmpty, wSingletonToDeclPreWith_eq_plain_of_empty] at hsingT
          have hty0T := hTypeT rt st.blobs hintTagT d0T pre1T hRT hBlobs hsingT
          have hcv0TTy : cv0T.type = .const (keyOfAddr rt (blake3PureWords rawP)) [] := by
            cases d0T with
            | defnDecl cv _ _ => subst hcv0T; exact hty0T
            | thmDecl cv _ => subst hcv0T; exact hty0T
            | opaqueDecl cv _ => subst hcv0T; exact hty0T
            | axiomDecl cv => subst hcv0T; exact hty0T
            | basisDecl _ | indDecl _ _ | quotDecl _ _ => exact False.elim hcv0T
          rw [hcv0TTy] at hAnnTyT
          have hEmpty : IsEmpty (Ix.Kernel.Model V env) :=
            no_model_of_alias_False V hFindP hlps0P hciTMem (rulesAnnot_const_eq hAnnTyT)
          exact False.elim (hEmpty.false hMod.some)
        · rw [hNotResT rt hRT] at hResT; exact nomatch hResT
        · exact Or.inr hColT
      · rw [hNotResP rt hRT] at hResP; exact nomatch hResP
      · exact Or.inl hColP
    · exact Or.inr hColT
  · exact Or.inl hColP

/-! ## Section 6: Binding + Typing Composition (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`) -/

/-- Concrete role-table BLAKE3 collision between a `Binding` run `pB` and a typing run `pT`
sharing the role-table address `bindAddr`. -/
def RoleTableCollisionAt (pB pT : VerifyParams) (bindAddr : DigestWords) : Prop :=
  ∃ rawB rawT : ByteList,
    (bindAddr, rawB) ∈ pB.roles ∧
    (bindAddr, rawT) ∈ pT.roles ∧
    rawB ≠ rawT ∧
    blake3PureWords rawB = bindAddr ∧
    blake3PureWords rawT = bindAddr

/-- **Binding + Self-Contained `Check` Composition (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`):**
given an accepted `Binding` run `(pB, dB)` and an accepted self-contained `Check` run `(pT, dT)`
sharing `bindAddr`, EITHER `RoleTableCollisionAt pB pT bindAddr` OR both runs share the EXACT same
108-role table `rt`, with unconditional `BindingRoleShapes envB`, `PrimEqnEnv envB`,
`PrimEqnEnv envB.eraseThmVals`, native-op validity transport across BOTH `EnvExt envB X` AND
`EnvExtThmBlind envB X` (zero `PrimOpsPreserved`!), full models & consistency for both `envB` and
`envT`, and byte-tied `ConstOriginInLoaded` + `SeedStoredInEnv` for `Check`'s target. -/
theorem verify_binding_and_check_composed (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .check)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let targetAddr := (parseAddrWords (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    BindingSemantic V pB ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩ ∧
    CheckSelfContainedSemantic V pT ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩ ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        SeedStoredInEnv rt pT envT targetAddr) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := dT0) (d1 := dT1) (d2 := dT2) (d3 := dT3)
    (d4 := dT4) (d5 := dT5) (d6 := dT6) (d7 := dT7) hSC
  have hSemB := verify_binding_semantic V hB hKindB
  have hSemT := verify_check_selfContained_semantic V hT hKindT hNoAsm
  refine ⟨hSemB, hSemT, ?_⟩
  obtain ⟨_, hdrB, pSpec, pBind, rtB, stB, _, envB, _, hhdrB, _, _, _, hpSpec, _, _,
    hpBind, _, _, _, hRTB, hallB, _, hallE, _, _, _, _, _, _, _, _, _, hModB, hConsB,
    _, _, hbrS, hpe, hpeE, hPVal, hPValND, hInvB, _, _, _, hOrigB⟩ := hSemB
  obtain ⟨_, hdrT, pCtx, pTarget, _, rtT, stT, envT, hhdrT, _, _, _, hpCtx, _, hpTarget, _,
    _, _, _, _, _, _, hRTT, _, _, _, _, hModT, hConsT, hSeedT, hInvT, _, _, _, hOrigT⟩ := hSemT
  subst hhdrB; subst hpSpec; subst hpBind; subst hhdrT; subst hpCtx; subst hpTarget
  rw [hBindEq] at hRTB
  rcases authRoleTableIn_unique_or_collision hRTB hRTT with rfl | hCol
  · exact Or.inr ⟨rtB, stB, stT, envB, envT, hRTB, hRTT, hallB, hallE, hbrS, hpe, hpeE,
      fun pe => ⟨hPVal pe, hPValND pe⟩,
      fun _ hext pe => verify_binding_primEnableValid_weaken hpe hext pe,
      fun _ hext pe => ⟨verify_binding_primEnableValid_thmBlind_weaken hpeE hext pe,
        verify_binding_primEnableValidND_weaken hpeE hext pe⟩,
      hModB, hConsB, hModT, hConsT, hInvB, hInvT, hOrigB, hOrigT, hSeedT⟩
  · exact Or.inl hCol

/-- **Binding + Self-Contained `CheckEnv` Composition (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`):**
shared-`bindAddr` composition of an accepted `Binding` run and an accepted self-contained
`CheckEnv` run with unconditional native-op transport across `EnvExt` and `EnvExtThmBlind` and
byte-tied provenance for every seed in `seeds`. -/
theorem verify_binding_and_checkEnv_composed (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let rootAddr := (parseAddrWords (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    BindingSemantic V pB ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩ ∧
    CheckEnvSelfContainedSemantic V pT ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩ ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (seeds : List DigestWords) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        AuthATreeIn pT rootAddr seeds ∧
        seeds ≠ [] ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        (∀ a ∈ seeds, SeedStoredInEnv rt pT envT a)) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := dT0) (d1 := dT1) (d2 := dT2) (d3 := dT3)
    (d4 := dT4) (d5 := dT5) (d6 := dT6) (d7 := dT7) hSC
  have hSemB := verify_binding_semantic V hB hKindB
  have hSemT := verify_checkEnv_selfContained_semantic V hT hKindT hNoAsm
  refine ⟨hSemB, hSemT, ?_⟩
  obtain ⟨_, hdrB, pSpec, pBind, rtB, stB, _, envB, _, hhdrB, _, _, _, hpSpec, _, _,
    hpBind, _, _, _, hRTB, hallB, _, hallE, _, _, _, _, _, _, _, _, _, hModB, hConsB,
    _, _, hbrS, hpe, hpeE, hPVal, hPValND, hInvB, _, _, _, hOrigB⟩ := hSemB
  obtain ⟨_, hdrT, pCtx, pRoot, _, rtT, stT, seeds, envT, hhdrT, _, _, _, hpCtx, _, hpRoot, _,
    _, _, _, _, _, _, hRTT, _, hAuthTree, hNe, _, _, hModT, hConsT, hAllT, hInvT, _, _, _, hOrigT⟩ := hSemT
  subst hhdrB; subst hpSpec; subst hpBind; subst hhdrT; subst hpCtx; subst hpRoot
  rw [hBindEq] at hRTB
  rcases authRoleTableIn_unique_or_collision hRTB hRTT with rfl | hCol
  · exact Or.inr ⟨rtB, stB, stT, seeds, envB, envT, hRTB, hRTT, hAuthTree, hNe, hallB, hallE,
      hbrS, hpe, hpeE,
      fun pe => ⟨hPVal pe, hPValND pe⟩,
      fun _ hext pe => verify_binding_primEnableValid_weaken hpe hext pe,
      fun _ hext pe => ⟨verify_binding_primEnableValid_thmBlind_weaken hpeE hext pe,
        verify_binding_primEnableValidND_weaken hpeE hext pe⟩,
      hModB, hConsB, hModT, hConsT, hInvB, hInvT, hOrigB, hOrigT, fun a ha => (hAllT a ha).2⟩
  · exact Or.inl hCol

/-- **Binding + Self-Contained `Eval` Composition (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`):**
shared-`bindAddr` composition of an accepted `Binding` run and an accepted self-contained `Eval`
run with unconditional native-op transport across `EnvExt` and `EnvExtThmBlind`, `DefEq`, model
equality, and monomorphic `GroundedEval`. -/
theorem verify_binding_and_eval_composed (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .eval)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let pIn := parseAddrWords (parseClaimContext (parseClaimHeader pT.claim).rest).rest
    let pOut := parseAddrWords pIn.rest
    BindingSemantic V pB ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩ ∧
    EvalSelfContainedSemantic V pT ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩ ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (envB envT : Env .anon)
        (hsem : EvalSound.EvalPairSemantic envT (keyOfAddr rt pIn.addr) (keyOfAddr rt pOut.addr)),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (Ix.Kernel.Model V envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (Ix.Kernel.Model V envT) ∧
        Ix.Kernel.Consistent envT ∧
        Ix.Kernel.Rules.DefEq envT 0 hsem.vIn hsem.vOut ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci)) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := dT0) (d1 := dT1) (d2 := dT2) (d3 := dT3)
    (d4 := dT4) (d5 := dT5) (d6 := dT6) (d7 := dT7) hSC
  have hSemB := verify_binding_semantic V hB hKindB
  have hSemT := verify_eval_selfContained_semantic V hT hKindT hNoAsm
  refine ⟨hSemB, hSemT, ?_⟩
  obtain ⟨_, hdrB, pSpec, pBind, rtB, stB, _, envB, _, hhdrB, _, _, _, hpSpec, _, _,
    hpBind, _, _, _, hRTB, hallB, _, hallE, _, _, _, _, _, _, _, _, _, hModB, hConsB,
    _, _, hbrS, hpe, hpeE, hPVal, hPValND, hInvB, _, _, _, hOrigB⟩ := hSemB
  obtain ⟨_, hdrT, pCtx, pIn, pOut, _, rtT, stT, envT, hsem, hhdrT, _, _, _, hpCtx, _,
    hpIn, _, hpOut, _, _, _, _, _, _, hRTT, _, _, _, _, _, hModT, hConsT, _, hdef, _, _,
    hInvT, _, _, _, hOrigT⟩ := hSemT
  subst hhdrB; subst hpSpec; subst hpBind; subst hhdrT; subst hpCtx; subst hpIn; subst hpOut
  rw [hBindEq] at hRTB
  rcases authRoleTableIn_unique_or_collision hRTB hRTT with rfl | hCol
  · exact Or.inr ⟨rtB, stB, stT, envB, envT, hsem, hRTB, hRTT, hallB, hallE, hbrS, hpe, hpeE,
      fun pe => ⟨hPVal pe, hPValND pe⟩,
      fun _ hext pe => verify_binding_primEnableValid_weaken hpe hext pe,
      fun _ hext pe => ⟨verify_binding_primEnableValid_thmBlind_weaken hpeE hext pe,
        verify_binding_primEnableValidND_weaken hpeE hext pe⟩,
      hModB, hConsB, hModT, hConsT, hdef, hInvB, hInvT, hOrigB, hOrigT⟩
  · exact Or.inl hCol

/-! ## Section 7: Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.VerifySemantics.keyOfAddr_inj_of_authRoleTable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyOfAddr_inj_of_authRoleTable

/-- info: 'IxCCAiur.IxVM.VerifySemantics.runCertifiedKernelTrie_keptIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms runCertifiedKernelTrie_keptIn

/-- info: 'IxCCAiur.IxVM.VerifySemantics.buildDeclsFromLoaded_decl_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildDeclsFromLoaded_decl_source

/-- info: 'IxCCAiur.IxVM.VerifySemantics.singleton_keptIn_of_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_keptIn_of_origin

/-- info: 'IxCCAiur.IxVM.VerifySemantics.claimStoreFrontier_eq_none_of_claimBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimStoreFrontier_eq_none_of_claimBytes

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

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_binding_primEnableValidND_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_primEnableValidND_weaken

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_binding_primEnableValid_thmBlind_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_primEnableValid_thmBlind_weaken

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_contains_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_contains_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_reveal_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_reveal_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_selfContained_semantic

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verifySelfContainedSemantic_nonempty_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifySelfContainedSemantic_nonempty_env

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_check_no_False_bytes_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_bytes_anyAdvice

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_check_no_False_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_bytes

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_checkEnv_no_False_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_bytes

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_check_seeds_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_seeds_inhabited

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_checkEnv_seeds_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_seeds_inhabited

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_checkEnv_no_alias_False_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_alias_False_bytes

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_binding_and_check_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_composed

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_binding_and_checkEnv_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_checkEnv_composed

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_binding_and_eval_composed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_eval_composed

end IxCCAiur.IxVM.VerifySemantics
