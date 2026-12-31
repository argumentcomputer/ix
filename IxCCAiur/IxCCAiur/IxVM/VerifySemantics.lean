import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.PureSoundness
import IxCCAiur.IxVM.EvalSound
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCCAiur.IxVM.WireLift
import IxCK.Kernel.Units
import IxCK.Kernel.Verify.Inductives.StructWF
import Mathlib.Tactic.Set
import Mathlib.Basic.IsEmpty.Defs

set_option linter.unusedTactic false

/-! # Non-Vacuous Byte-Tied End-to-End Semantic Soundness of `IxCCAiur.IxVM.verify` (`IxCCAiur.IxVM.VerifySemantics`)

Proves non-vacuous, byte-tied semantic theorems directly about the pure verifier
`IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1` (with zero IO placeholders and zero
vacuous `∃ env, KernelModelBundle V env` conclusions satisfiable by `Env.empty`).

## Structure
1. **Radix-trie membership and role-table key injectivity**:
   - `constTrieLookup_insert_mem`, `addrSetContains_insert_mem`, `addrNatLookup_insert_mem`,
     `recsTrieLookup_cons_mem`.
   - `keyOfAddr_isAux_false`: every direct role-table key has `isAux = false`.
   - `addr64Ok_b2m16PureAddr64`, `addressOfAddr64_inj`, and
     `keyOfAddr_inj_of_authRoleTable`: distinct `Addr64Ok` addresses never collide under
     `keyOfAddr rt` for any `AuthRoleTableIn`-authenticated role table.
2. **Store authentication & full self-contained collector invariants (`LoadedEnvInv`)**:
   - `AuthRoleTableIn`, `AuthATreeIn`, `AuthConstStrictIn`, `BlobTrieAuthIn`, `RecsTrieAuthStrict`.
   - `collectStoreFuel_selfContained_authStrict`: proves `st.consts`, `st.blobs`, `st.recsByMajor`,
     `st.assumedSet = .empty`, and root worklist authentication in one unified pass.
3. **Byte-tied Kept-In provenance**:
   - `PinnedBasis`, `Blake3CollisionAt`, `StoredFromDecl`, `DeclFromLoaded`, `ConstOriginInLoaded`,
     `DeclMatchesSingleton`.
   - `runCertifiedKernelTrie_keptIn`: every `ci ∈ env.consts` comes from `StoredFromDecl d ci`
     for some `d ∈ ds` (`Rules.Annot 0 declTy ci.toConstantVal.type` on every singleton decl).
   - `buildDeclsFromLoaded_decl_source` & `singleton_keptIn_of_origin`: for any singleton
     `.defn` (`.defn`/`.thm`/`.opaq`) or `.axio` constant `(addr, raw) ∈ p.consts` stored at
     `env.find? (keyOfAddr rt addr) = some ci`, either `DeclMatchesSingleton` holds (exact
     byte-tied kind, `levelParams`, and `Rules.Annot 0 declTy ci.toConstantVal.type`), or
     `reservedBasisNames.contains (keyOfAddr rt addr) = true` (the 19 pinned basis roles), or
     `Blake3CollisionAt raw` (`∃ raw', raw' ≠ raw ∧ b2m16PureAddr64 raw' = b2m16PureAddr64 raw`).
4. **Non-vacuous stored-seed & claim-bytes frontier semantics (`SeedStoredInEnv`)**:
   - `SeedStoredInEnv`, `not_seedStoredInEnv_empty`, `seedStoredInEnv_env_nonempty`.
   - `ClaimBytesSelfContained` & `claimStoreFrontier_eq_none_of_claimBytes`: discharges
     `claimStoreFrontier p.index d0..d15 = none` purely from `p.claim` bytes without inspecting
     `p.index`.
5. **Per-variant semantic soundness directly on `IxCCAiur.IxVM.verify p d0..d15 = 1`**:
   - `verify_check_selfContained_semantic`, `verify_checkEnv_selfContained_semantic`,
     `verify_eval_selfContained_semantic`, `verify_binding_semantic` (now delivering
     **unconditional** `BindingRoleShapes`, `PrimEqnEnv env`, `PrimEqnEnv env.eraseThmVals`,
     `∀ pe, PrimEnableValid pe env`, and `∀ pe, PrimEnableValidND pe env`), and
     `verify_contains_semantic`.
   - Byte-tied `SeedsInhabited` theorems (`verify_check_seeds_inhabited`,
     `verify_checkEnv_seeds_inhabited`); the run-hashed `no-False` theorems are in
     `IxCCAiur.IxVM.AxiomsTreeSemantics`.
6. **Binding + Typing composition & Unified Dispatch**:
   - `authRoleTableIn_unique_or_collision`, `verify_binding_and_check_composed`,
     `verify_binding_and_checkEnv_composed`, `verify_binding_and_eval_composed`: composes an
     accepted `Binding` proof with an accepted `Check`/`CheckEnv`/`Eval` proof sharing
     `bindingAddr` (either a concrete role-table BLAKE3 collision or identical 108-role `rt`
     + full byte-tied `KeptIn` + unconditional `PrimEnableValid` / `PrimEnableValidND` transport
     across any `EnvExt` or `EnvExtThmBlind` extension `X`, with zero `PrimOpsPreserved` needed).
   - `VerifySelfContainedSemantic`, `verify_selfContained_semantic`, and
     `verifySelfContainedSemantic_nonempty_env`.

## Scope Notes
- `Blake3CollisionAt` and `RoleTableCollisionAt` in this module compare raw `Wire.ByteList`s
  (whose entries are unbounded `Nat`s while `b2m16PureAddr64` hashes `UInt8.ofNat`, mod 256,
  making `Blake3CollisionAt` trivially provable on any non-empty `ByteList`). Those internal
  `ByteList` lemmas are retired as consumer-facing headlines; for **run-hashed `ByteArray`
  collision escapes** (`ClaimBytesCollision`, `RoleTableBytesCollision`, `ConstBytesCollision`
  with finite `BlockProjImageIn`, `GenuineRoleTableCollisionAt`) under `PartitionGlue.ParamsByteListOk p`
  (discharged automatically at the compiled-circuit level by `IxVMCertChain.paramsByteListOk_toPureVerifyParams`),
  see **`IxCCAiur.IxVM.AxiomsTreeSemantics`** and **`IxCCAiur.IxVM.ConsistencyCorollary`**.
- `DeclMatchesSingleton` ties singleton `.defn` (`.defn`/`.thm`/`.opaq`) and `.axio` constants
  at the `Rules.Annot` level; inductive/mutual blocks are tied by name, kind, and authenticated
  block projection provenance (`IndBlockMemberOrigin` / `LoadedBlockProjOrigin`). -/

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

theorem addr64Eq_refl (a : Addr64) : addr64Eq a a = true := by
  cases a
  simp [addr64Eq, digestWordsEq_refl]

private theorem constBucketLookup_insert_mem (k k' : Addr64) (v' : LoadedConst) :
    ∀ (es : ConstBucket) {lc : LoadedConst},
      constBucketLookup k (constBucketInsert k' v' es) = some lc →
      (k = k' ∧ lc = v') ∨ constBucketLookup k es = some lc
  | .nil, _, h => by
    unfold constBucketInsert constBucketLookup at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h
      cases h
      exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold constBucketInsert at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h
        cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h
        exact Or.inr h
      | false =>
        rw [h2] at h
        exact constBucketLookup_insert_mem k k' v' rest h

private def constTrieDescendRem (rk : RadixKey) : Nat → ConstTrie → ConstTrie
  | 0, t => t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => constTrieDescendRem rk rem c0
      | .q1 => constTrieDescendRem rk rem c1
      | .q2 => constTrieDescendRem rk rem c2
      | .q3 => constTrieDescendRem rk rem c3
    | _ => t

private theorem constTriePick_eq (c : Nat) (t : ConstTrie) :
    constTriePick c t =
      match t with
      | .branch c0 c1 c2 c3 =>
        match quadOfCrumb c with
        | .q0 => c0 | .q1 => c1 | .q2 => c2 | .q3 => c3
      | _ => t := by
  cases t with
  | empty | leaf _ _ | bucket _ => rfl
  | branch _ _ _ _ =>
    match c with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem constTrieDescendRem_nonBranch (rk : RadixKey) :
    ∀ (rem : Nat) (t : ConstTrie),
      (match t with | .branch .. => False | _ => True) →
      constTrieDescendRem rk rem t = t
  | 0, _, _ => rfl
  | _ + 1, .empty, _ | _ + 1, .leaf _ _, _ | _ + 1, .bucket _, _ => rfl
  | _ + 1, .branch .., h => False.elim h

private theorem constTriePick_step (rk : RadixKey) (rem c : Nat) (t : ConstTrie)
    (hc : radixKeyQuadAtRem rk rem = quadOfCrumb c) :
    constTrieDescendRem rk (rem + 1) t = constTrieDescendRem rk rem (constTriePick c t) := by
  cases t with
  | empty | leaf _ _ | bucket _ =>
    simp only [constTriePick, constTrieDescendRem]
    exact (constTrieDescendRem_nonBranch rk rem _ trivial).symm
  | branch c0 c1 c2 c3 =>
    simp only [constTrieDescendRem, hc, constTriePick_eq]
    cases quadOfCrumb c <;> rfl

private theorem constTrieLookupAux_eq_descendRem (k : Addr64) (t : ConstTrie) :
    constTrieLookupAux k.lo.w0 t = constTrieDescendRem (mkRadixKey k) 6 t := by
  rw [constTriePick_step _ 5 _ _ rfl,
      constTriePick_step _ 4 _ _ rfl,
      constTriePick_step _ 3 _ _ rfl,
      constTriePick_step _ 2 _ _ rfl]
  unfold constTrieLookupAux
  dsimp only
  cases ht4 : constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c3
      (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c2
        (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c1
          (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (constTrieDescendRem_nonBranch _ 2 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [constTriePick_step _ 1 _ _ rfl, constTriePick_step _ 0 _ _ rfl]
    rfl

private theorem constTrieLookup_eq_descendRem (t : ConstTrie) (k : Addr64) :
    constTrieLookup t k = constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) 6 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold constTrieLookup
    rw [constTrieLookupAux_eq_descendRem]

private theorem constTrieSplitLeaf_mem
    (k k' ek : Addr64) (v' ev : LoadedConst) :
    ∀ (rem : Nat) {lc : LoadedConst},
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = some lc →
      (k = k' ∧ lc = v') ∨ constTrieLookupLeaf (.leaf ek ev) k = some lc
  | 0, _, h => by
    simp only [constTrieSplitLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf, constBucketLookup] at h
    cases h1 : addr64Eq k' k with
    | true => rw [h1] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true => rw [h2] at h; cases h; exact Or.inr (by simp only [constTrieLookupLeaf, h2])
  | rem + 1, _, h => by
    unfold constTrieSplitLeaf at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', heq, constTrieDescendRem, hq] at h
    all_goals
      first
      | exact constTrieSplitLeaf_mem k k' ek v' ev rem h
      | (rw [constTrieDescendRem_nonBranch _ rem .empty trivial] at h; exact nomatch h)
      | (rw [constTrieDescendRem_nonBranch _ rem (.leaf ek ev) trivial] at h; exact Or.inr h)
      | (rw [constTrieDescendRem_nonBranch _ rem (.leaf k' v') trivial] at h
         simp only [constTrieLookupLeaf] at h
         cases h1 : addr64Eq k' k with
         | false => rw [h1] at h; exact nomatch h
         | true => rw [h1] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, rfl⟩)

private theorem constTrieDescendRem_insertAux_mem
    (k k' : Addr64) (v' : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie) {lc : LoadedConst},
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieInsertAux (mkRadixKey k') v' rem t)) k = some lc →
      (k = k' ∧ lc = v') ∨ constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem t) k = some lc
  | 0, .empty, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | 0, .leaf ek ev, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      simp only [constTrieLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      simp only [constTrieLookupLeaf, constBucketLookup] at h
      cases h2 : addr64Eq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : addr64Eq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true =>
          rw [h3] at h; cases h
          exact Or.inr (by simp only [constTrieDescendRem, constTrieLookupLeaf, h3])
  | 0, .bucket es, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf] at h ⊢
    exact constBucketLookup_insert_mem k k' v' es h
  | 0, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, .empty, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey] at h
    rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf k' v') trivial] at h
    simp only [constTrieLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | rem + 1, .leaf ek ev, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [constTrieLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
      exact constTrieSplitLeaf_mem k k' ek v' ev (rem + 1) h
  | rem + 1, .bucket es, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey] at h
    rw [constTrieDescendRem_nonBranch _ (rem + 1) _ trivial] at h
    rw [constTrieDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [constTrieLookupLeaf] at h ⊢
    exact constBucketLookup_insert_mem k k' v' es h
  | rem + 1, .branch c0 c1 c2 c3, _, h => by
    unfold constTrieInsertAux at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', constTrieDescendRem, hq] at h ⊢
    all_goals
      first
      | exact constTrieDescendRem_insertAux_mem k k' v' rem _ h
      | exact Or.inr h

theorem constTrieLookup_insert_mem (t : ConstTrie) (k k' : Addr64) (v' : LoadedConst)
    {lc : LoadedConst}
    (h : constTrieLookup (constTrieInsert t k' v') k = some lc) :
    (k = k' ∧ lc = v') ∨ constTrieLookup t k = some lc := by
  cases t with
  | empty =>
    unfold constTrieInsert constTrieLookup constTrieLookupLeaf at h
    dsimp only at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 6 (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 6 (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 6 (.bucket es) h

private theorem addrNatBucketLookup_insert_ne_zero (k k' : Addr64) (v' : Nat) :
    ∀ (es : AddrNatBucket),
      addrNatBucketLookup k (addrNatBucketInsert k' v' es) ≠ 0 →
      k = k' ∨ addrNatBucketLookup k es ≠ 0
  | .nil, h => by
    unfold addrNatBucketInsert addrNatBucketLookup at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact absurd rfl h
    | true => exact Or.inl (addr64Eq_eq_true heq).symm
  | .cons ek ev rest, h => by
    unfold addrNatBucketInsert at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        exact Or.inl ((addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1))
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h
        exact Or.inr h
      | false =>
        rw [h2] at h
        exact addrNatBucketLookup_insert_ne_zero k k' v' rest h

def addrNatDescendRem (rk : RadixKey) : Nat → AddrNatTrie → AddrNatTrie
  | 0, t => t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => addrNatDescendRem rk rem c0
      | .q1 => addrNatDescendRem rk rem c1
      | .q2 => addrNatDescendRem rk rem c2
      | .q3 => addrNatDescendRem rk rem c3
    | _ => t

private theorem addrNatPick_eq (c : Nat) (t : AddrNatTrie) :
    addrNatPick c t =
      match t with
      | .branch c0 c1 c2 c3 =>
        match quadOfCrumb c with
        | .q0 => c0 | .q1 => c1 | .q2 => c2 | .q3 => c3
      | _ => t := by
  cases t with
  | empty | leaf _ _ | bucket _ => rfl
  | branch _ _ _ _ =>
    match c with
    | 0 | 1 | 2 | _ + 3 => rfl

theorem addrNatDescendRem_nonBranch (rk : RadixKey) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      (match t with | .branch .. => False | _ => True) →
      addrNatDescendRem rk rem t = t
  | 0, _, _ => rfl
  | _ + 1, .empty, _ | _ + 1, .leaf _ _, _ | _ + 1, .bucket _, _ => rfl
  | _ + 1, .branch .., h => False.elim h

private theorem addrNatPick_step (rk : RadixKey) (rem c : Nat) (t : AddrNatTrie)
    (hc : radixKeyQuadAtRem rk rem = quadOfCrumb c) :
    addrNatDescendRem rk (rem + 1) t = addrNatDescendRem rk rem (addrNatPick c t) := by
  cases t with
  | empty | leaf _ _ | bucket _ =>
    simp only [addrNatPick, addrNatDescendRem]
    exact (addrNatDescendRem_nonBranch rk rem _ trivial).symm
  | branch c0 c1 c2 c3 =>
    simp only [addrNatDescendRem, hc, addrNatPick_eq]
    cases quadOfCrumb c <;> rfl

theorem addrNatLookupAux_eq_descendRem (k : Addr64) (t : AddrNatTrie) :
    addrNatLookupAux k.lo.w0 t = addrNatDescendRem (mkRadixKey k) 6 t := by
  rw [addrNatPick_step _ 5 _ _ rfl,
      addrNatPick_step _ 4 _ _ rfl,
      addrNatPick_step _ 3 _ _ rfl,
      addrNatPick_step _ 2 _ _ rfl]
  unfold addrNatLookupAux
  dsimp only
  cases ht4 : addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c3
      (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c2
        (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c1
          (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (addrNatDescendRem_nonBranch _ 2 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [addrNatPick_step _ 1 _ _ rfl, addrNatPick_step _ 0 _ _ rfl]
    rfl

theorem addrNatLookup_eq_descendRem (t : AddrNatTrie) (k : Addr64) :
    addrNatLookup t k = addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) 6 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold addrNatLookup
    rw [addrNatLookupAux_eq_descendRem]

private theorem addrNatSplitLeaf_ne_zero
    (k k' ek : Addr64) (v' ev : Nat) :
    ∀ (rem : Nat),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k ≠ 0 →
      k = k' ∨ addrNatLookupLeaf (.leaf ek ev) k ≠ 0
  | 0, h => by
    simp only [addrNatSplitLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf, addrNatBucketLookup] at h
    cases h1 : addr64Eq k' k with
    | true => exact Or.inl (addr64Eq_eq_true h1).symm
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact absurd rfl h
      | true => rw [h2] at h; exact Or.inr (by simp only [addrNatLookupLeaf, h2]; exact h)
  | rem + 1, h => by
    unfold addrNatSplitLeaf at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', heq, addrNatDescendRem, hq] at h
    all_goals
      first
      | exact addrNatSplitLeaf_ne_zero k k' ek v' ev rem h
      | (rw [addrNatDescendRem_nonBranch _ rem (.leaf ek ev) trivial] at h; exact Or.inr h)
      | (rw [addrNatDescendRem_nonBranch _ rem .empty trivial] at h; exact absurd rfl h)
      | (rw [addrNatDescendRem_nonBranch _ rem (.leaf k' v') trivial] at h;
         simp only [addrNatLookupLeaf] at h;
         cases h1 : addr64Eq k' k with
         | false => rw [h1] at h; exact absurd rfl h
         | true => exact Or.inl (addr64Eq_eq_true h1).symm)

private theorem addrNatDescendRem_insertAux_ne_zero
    (k k' : Addr64) (v' : Nat) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatInsertAux (mkRadixKey k') v' rem t)) k ≠ 0 →
      k = k' ∨ addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem t) k ≠ 0
  | 0, .empty, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact absurd rfl h
    | true => exact Or.inl (addr64Eq_eq_true heq).symm
  | 0, .leaf ek ev, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; simp only [addrNatLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact absurd rfl h
      | true => exact Or.inl ((addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1))
    | false =>
      rw [h1] at h; simp only [addrNatLookupLeaf, addrNatBucketLookup] at h
      cases h2 : addr64Eq k' k with
      | true => exact Or.inl (addr64Eq_eq_true h2).symm
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : addr64Eq ek k with
        | false => rw [h3] at h; exact absurd rfl h
        | true =>
          rw [h3] at h
          exact Or.inr (by simp only [addrNatDescendRem, addrNatLookupLeaf, h3]; exact h)
  | 0, .bucket es, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf] at h
    simp only [addrNatDescendRem, addrNatLookupLeaf]
    exact addrNatBucketLookup_insert_ne_zero k k' v' es h
  | 0, .branch _ _ _ _, h => Or.inr h
  | rem + 1, .empty, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey] at h
    rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf k' v') trivial] at h
    simp only [addrNatLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact absurd rfl h
    | true => exact Or.inl (addr64Eq_eq_true heq).symm
  | rem + 1, .leaf ek ev, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [addrNatLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact absurd rfl h
      | true => exact Or.inl ((addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1))
    | false =>
      rw [h1] at h; dsimp only at h
      rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
      exact addrNatSplitLeaf_ne_zero k k' ek v' ev (rem + 1) h
  | rem + 1, .bucket es, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey] at h
    rw [addrNatDescendRem_nonBranch _ (rem + 1) _ trivial] at h
    rw [addrNatDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [addrNatLookupLeaf] at h ⊢
    exact addrNatBucketLookup_insert_ne_zero k k' v' es h
  | rem + 1, .branch c0 c1 c2 c3, h => by
    unfold addrNatInsertAux at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', addrNatDescendRem, hq] at h ⊢
    all_goals
      first
      | exact addrNatDescendRem_insertAux_ne_zero k k' v' rem _ h
      | exact Or.inr h

theorem addrSetContains_insert_mem (t : AddrNatTrie) (k k' : Addr64)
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
      unfold addrNatInsert addrNatLookup addrNatLookupLeaf at hne
      dsimp only at hne
      cases heq : addr64Eq k' k with
      | false => rw [heq] at hne; exact absurd rfl hne
      | true => exact Or.inl (addr64Eq_eq_true heq).symm
    | leaf ek ev =>
      rw [addrNatLookup_eq_descendRem] at hne ⊢
      exact addrNatDescendRem_insertAux_ne_zero k k' 1 6 (.leaf ek ev) hne
    | branch c0 c1 c2 c3 =>
      rw [addrNatLookup_eq_descendRem] at hne ⊢
      exact addrNatDescendRem_insertAux_ne_zero k k' 1 6 (.branch c0 c1 c2 c3) hne
    | bucket es =>
      rw [addrNatLookup_eq_descendRem] at hne ⊢
      exact addrNatDescendRem_insertAux_ne_zero k k' 1 6 (.bucket es) hne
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
    ∀ (xs : List Addr64) (a : Addr64) (b : Bool),
      WorkItem.exit a b ∉ mkWorkItems enf xs
  | [], _, _, h => nomatch h
  | _ :: tl, a, b, h => by
    unfold mkWorkItems at h
    cases h with
    | tail _ hrest => exact not_exit_mem_mkWorkItems enf tl a b hrest

private theorem not_exit_mem_mkAssumedWorkItems :
    ∀ (xs : List Addr64) (a : Addr64) (b : Bool),
      WorkItem.exit a b ∉ mkAssumedWorkItems xs
  | [], _, _, h => nomatch h
  | _ :: tl, a, b, h => by
    unfold mkAssumedWorkItems at h
    cases h with
    | tail _ hrest => exact not_exit_mem_mkAssumedWorkItems tl a b hrest

/-! ### Exact Radix Membership (`AddrNatTrie`, `AddrModelTrie`, `RecsTrie`) & Model-Key Isolation -/

private theorem addrNatBucketLookup_insert_eq (k k' : Addr64) (v' v : Nat) (hv : v ≠ 0) :
    ∀ (es : AddrNatBucket),
      addrNatBucketLookup k (addrNatBucketInsert k' v' es) = v →
      (k = k' ∧ v = v') ∨ addrNatBucketLookup k es = v
  | .nil, h => by
    unfold addrNatBucketInsert addrNatBucketLookup at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, h.symm⟩
  | .cons ek ev rest, h => by
    unfold addrNatBucketInsert at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), h.symm⟩
      | false =>
        rw [h2] at h; exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold addrNatBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true => rw [h2] at h; exact Or.inr h
      | false =>
        rw [h2] at h
        exact addrNatBucketLookup_insert_eq k k' v' v hv rest h

private theorem addrNatSplitLeaf_eq
    (k k' ek : Addr64) (v' ev v : Nat) (hv : v ≠ 0) :
    ∀ (rem : Nat),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = v →
      (k = k' ∧ v = v') ∨ addrNatLookupLeaf (.leaf ek ev) k = v
  | 0, h => by
    simp only [addrNatSplitLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf, addrNatBucketLookup] at h
    cases h1 : addr64Eq k' k with
    | true => rw [h1] at h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, h.symm⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact absurd h.symm hv
      | true => rw [h2] at h; exact Or.inr (by simp only [addrNatLookupLeaf, h2]; exact h)
  | rem + 1, h => by
    unfold addrNatSplitLeaf at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', heq, addrNatDescendRem, hq] at h
    all_goals
      first
      | exact addrNatSplitLeaf_eq k k' ek v' ev v hv rem h
      | (rw [addrNatDescendRem_nonBranch _ rem (.leaf ek ev) trivial] at h; exact Or.inr h)
      | (rw [addrNatDescendRem_nonBranch _ rem .empty trivial] at h; exact absurd h.symm hv)
      | (rw [addrNatDescendRem_nonBranch _ rem (.leaf k' v') trivial] at h;
         simp only [addrNatLookupLeaf] at h;
         cases h1 : addr64Eq k' k with
         | false => rw [h1] at h; exact absurd h.symm hv
         | true => rw [h1] at h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, h.symm⟩)

private theorem addrNatDescendRem_insertAux_eq
    (k k' : Addr64) (v' v : Nat) (hv : v ≠ 0) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatInsertAux (mkRadixKey k') v' rem t)) k = v →
      (k = k' ∧ v = v') ∨ addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem t) k = v
  | 0, .empty, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, h.symm⟩
  | 0, .leaf ek ev, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; simp only [addrNatLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact absurd h.symm hv
      | true =>
        rw [h2] at h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), h.symm⟩
    | false =>
      rw [h1] at h; simp only [addrNatLookupLeaf, addrNatBucketLookup] at h
      cases h2 : addr64Eq k' k with
      | true => rw [h2] at h; exact Or.inl ⟨(addr64Eq_eq_true h2).symm, h.symm⟩
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : addr64Eq ek k with
        | false => rw [h3] at h; exact absurd h.symm hv
        | true => rw [h3] at h; exact Or.inr (by simp only [addrNatDescendRem, addrNatLookupLeaf, h3]; exact h)
  | 0, .bucket es, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf] at h
    simp only [addrNatDescendRem, addrNatLookupLeaf]
    exact addrNatBucketLookup_insert_eq k k' v' v hv es h
  | 0, .branch _ _ _ _, h => Or.inr h
  | rem + 1, .empty, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey] at h
    rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf k' v') trivial] at h
    simp only [addrNatLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, h.symm⟩
  | rem + 1, .leaf ek ev, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [addrNatLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact absurd h.symm hv
      | true =>
        rw [h2] at h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), h.symm⟩
    | false =>
      rw [h1] at h; dsimp only at h
      rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
      exact addrNatSplitLeaf_eq k k' ek v' ev v hv (rem + 1) h
  | rem + 1, .bucket es, h => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey] at h
    rw [addrNatDescendRem_nonBranch _ (rem + 1) _ trivial] at h
    rw [addrNatDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [addrNatLookupLeaf] at h ⊢
    exact addrNatBucketLookup_insert_eq k k' v' v hv es h
  | rem + 1, .branch c0 c1 c2 c3, h => by
    unfold addrNatInsertAux at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', addrNatDescendRem, hq] at h ⊢
    all_goals
      first
      | exact addrNatDescendRem_insertAux_eq k k' v' v hv rem _ h
      | exact Or.inr h

theorem addrNatLookup_insert_mem (t : AddrNatTrie) (k k' : Addr64) (v' v : Nat) (hv : v ≠ 0)
    (h : addrNatLookup (addrNatInsert t k' v') k = v) :
    (k = k' ∧ v = v') ∨ addrNatLookup t k = v := by
  cases t with
  | empty =>
    unfold addrNatInsert addrNatLookup addrNatLookupLeaf at h; dsimp only at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact absurd h.symm hv
    | true => rw [heq] at h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, h.symm⟩
  | leaf ek ev =>
    rw [addrNatLookup_eq_descendRem] at h ⊢
    exact addrNatDescendRem_insertAux_eq k k' v' v hv 6 (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [addrNatLookup_eq_descendRem] at h ⊢
    exact addrNatDescendRem_insertAux_eq k k' v' v hv 6 (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [addrNatLookup_eq_descendRem] at h ⊢
    exact addrNatDescendRem_insertAux_eq k k' v' v hv 6 (.bucket es) h

private theorem recsBucketLookup_cons_mem (k k' : Addr64) (lc' : LoadedConst) :
    ∀ (es : RecsBucket) {lc : LoadedConst},
      lc ∈ recsBucketLookup k (recsBucketCons k' lc' es) →
      (k = k' ∧ lc = lc') ∨ lc ∈ recsBucketLookup k es
  | .nil, _, h => by
    unfold recsBucketCons recsBucketLookup at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | .cons ek ev rest, _, h => by
    unfold recsBucketCons at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold recsBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
        | tail _ hm => exact Or.inr hm
      | false => rw [h2] at h; exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold recsBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true => rw [h2] at h; exact Or.inr h
      | false => rw [h2] at h; exact recsBucketLookup_cons_mem k k' lc' rest h

private theorem recsTrieLookupAux_consAux_mem
    (k k' : Addr64) (lc' : LoadedConst) (r r' : SplitRadix6) :
    ∀ (rem depth : Nat) (t : RecsTrie) {lc : LoadedConst},
      lc ∈ recsTrieLookupAux k r depth (recsTrieConsAux k' lc' r' rem depth t) →
      (k = k' ∧ lc = lc') ∨ lc ∈ recsTrieLookupAux k r depth t
  | 0, _, .empty, _, h => by
    unfold recsTrieConsAux recsTrieLookupAux at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | 0, _, .leaf ek ev, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold recsTrieLookupAux at h ⊢
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
        | tail _ hm => exact Or.inr hm
    | false =>
      rw [h1] at h; dsimp only at h
      unfold recsTrieLookupAux recsBucketLookup at h
      cases h2 : addr64Eq k' k with
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(addr64Eq_eq_true h2).symm, rfl⟩
        | tail _ hm => exact nomatch hm
      | false =>
        rw [h2] at h; dsimp only at h
        unfold recsBucketLookup at h
        cases h3 : addr64Eq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true => rw [h3] at h; exact Or.inr (by unfold recsTrieLookupAux; rw [h3]; exact h)
  | 0, _, .bucket es, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    unfold recsTrieLookupAux at h ⊢
    exact recsBucketLookup_cons_mem k k' lc' es h
  | 0, _, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, _, .empty, _, h => by
    unfold recsTrieConsAux recsTrieLookupAux at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | rem + 1, depth, .leaf ek ev, _, h => by
    unfold recsTrieConsAux at h; dsimp only at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold recsTrieLookupAux at h ⊢
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; dsimp only at h
        cases h with
        | head => exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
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
           · cases heqQ : quadAt (splitRadix6Fast ek.lo.w0) depth <;> rw [heqQ] at hOld <;>
               dsimp only [recsTrieLookupAux] at hOld ⊢ <;>
               (first | exact Or.inr hOld | exact nomatch hOld))
        | (cases heqQ : quadAt (splitRadix6Fast ek.lo.w0) depth <;> rw [heqQ] at h <;>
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

private theorem recsTrieLookup_eq_aux (t : RecsTrie) (k : Addr64) :
    recsTrieLookup t k = recsTrieLookupAux k (splitRadix6Fast k.lo.w0) 0 t := by
  cases t <;> rfl

theorem recsTrieLookup_cons_mem (t : RecsTrie) (k k' : Addr64) (lc' : LoadedConst)
    {lc : LoadedConst} (h : lc ∈ recsTrieLookup (recsTrieCons t k' lc') k) :
    (k = k' ∧ lc = lc') ∨ lc ∈ recsTrieLookup t k := by
  cases t with
  | empty =>
    unfold recsTrieCons recsTrieLookup at h; dsimp only at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true =>
      rw [heq] at h; dsimp only at h
      cases h with
      | head => exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
      | tail _ hm => exact nomatch hm
  | leaf ek ev =>
    rw [recsTrieLookup_eq_aux] at h ⊢
    exact recsTrieLookupAux_consAux_mem k k' lc' (splitRadix6Fast k.lo.w0) (splitRadix6Fast k'.lo.w0) 6 0
      (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [recsTrieLookup_eq_aux] at h ⊢
    exact recsTrieLookupAux_consAux_mem k k' lc' (splitRadix6Fast k.lo.w0) (splitRadix6Fast k'.lo.w0) 6 0
      (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [recsTrieLookup_eq_aux] at h ⊢
    exact recsTrieLookupAux_consAux_mem k k' lc' (splitRadix6Fast k.lo.w0) (splitRadix6Fast k'.lo.w0) 6 0
      (.bucket es) h

theorem keyOfAddr_isAux_false (rt : WRoleTable) (a : Addr64) :
    (keyOfAddr rt a).isAux = false := by
  unfold keyOfAddr
  cases lookupRoleByAddr rt a <;> rfl

/-! ### `Addr64Ok` for `b2m16PureAddr64` and Role-Table Key Injectivity -/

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
    DigestWordsOk (parseAddrWords s).addr ∧ ByteListOk (parseAddrWords s).rest := by
  obtain ⟨hw0, hr0⟩ := popWordLE_bounds hs
  obtain ⟨hw1, hr1⟩ := popWordLE_bounds hr0
  obtain ⟨hw2, hr2⟩ := popWordLE_bounds hr1
  obtain ⟨hw3, hr3⟩ := popWordLE_bounds hr2
  obtain ⟨hw4, hr4⟩ := popWordLE_bounds hr3
  obtain ⟨hw5, hr5⟩ := popWordLE_bounds hr4
  obtain ⟨hw6, hr6⟩ := popWordLE_bounds hr5
  obtain ⟨hw7, hr7⟩ := popWordLE_bounds hr6
  unfold parseAddrWords
  dsimp only
  split
  · exact ⟨⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩, hr7⟩
  · exact ⟨WireLift.digestWordsOk_zero, hs⟩

theorem addr64Ok_parseAddr64 {s : ByteList} (hs : ByteListOk s) :
    Addr64Ok (parseAddr64 s).addr := by
  obtain ⟨hLo, hrLo⟩ := digestWordsOk_parseAddrWords hs
  obtain ⟨hHi, _⟩ := digestWordsOk_parseAddrWords hrLo
  unfold parseAddr64
  dsimp only
  split
  · exact WireLift.addr64Ok_zero
  · split
    · exact WireLift.addr64Ok_zero
    · exact ⟨hLo, hHi⟩

theorem addressOfAddr64_inj {a b : Addr64}
    (ha : Addr64Ok a) (hb : Addr64Ok b)
    (heq : addressOfAddr64 a = addressOfAddr64 b) : a = b := by
  rw [← addr64OfAddress_ofAddr64 ha, ← addr64OfAddress_ofAddr64 hb, heq]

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
        · exact ⟨{ roleIdx := (parseU8 s).val, addr := (parseAddr64 (parseU8 s).rest).addr },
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

/-- A role table at `addr` is present in `p.roles` (keyed by `addr.lo`), `B2M16`-authenticated
against all 64 bytes `addr`, parsed exactly by `parseWRoleTableExact`, and passes `checkWRoleTable`. -/
def AuthRoleTableIn (p : VerifyParams) (addr : Addr64) (rt : WRoleTable) : Prop :=
  ∃ raw : ByteList,
    (addr.lo, raw) ∈ p.roles ∧
    b2m16PureAddr64 raw = addr ∧
    parseWRoleTableExact raw = some rt ∧
    checkWRoleTable rt = true

/-- **Role-table key injectivity:** for any authenticated role table `rt`, distinct
`Addr64Ok` addresses (in particular any BLAKE3 digests) never map to the same kernel key. -/
theorem keyOfAddr_inj_of_authRoleTable {p : VerifyParams} {rAddr : Addr64} {rt : WRoleTable}
    (hRT : AuthRoleTableIn p rAddr rt)
    {a₁ a₂ : Addr64} (h1 : Addr64Ok a₁) (h2 : Addr64Ok a₂)
    (heq : keyOfAddr rt a₁ = keyOfAddr rt a₂) : a₁ = a₂ := by
  obtain ⟨raw, _, _, hp, _⟩ := hRT
  obtain ⟨hasc, hbyAddr⟩ := parseWRoleTableExact_byAddr_mem hp
  unfold keyOfAddr at heq
  cases hl1 : lookupRoleByAddr rt a₁ with
  | none =>
    cases hl2 : lookupRoleByAddr rt a₂ with
    | none =>
      rw [hl1, hl2] at heq
      exact addressOfAddr64_inj h1 h2 (Key.id.inj heq)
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
theorem authRoleTableIn_unique_or_collision {pB pT : VerifyParams} {bindAddr : Addr64}
    {rtB rtT : WRoleTable}
    (hB : AuthRoleTableIn pB bindAddr rtB) (hT : AuthRoleTableIn pT bindAddr rtT) :
    rtB = rtT ∨
    (∃ rawB rawT : ByteList,
      (bindAddr.lo, rawB) ∈ pB.roles ∧
      (bindAddr.lo, rawT) ∈ pT.roles ∧
      rawB ≠ rawT ∧
      b2m16PureAddr64 rawB = bindAddr ∧
      b2m16PureAddr64 rawT = bindAddr) := by
  obtain ⟨rawB, hmemB, hhashB, hpB, _⟩ := hB
  obtain ⟨rawT, hmemT, hhashT, hpT, _⟩ := hT
  by_cases hraw : rawB = rawT
  · subst hraw
    rw [hpB] at hpT
    exact Or.inl (Option.some.inj hpT)
  · exact Or.inr ⟨rawB, rawT, hmemB, hmemT, hraw, hhashB, hhashT⟩

/-- An `AssumptionTree` rooted at `root` is present in `p.trees` (keyed by `root.lo`), carries
the `0xE2` (`226`) tag, parses completely under `parseATreeBodyPure wireParseFuel`, Merkle-hashes
to `root`, and has leaf addresses `leaves`. -/
def AuthATreeIn (p : VerifyParams) (root : Addr64) (leaves : List Addr64) : Prop :=
  ∃ raw body : ByteList,
    (root.lo, raw) ∈ p.trees ∧
    raw = .cons 226 body ∧
    let parsed := parseATreeBodyPure wireParseFuel body
    parsed.ok = true ∧
    parsed.rest = .nil ∧
    parsed.rootHash = root ∧
    addr64ListToList parsed.leaves = leaves

/-- A constant record at `addr` is present in `p.consts` (keyed by `addr.lo`), `B2M16`-authenticated
against all 64 bytes `addr`, and parses under `parseWConstantWithRefs`. -/
def AuthConstStrictIn (p : VerifyParams) (addr : Addr64) : Prop :=
  ∃ raw pc,
    (addr.lo, raw) ∈ p.consts ∧
    b2m16PureAddr64 raw = addr ∧
    parseWConstantWithRefs raw = some pc

theorem loadRoleTableStore_sound {p : VerifyParams} {addr : Addr64} {rt : WRoleTable}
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

theorem loadAssumptionTreeStore_sound {p : VerifyParams} {root : Addr64}
    {res : ParseATreeLoad}
    (h : loadAssumptionTreeStore p.index root = res) (hok : res.ok = true) :
    AuthATreeIn p root (addr64ListToList res.leaves) := by
  unfold loadAssumptionTreeStore Store.readTree at h
  cases hlk : keyBlobTrieLookup p.index.trees root.lo with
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
            cases hroot : addr64Eq parsed.rootHash root with
            | false => rw [hroot] at h; subst h; exact nomatch hok
            | true =>
              rw [hroot] at h
              subst h
              exact ⟨.cons 226 body, body, hmem, rfl, hpok, hprest, addr64Eq_eq_true hroot, rfl⟩

theorem axiomsTreeOkStore_sound {p : VerifyParams} {axAddr : Addr64}
    (h : axiomsTreeOkStore p.index true axAddr = true) :
    ∃ axLeaves, AuthATreeIn p axAddr axLeaves := by
  unfold axiomsTreeOkStore at h
  exact ⟨addr64ListToList (loadAssumptionTreeStore p.index axAddr).leaves,
    loadAssumptionTreeStore_sound rfl h⟩

def AuthConstStore (s : Store) (addr : Addr64) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc

def AuthConstStoreEq (s : Store) (addr : Addr64) (c : WConstant) : Prop :=
  ∃ raw pc, s.readConst addr = some raw ∧ parseWConstantWithRefs raw = some pc ∧ pc.c = c

def ConstTrieAuthStrict (s : Store) (t : ConstTrie) : Prop :=
  ∀ addr lc, constTrieLookup t addr = some lc → AuthConstStoreEq s addr lc.c

def BlobTrieAuthStrict (s : Store) (t : BlobTrie) : Prop :=
  ∀ addr bs, blobTrieLookup t addr = some bs → s.readBlob addr = some bs

/-- Every literal blob loaded in `t` is present in `p.blobs` and BLAKE3-authenticated against
its lookup key. -/
def BlobTrieAuthIn (p : VerifyParams) (t : BlobTrie) : Prop :=
  ∀ addr bs, blobTrieLookup t addr = some bs → (addr.lo, bs) ∈ p.blobs ∧ b2m16PureAddr64 bs = addr

def RecsTrieAuthStrict (s : Store) (t : RecsTrie) : Prop :=
  ∀ k lc, lc ∈ recsTrieLookup t k →
    AuthConstStoreEq s lc.addr lc.c ∧
    ((∃ r, lc.c.info = .recr r) ∨ ∃ ms, lc.c.info = .muts ms ∧ mutsAllRecr ms = true)

/-- Complete collector authentication and isolation invariant for a self-contained `LoadedEnv`. -/
structure LoadedEnvInv (s : Store) (st : LoadedEnv) : Prop where
  consts : ConstTrieAuthStrict s st.consts
  blobs : BlobTrieAuthStrict s st.blobs
  recs : RecsTrieAuthStrict s st.recsByMajor
  assumedEmpty : st.assumedSet = .empty

theorem blobTrieAuthStrict_to_verifyParams {p : VerifyParams} {t : BlobTrie}
    (h : BlobTrieAuthStrict p.index t) : BlobTrieAuthIn p t := by
  intro addr bs hlk
  obtain ⟨hmem, hhash⟩ := readAuth_sound (h addr bs hlk)
  exact ⟨index_blobs_mem hmem, hhash⟩

private def VisitedAuthStrict (s : Store) (visiting : AddrNatTrie) (st : LoadedEnv) : Prop :=
  ∀ addr, addrSetContains st.orderSet addr = true ∨ addrSetContains visiting addr = true →
    AuthConstStore s addr

private def ExitAuthStrict (s : Store) (todo : List WorkItem) : Prop :=
  ∀ addr b, WorkItem.exit addr b ∈ todo → b = false ∧ AuthConstStore s addr

private theorem authConstStore_to_verifyParams {p : VerifyParams} {addr : Addr64}
    (h : AuthConstStore p.index addr) : AuthConstStrictIn p addr := by
  obtain ⟨raw, pc, hread, hparse⟩ := h
  obtain ⟨hlk, hhash⟩ := readAuth_sound hread
  exact ⟨raw, pc, index_consts_mem hlk, hhash, hparse⟩

private theorem loadBlobsStore_authStrict {s : Store} :
    ∀ {ds : List Addr64} {acc acc' : BlobTrie},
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

private theorem loadedEnvInv_withBlobs {s : Store} {st : LoadedEnv} {ds : List Addr64}
    {blobs' : BlobTrie} (hinv : LoadedEnvInv s st)
    (hb : loadBlobsStore s ds st.blobs = some blobs') :
    LoadedEnvInv s { st with blobs := blobs' } where
  consts := hinv.consts
  blobs := loadBlobsStore_authStrict hinv.blobs hb
  recs := hinv.recs
  assumedEmpty := hinv.assumedEmpty

private theorem recordLoadedConst_orderSet (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).orderSet = st.orderSet := by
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
    refine ⟨?_, hinv.blobs, ?_, hinv.assumedEmpty⟩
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
    {addr : Addr64} {c : WConstant} {hintTag : Nat} {usedRefs : WConstRefs}
    {refsExact : Bool} {usedShare : Option IdxBoolTree} {st : LoadedEnv} {blobs' : BlobTrie}
    {ds : List Addr64}
    (hinv : LoadedEnvInv s st)
    (hb : loadBlobsStore s ds st.blobs = some blobs')
    (hlc : AuthConstStoreEq s addr c) :
    LoadedEnvInv s
      (recordLoadedConst { addr, c, hintTag, usedRefs, refsExact, usedShare }
        { st with blobs := blobs' }) :=
  recordLoadedConst_inv (lc := { addr, c, hintTag, usedRefs, refsExact, usedShare })
    (st := { st with blobs := blobs' }) (loadedEnvInv_withBlobs hinv hb) hlc

private theorem loadOneEvOpt_sound {s : Store} {consts : ConstTrie} {a : Addr64}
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
    {blk : Addr64} {baseDeps : List Addr64} {st st1 : LoadedEnv} {r : EvProofLoad}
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
                       childDeps := listAppendAddr64 baseDeps (listAppendAddr64 bcDeps bLitDeps) })
          = r)
    (hinv1 : LoadedEnvInv s st1)
    (hord1 : st1.orderSet = st.orderSet) :
    LoadedEnvInv s r.st ∧ r.st.orderSet = st.orderSet := by
  dsimp only at hr
  split at hr; · cases hr; exact ⟨hinv1, hord1⟩
  rename_i bpc blkCached hblkOpt
  have hblk' := loadOneEvOpt_sound hblkOpt
  clear hblkOpt
  rcases bpc with ⟨_, _, bRefsExact⟩
  cases bRefsExact <;> dsimp only at hr
  all_goals
    split at hr; · cases hr; exact ⟨hinv1, hord1⟩
    split at hr; · cases hr; exact ⟨hinv1, hord1⟩
    split at hr; · cases hr; exact ⟨hinv1, hord1⟩
    split at hr; · cases hr; exact ⟨hinv1, hord1⟩
    rename_i _ hblobs2
    cases hr
    rcases hblk' with rfl | hblkSelf
    · exact ⟨loadedEnvInv_withBlobs hinv1 hblobs2, hord1⟩
    · cases blkCached
      · exact ⟨recordLoadedConst_mk_inv hinv1 hblobs2 hblkSelf,
               (recordLoadedConst_orderSet _ _).trans hord1⟩
      · exact ⟨loadedEnvInv_withBlobs hinv1 hblobs2, hord1⟩

private theorem loadOneEvConstStore_authStrict {s : Store} {rt : WRoleTable}
    {addr : Addr64} {st : LoadedEnv}
    (hinv : LoadedEnvInv s st) :
    LoadedEnvInv s (loadOneEvConstStore s rt addr st).st ∧
    (loadOneEvConstStore s rt addr st).st.orderSet = st.orderSet := by
  suffices ∀ res, loadOneEvConstStore s rt addr st = res →
      LoadedEnvInv s res.st ∧ res.st.orderSet = st.orderSet from this _ rfl
  intro res hres
  unfold loadOneEvConstStore at hres
  dsimp only at hres
  split at hres
  · cases hres; exact ⟨hinv, rfl⟩
  · rename_i pc alreadyCached hloaded
    have hloaded' := loadOneEvOpt_sound hloaded
    clear hloaded
    rcases pc with ⟨_, _, refsExact⟩
    cases alreadyCached
    · rcases hloaded' with hfalse | hself
      · exact nomatch hfalse
      · cases refsExact <;> dsimp only at hres
        all_goals
          split at hres; · cases hres; exact ⟨hinv, rfl⟩
          split at hres; · cases hres; exact ⟨hinv, rfl⟩
          split at hres; · cases hres; exact ⟨hinv, rfl⟩
          split at hres; · cases hres; exact ⟨hinv, rfl⟩
          rename_i _ hblobs1
          split at hres
          · exact loadOneEvDPrj_authStrict hres
              (recordLoadedConst_mk_inv hinv hblobs1 hself)
              (recordLoadedConst_orderSet _ _)
          all_goals
            cases hres
            exact ⟨recordLoadedConst_mk_inv hinv hblobs1 hself,
              recordLoadedConst_orderSet _ _⟩
    · clear hloaded'
      cases refsExact <;> dsimp only at hres
      all_goals
        split at hres; · cases hres; exact ⟨hinv, rfl⟩
        split at hres; · cases hres; exact ⟨hinv, rfl⟩
        split at hres; · cases hres; exact ⟨hinv, rfl⟩
        split at hres; · cases hres; exact ⟨hinv, rfl⟩
        rename_i blobs1 hblobs1
        have hinv1 := loadedEnvInv_withBlobs hinv hblobs1
        split at hres
        · exact loadOneEvDPrj_authStrict (st1 := { st with blobs := blobs1 }) hres hinv1 rfl
        all_goals
          cases hres
          exact ⟨hinv1, rfl⟩

private theorem loadEvProofsStore_authStrict {s : Store} {rt : WRoleTable} :
    ∀ (ps : List Addr64) {st : LoadedEnv},
      LoadedEnvInv s st →
      LoadedEnvInv s (loadEvProofsStore s rt ps st).st ∧
      (loadEvProofsStore s rt ps st).st.orderSet = st.orderSet
  | [], _, hinv => ⟨hinv, rfl⟩
  | pAddr :: rest, st, hinv => by
    unfold loadEvProofsStore
    dsimp only
    obtain ⟨hinv1, hord1⟩ := loadOneEvConstStore_authStrict (s := s) (rt := rt) (addr := pAddr) hinv
    cases hok1 : (loadOneEvConstStore s rt pAddr st).ok with
    | false => exact ⟨hinv, rfl⟩
    | true =>
      dsimp only
      obtain ⟨hinv2, hord2⟩ := loadEvProofsStore_authStrict rest hinv1
      cases hok2 : (loadEvProofsStore s rt rest (loadOneEvConstStore s rt pAddr st).st).ok with
      | false => exact ⟨hinv, rfl⟩
      | true => exact ⟨hinv2, hord2.trans hord1⟩

private theorem loadEvProofsStore_blobs_authStrict {s : Store} {rt : WRoleTable}
    {ps ds : List Addr64} {st : LoadedEnv} {blobs' : BlobTrie}
    (hinv : LoadedEnvInv s st)
    (hb : loadBlobsStore s ds st.blobs = some blobs') :
    LoadedEnvInv s (loadEvProofsStore s rt ps { st with blobs := blobs' }).st ∧
    (loadEvProofsStore s rt ps { st with blobs := blobs' }).st.orderSet = st.orderSet :=
  @loadEvProofsStore_authStrict s rt ps { st with blobs := blobs' } (loadedEnvInv_withBlobs hinv hb)

private theorem collectOwnedNodeStore_selfContained_authStrict
    {s : Store} {rt : WRoleTable} {asmSet ownedSet : AddrNatTrie}
    {addr : Addr64} {pc : ParsedWConst} {alreadyCached childEnforce : Bool}
    {st : LoadedEnv} {todo : List WorkItem}
    (hinv : LoadedEnvInv s st)
    (hself : AuthConstStoreEq s addr pc.c)
    (hexit : ExitAuthStrict s todo)
    (hok : (collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo).ok = true) :
    let step := collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo
    LoadedEnvInv s step.st ∧
    step.st.orderSet = st.orderSet ∧
    ExitAuthStrict s step.nextTodo ∧
    (∀ x ∈ todo, x ∈ step.nextTodo) := by
  suffices ∀ step,
      collectOwnedNodeStore s rt false asmSet ownedSet addr pc alreadyCached childEnforce st todo = step →
      step.ok = true →
      LoadedEnvInv s step.st ∧
      step.st.orderSet = st.orderSet ∧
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
              · cases hstep
                refine ⟨?_, ?_, ?_, ?_⟩
                · first
                  | exact (loadEvProofsStore_blobs_authStrict (rt := rt)
                      (ps := evProofAddrsForDivMod rt addr) (blobs' := blobs') hinv hblobs').1
                  | exact (loadEvProofsStore_authStrict _ (recordLoadedConst_mk_inv hinv hblobs' hself)).1
                · first
                  | exact (loadEvProofsStore_blobs_authStrict (rt := rt)
                      (ps := evProofAddrsForDivMod rt addr) (blobs' := blobs') hinv hblobs').2
                  | exact (loadEvProofsStore_authStrict _ (recordLoadedConst_mk_inv hinv hblobs' hself)).2.trans
                      (recordLoadedConst_orderSet _ _)
                · intro a b hmem
                  rcases mem_listAppendWorkItem.mp hmem with h1 | hrest1
                  · exact absurd h1 (not_exit_mem_mkWorkItems _ _ _ _)
                  · rcases mem_listAppendWorkItem.mp hrest1 with h2 | hrest2
                    · exact absurd h2 (not_exit_mem_mkWorkItems _ _ _ _)
                    · rcases mem_listAppendWorkItem.mp hrest2 with h3 | hrest3
                      · exact absurd h3 (not_exit_mem_mkWorkItems _ _ _ _)
                      · rcases mem_listAppendWorkItem.mp hrest3 with h4 | htail
                        · exact absurd h4 (not_exit_mem_mkWorkItems _ _ _ _)
                        · cases htail with
                          | head => exact ⟨rfl, hselfA⟩
                          | tail _ htodo => exact hexit a b htodo
                · intro x hx
                  refine mem_listAppendWorkItem.mpr (Or.inr
                    (mem_listAppendWorkItem.mpr (Or.inr
                      (mem_listAppendWorkItem.mpr (Or.inr
                        (mem_listAppendWorkItem.mpr (Or.inr (List.Mem.tail _ hx))))))))

/-- Self-contained (`useAssumed = false`) collector authentication & isolation invariant:
establishes `LoadedEnvInv s st'` (all constants, blobs, recursors, and empty `assumedSet`)
AND authenticates every root `.enter a e false` item in `todo`. -/
theorem collectStoreFuel_selfContained_authStrict
    {s : Store} {rt : WRoleTable} {strictOwned : Bool} {asmSet ownedSet : AddrNatTrie} :
    ∀ (fuel : Nat) {todo : List WorkItem} {visiting : AddrNatTrie} {st st' : LoadedEnv},
      collectStoreFuel s rt false strictOwned asmSet ownedSet fuel todo visiting st = some st' →
      LoadedEnvInv s st →
      VisitedAuthStrict s visiting st →
      ExitAuthStrict s todo →
      LoadedEnvInv s st' ∧
      (∀ a e, WorkItem.enter a e false ∈ todo → AuthConstStore s a)
  | 0, _, _, _, _, h, _, _, _ => nomatch h
  | _ + 1, [], _, _, _, h, hinv, _, _ => by
    unfold collectStoreFuel at h
    cases h
    exact ⟨⟨hinv.consts, hinv.blobs, hinv.recs, hinv.assumedEmpty⟩,
           fun _ _ hm => nomatch hm⟩
  | fuel + 1, item :: todo, visiting, st, st', h, hinv, hvis, hexit => by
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
        obtain ⟨hinv', hent⟩ :=
          collectStoreFuel_selfContained_authStrict fuel h hinv hvis hexit'
        refine ⟨hinv', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e htl
      | false =>
        rw [hord] at h; dsimp only at h
        have hinvNext : LoadedEnvInv s
            { st with
              orderSet := addrSetInsert st.orderSet addr
              order := addr :: st.order
              assumedSet := st.assumedSet } :=
          ⟨hinv.consts, hinv.blobs, hinv.recs, hinv.assumedEmpty⟩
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
        obtain ⟨hinv', hent⟩ :=
          collectStoreFuel_selfContained_authStrict fuel h hinvNext hvis' hexit'
        refine ⟨hinv', fun a e hm => ?_⟩
        cases hm with
        | tail _ htl => exact hent a e htl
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
          obtain ⟨hinv', hent⟩ :=
            collectStoreFuel_selfContained_authStrict fuel h hinv hvis hexitTail
          refine ⟨hinv', fun a e hm => ?_⟩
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
              obtain ⟨hinv1, hord1, hexit1, hsub1⟩ :=
                collectOwnedNodeStore_selfContained_authStrict hinv hself hexitTail hsok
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
              obtain ⟨hinv', hent⟩ :=
                collectStoreFuel_selfContained_authStrict fuel hgo hinv1 hvis1 hexit1
              refine ⟨hinv', fun a e hm => ?_⟩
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
    (addr : Addr64) : Prop :=
  ∃ raw pc,
    (addr.lo, raw) ∈ p.consts ∧
    b2m16PureAddr64 raw = addr ∧
    parseWConstantWithRefs raw = some pc ∧
    match pc.c.info with
    | .muts ms =>
      ms ≠ [] ∧
      (∀ (idx : Nat) (m : WMutConst), ms[idx]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr b2m16PureAddr64 addr idx m)) = some ci) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr b2m16PureAddr64 addr idx ct.cidx)) = some ci
        | .defn _ | .recr _ => True)
    | _ =>
      ∃ ci, env.find? (keyOfAddr rt addr) = some ci

/-- **Anti-vacuity**: `Env.empty` can NEVER satisfy `SeedStoredInEnv` for any seed. -/
theorem not_seedStoredInEnv_empty {rt : WRoleTable} {p : VerifyParams} {addr : Addr64} :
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
    {addr : Addr64} (h : SeedStoredInEnv rt p env addr) :
    env.consts ≠ [] := by
  intro hemp
  cases env with
  | mk consts =>
    dsimp only at hemp
    subst hemp
    exact not_seedStoredInEnv_empty h

private theorem seedCtorsStored_sound {rt : WRoleTable} {trie : FinalTrie .anon} {env : Env .anon}
    {blockAddr : Addr64} {idx : Nat}
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {ctors : List WCtor},
      seedCtorsStored rt b2m16PureAddr64 trie blockAddr idx ctors = true →
      ∀ ct ∈ ctors,
        ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr b2m16PureAddr64 blockAddr idx ct.cidx)) = some ci
  | [], _, _, hmem => nomatch hmem
  | ct :: rest, h, ct', hmem => by
    unfold seedCtorsStored at h
    cases hs : (finalFind? trie (keyOfAddr rt (mutCtorProjAddr b2m16PureAddr64 blockAddr idx ct.cidx))).isSome with
    | false => rw [hs] at h; exact nomatch h
    | true =>
      rw [hs] at h
      cases hmem with
      | head =>
        rw [hfind] at hs
        exact Option.isSome_iff_exists.mp hs
      | tail _ hrest => exact seedCtorsStored_sound hfind h ct' hrest

private theorem seedMutsStored_sound {rt : WRoleTable} {trie : FinalTrie .anon} {env : Env .anon}
    {blockAddr : Addr64}
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {ms : List WMutConst} (base : Nat),
      seedMutsStored rt b2m16PureAddr64 trie blockAddr base ms = true →
      ∀ (i : Nat) (m : WMutConst), ms[i]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr b2m16PureAddr64 blockAddr (base + i) m)) = some ci) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr b2m16PureAddr64 blockAddr (base + i) ct.cidx)) = some ci
        | .defn _ | .recr _ => True
  | [], _, _, _, _, hget => by simp at hget
  | m :: rest, base, h, i, m', hget => by
    unfold seedMutsStored at h
    dsimp only at h
    cases hs : (finalFind? trie (keyOfAddr rt (mutMemberProjAddr b2m16PureAddr64 blockAddr base m))).isSome with
    | false => rw [hs] at h; exact nomatch h
    | true =>
      rw [hs] at h
      cases m with
      | indc ind =>
        dsimp only at h
        cases hct : seedCtorsStored rt b2m16PureAddr64 trie blockAddr base ind.ctors with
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
    {trie : FinalTrie .anon} {env : Env .anon} {addr : Addr64}
    (hauth : ConstTrieAuthStrict p.index st.consts)
    (hfind : ∀ k, finalFind? trie k = env.find? k)
    (hseed : seedStored rt b2m16PureAddr64 st trie addr = true) :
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

theorem seedsStored_sound {rt : WRoleTable} {p : VerifyParams} {st : LoadedEnv}
    {trie : FinalTrie .anon} {env : Env .anon}
    (hauth : ConstTrieAuthStrict p.index st.consts)
    (hfind : ∀ k, finalFind? trie k = env.find? k) :
    ∀ {seeds : List Addr64},
      seedsStored rt b2m16PureAddr64 st trie seeds = true →
      ∀ a ∈ seeds, SeedStoredInEnv rt p env a
  | [], _, _, hm => nomatch hm
  | a :: rest, h, a', hm => by
    unfold seedsStored at h
    cases h1 : seedStored rt b2m16PureAddr64 st trie a with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h
      cases hm with
      | head => exact seedStored_sound hauth hfind h1
      | tail _ htl => exact seedsStored_sound hauth hfind h a' htl

private theorem anyAddrIsInertRole_eq_false {rt : WRoleTable} :
    ∀ {xs : List Addr64},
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

private theorem digestWordsInList_mem {target : Addr64} :
    ∀ {xs : Addr64List},
      addr64InList target xs = true →
      target ∈ addr64ListToList xs
  | .nil, h => nomatch h
  | .cons hd tl, h => by
    unfold addr64InList at h
    unfold addr64ListToList
    cases heq : addr64Eq target hd with
    | true =>
      rw [addr64Eq_eq_true heq]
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

theorem model_and_consistent_of_bundle (V : Type w) [SetTheory V]
    {env : Env .anon} (hb : KernelModelBundle V env) :
    Nonempty (Ix.Kernel.Model V env) ∧ Ix.Kernel.Consistent env := by
  obtain ⟨_, ⟨M, _⟩, _, _⟩ := hb
  exact ⟨⟨M⟩, Ix.Kernel.consistent_of_model V ⟨M⟩⟩

/-! ## Section 3B: Byte-Tied Kept-In Provenance & Claim-Bytes Frontier -/

/-- Concrete BLAKE3 collision witness against byte string `raw`: a distinct byte string `raw'`
whose pure BLAKE3-256 digest equals `b2m16PureAddr64 raw`. -/
def Blake3CollisionAt (raw : ByteList) : Prop :=
  ∃ raw' : ByteList, raw' ≠ raw ∧ b2m16PureAddr64 raw' = b2m16PureAddr64 raw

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

private theorem blockSplit_mem :
    ∀ {block : List (ConstantInfo .anon)}
      {cvTs : List (ConstantVal .anon)}
      {cs : List (ConstantVal .anon × Nat × Nat)}
      {rs : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      blockSplit block = some (cvTs, cs, rs) →
      (∀ cv ∈ cvTs, ∃ c₀ ∈ block, c₀.name = cv.name) ∧
      (∀ c ∈ cs, ∃ c₀ ∈ block, c₀.name = c.1.name) ∧
      (∀ r ∈ rs, ∃ c₀ ∈ block, c₀.name = r.1.name)
  | [], _, _, _, h => by
    unfold blockSplit at h; cases h
    exact ⟨(fun _ hc => nomatch hc), (fun _ hc => nomatch hc), (fun _ hr => nomatch hr)⟩
  | .indInfo cv caps :: rest, _, _, _, h => by
    unfold blockSplit at h
    cases hsub : blockSplit rest with
    | none => simp [hsub] at h
    | some q =>
      rcases q with ⟨ts', cs', rs'⟩
      simp [hsub] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_mem hsub
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · cases hx with
        | head => exact ⟨.indInfo cv caps, List.mem_cons_self, rfl⟩
        | tail _ htl => obtain ⟨c₀, hm, hn⟩ := hts x htl; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
      · obtain ⟨c₀, hm, hn⟩ := hcs x hx; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
      · obtain ⟨c₀, hm, hn⟩ := hrs x hx; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
  | .ctorInfo cv nP nF :: rest, _, _, _, h => by
    unfold blockSplit at h
    cases hsub : blockSplit rest with
    | none => simp [hsub] at h
    | some q =>
      rcases q with ⟨ts', cs', rs'⟩
      simp [hsub] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_mem hsub
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨c₀, hm, hn⟩ := hts x hx; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
      · cases hx with
        | head => exact ⟨.ctorInfo cv nP nF, List.mem_cons_self, rfl⟩
        | tail _ htl => obtain ⟨c₀, hm, hn⟩ := hcs x htl; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
      · obtain ⟨c₀, hm, hn⟩ := hrs x hx; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
  | .recInfo cv mI rP rules :: rest, _, _, _, h => by
    unfold blockSplit at h
    cases hsub : blockSplit rest with
    | none => simp [hsub] at h
    | some q =>
      rcases q with ⟨ts', cs', rs'⟩
      simp [hsub] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_mem hsub
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨c₀, hm, hn⟩ := hts x hx; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
      · obtain ⟨c₀, hm, hn⟩ := hcs x hx; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
      · cases hx with
        | head => exact ⟨.recInfo cv mI rP rules, List.mem_cons_self, rfl⟩
        | tail _ htl => obtain ⟨c₀, hm, hn⟩ := hrs x htl; exact ⟨c₀, List.mem_cons_of_mem _ hm, hn⟩
  | .axiomInfo _ :: _, _, _, _, h => nomatch h
  | .defnInfo _ _ _ :: _, _, _, _, h => nomatch h
  | .thmInfo _ _ :: _, _, _, _, h => nomatch h
  | .projInfo _ :: _, _, _, _, h => nomatch h

private theorem blockGroups_mem {names : List (Key .anon)} {lps : List LevelParam}
    {nP k : Nat} {ctors : List (ConstantVal .anon × Nat)}
    {g : List (ConstantVal .anon × Nat)} {c : ConstantVal .anon × Nat}
    (hg : g ∈ blockGroups names lps nP k ctors) (hc : c ∈ g) : c ∈ ctors := by
  unfold blockGroups at hg
  split at hg
  · cases hg with
    | head => exact hc
    | tail _ hm => exact nomatch hm
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hg
    exact (List.mem_filter.mp hc).1

private theorem blockParts?_mem {nP : Nat} {block : List (ConstantInfo .anon)}
    {p₀ : BlockParts .anon} (h : blockParts? nP block = some p₀) :
    (∀ ms ∈ p₀.members, ∃ c₀ ∈ block, c₀.name = ms.cvT.name) ∧
    (∀ ms ∈ p₀.members, ∀ c ∈ ms.ctors, ∃ c₀ ∈ block, c₀.name = c.1.name) ∧
    (∀ rc ∈ p₀.recs, ∃ c₀ ∈ block, c₀.name = rc.cvR.name) := by
  unfold blockParts? at h
  cases hsh : blockShape? nP block with
  | none => rw [hsh] at h; exact nomatch h
  | some sh =>
    rw [hsh] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    unfold blockShape? at hsh
    cases hsp : blockSplit block with
    | none => rw [hsp] at hsh; exact nomatch hsh
    | some q =>
      obtain ⟨cvTs, cs, rs⟩ := q
      rw [hsp] at hsh; dsimp only at hsh
      obtain ⟨hts, hcs, hrs⟩ := blockSplit_mem hsp
      cases cvTs with
      | nil => exact nomatch hsh
      | cons cvT0 restT =>
        cases rs with
        | nil => exact nomatch hsh
        | cons r0 restR =>
          dsimp only at hsh
          cases hcnt : blockMemberCounts? nP (cvT0 :: restT).length cs.length
              ((cvT0 :: restT).map (·.name)) (r0 :: restR) 0 (cvT0 :: restT) with
          | none => rw [hcnt] at hsh; exact nomatch hsh
          | some nIdxs =>
            rw [hcnt] at hsh; dsimp only at hsh
            split at hsh
            · split at hsh <;> (
                cases hsh
                refine ⟨?_, ?_, ?_⟩
                · intro ms hms
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hms
                  have ha1 := (List.of_mem_zip ha).1
                  have hcv := (List.of_mem_zip ha1).1
                  exact hts _ hcv
                · intro ms hms c hc
                  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hms
                  have ha2 := (List.of_mem_zip ha).2
                  have hct := blockGroups_mem ha2 hc
                  obtain ⟨c1, hc1, hc1Eq⟩ := List.mem_map.mp hct
                  have hnameEq : c1.1.name = c.1.name := by
                    have := congrArg Prod.fst hc1Eq
                    exact congrArg ConstantVal.name this
                  obtain ⟨c₀, hm0, hn0⟩ := hcs c1 hc1
                  exact ⟨c₀, hm0, hn0.trans hnameEq⟩
                · intro rc hrc
                  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrc
                  exact hrs r hr)
            · exact nomatch hsh

private theorem blockTablesRunJ_mem {p : BlockShape .anon} :
    ∀ {items : List (MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level))}
      {env env₂ : Env .anon},
      Semantics.BlockTablesRunJ p items env env₂ →
      ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ci.name.isAux = true
  | _, _, _, .nil, _, hci => Or.inl hci
  | _, _, _, .cons_table _ _ _ _ _ _ hrest, ci, hci => by
    rcases blockTablesRunJ_mem hrest ci hci with h1 | hAux
    · cases h1 with
      | head => exact Or.inr rfl
      | tail _ htl => exact Or.inl htl
    · exact Or.inr hAux
  | _, _, _, .cons_skip _ hrest, ci, hci =>
    blockTablesRunJ_mem hrest ci hci

private theorem consBlockRecsT_mem {find? : Key .anon → Option (ConstantInfo .anon)}
    {resolves : Ix.Kernel.Expr .anon → Bool} {p : BlockShape .anon} :
    ∀ {m : Nat} {out : List (ConstantVal .anon × TargetMajor .anon × List (Ix.Kernel.Expr .anon))}
      {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consBlockRecsT find? resolves p m out env).consts →
      ci ∈ env.consts ∨ ∃ entry ∈ out, ∃ mI rP rs, ci = .recInfo entry.1 mI rP rs
  | _, [], _, _, h => Or.inl h
  | _, entry :: _, _, _, h => by
    unfold consBlockRecsT at h
    rcases consBlockRecsT_mem h with h1 | ⟨e', he', mI, rP, rs, heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨entry, List.mem_cons_self, _, _, _, rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨e', List.mem_cons_of_mem entry he', mI, rP, rs, heq⟩

private theorem consBlockCtors_mem {nP : Nat} :
    ∀ {css : List (List (ConstantVal .anon × Nat))} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consBlockCtors nP css env).consts →
      ci ∈ env.consts ∨ ∃ cs ∈ css, ∃ c ∈ cs, ci = .ctorInfo c.1 nP c.2
  | [], _, _, h => Or.inl h
  | cs :: _, _, _, h => by
    unfold consBlockCtors at h
    rcases consBlockCtors_mem h with h1 | ⟨cs', hcs', c', hc', heq⟩
    · rcases consSumCtors_mem h1 with h2 | ⟨c', hc', heq⟩
      · exact Or.inl h2
      · exact Or.inr ⟨cs, List.mem_cons_self, c', hc', heq⟩
    · exact Or.inr ⟨cs', List.mem_cons_of_mem cs hcs', c', hc', heq⟩

private theorem consBlockInds_mem {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consBlockInds p₁ isRec cvTas i env).consts →
      ci ∈ env.consts ∨ ∃ cvTa ∈ cvTas, ∃ caps, ci = .indInfo cvTa caps
  | [], _, _, _, h => Or.inl h
  | cvTa :: _, _, _, _, h => by
    unfold consBlockInds at h
    rcases consBlockInds_mem h with h1 | ⟨cv', hcv', caps, heq⟩
    · cases h1 with
      | head => exact Or.inr ⟨cvTa, List.mem_cons_self, _, rfl⟩
      | tail _ htl => exact Or.inl htl
    · exact Or.inr ⟨cv', List.mem_cons_of_mem cvTa hcv', caps, heq⟩

private theorem constantValCheckJ_name {J : Judgements .anon} {env : Env .anon}
    {cv cvA : ConstantVal .anon} (h : Semantics.ConstantValCheckJ J env cv cvA) :
    cvA.name = cv.name := by
  obtain ⟨_, _, rfl⟩ := h
  rfl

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

private theorem declUniformRunJ_keptIn {env env₂ : Env .anon} {d : Declaration .anon}
    (hrun : DeclRunJ Model.rulesJ
      (Semantics.DeclUniformRunJ Model.rulesJ Rules.Red env)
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
      obtain ⟨w, hw⟩ := hrun
      obtain ⟨hmemT, hmemCs, hmemR⟩ := blockParts?_mem hw.parts_ok
      have hp1Mems : w.p₁.members = w.p₀.members := by rw [hw.inds_ok.head_sort]; rfl
      have hp1Recs : w.p₁.recs = w.p₀.recs := by rw [hw.inds_ok.head_sort]; rfl
      intro ci hci
      rcases blockTablesRunJ_mem hw.tables_ok ci hci with hRecs | hAux
      · rcases consBlockRecsT_mem hRecs with hCtors | ⟨entry, hentry, mI, rP, rs, rfl⟩
        · rcases consBlockCtors_mem hCtors with hInds | ⟨csA, hcsA, cA, hcA, rfl⟩
          · rw [hw.inds_ok.env_eq] at hInds
            rcases consBlockInds_mem hInds with hOld | ⟨cvTa, hcvTa, caps, rfl⟩
            · exact Or.inl hOld
            · obtain ⟨i, hiLt, hiEq⟩ := List.getElem_of_mem hcvTa
              have hcvSome : w.cvTas[i]? = some cvTa := by rw [List.getElem?_eq_getElem hiLt, hiEq]
              have hiLtM : i < w.p₀.members.length := by rw [← hw.inds_ok.len_eq]; exact hiLt
              have hiLtS : i < w.sorts.length := by rw [hw.inds_ok.sorts_len]; exact hiLtM
              obtain ⟨_, _, hccv, _, _⟩ := hw.inds_ok.members_ok i w.p₀.members[i] cvTa w.sorts[i]
                (List.getElem?_eq_getElem hiLtM) hcvSome (List.getElem?_eq_getElem hiLtS)
              have hname := constantValCheckJ_name hccv
              obtain ⟨c₀, hm0, hn0⟩ := hmemT w.p₀.members[i] (List.getElem_mem hiLtM)
              exact Or.inr (Or.inr (Or.inr ⟨c₀, hm0, hname.trans hn0.symm, Or.inl ⟨cvTa, caps, rfl⟩⟩))
          · obtain ⟨mi, hmiLt, hmiEq⟩ := List.getElem_of_mem hcsA
            have hcsSome : w.ctorsAs[mi]? = some csA := by rw [List.getElem?_eq_getElem hmiLt, hmiEq]
            have hmiLtM1 : mi < w.p₁.members.length := by rw [← hw.ctors_ok.1]; exact hmiLt
            have hmiLtM0 : mi < w.p₀.members.length := by rw [← hp1Mems]; exact hmiLtM1
            have hmiLtT : mi < w.cvTas.length := by rw [hw.inds_ok.len_eq]; exact hmiLtM0
            have hmiLtS : mi < w.sortsss.length := by rw [hw.ctors_ok.2.1]; exact hmiLtM1
            obtain ⟨hcsLen, hssLen, hallC⟩ := hw.ctors_ok.2.2 mi w.p₁.members[mi] w.cvTas[mi] csA w.sortsss[mi]
              (List.getElem?_eq_getElem hmiLtM1) (List.getElem?_eq_getElem hmiLtT)
              hcsSome (List.getElem?_eq_getElem hmiLtS)
            obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hcA
            have hcASome : csA[j]? = some cA := by rw [List.getElem?_eq_getElem hjLt, hjEq]
            have hjLtC : j < w.p₁.members[mi].ctors.length := by rw [← hcsLen]; exact hjLt
            have hjLtSS : j < w.sortsss[mi].length := by rw [hssLen]; exact hjLtC
            obtain ⟨_, _, _, hCR⟩ := hallC j w.p₁.members[mi].ctors[j] cA w.sortsss[mi][j]
              (List.getElem?_eq_getElem hjLtC) hcASome (List.getElem?_eq_getElem hjLtSS)
            have hname := constantValCheckJ_name hCR.1
            have hmsMem0 : w.p₁.members[mi] ∈ w.p₀.members := hp1Mems ▸ List.getElem_mem hmiLtM1
            obtain ⟨c₀, hm0, hn0⟩ := hmemCs w.p₁.members[mi] hmsMem0 w.p₁.members[mi].ctors[j] (List.getElem_mem hjLtC)
            exact Or.inr (Or.inr (Or.inr ⟨c₀, hm0, hname.trans hn0.symm, Or.inr (Or.inl ⟨cA.1, w.p₁.nP, cA.2, rfl⟩)⟩))
        · obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hentry
          have hentSome : w.out[j]? = some entry := by rw [List.getElem?_eq_getElem hjLt, hjEq]
          have hgen := hw.recs_ok.gen
          have hjLtR1 : j < w.p₁.recs.length := by rw [← hgen.out_len]; exact hjLt
          have hjLtG : j < w.cvGs.length := by rw [hgen.cvGs_len]; exact hjLtR1
          have hjLtC : j < w.rd.recCls.length := by rw [hgen.recCls_len]; exact hjLtR1
          have hjLtRi : j < w.cvRis.length := by rw [hgen.cvRis_len]; exact hjLtR1
          have hout1 : entry.1 = w.cvGs[j] :=
            (hgen.out_ok j w.cvGs[j] w.rd.recCls[j] entry
              (List.getElem?_eq_getElem hjLtG) (List.getElem?_eq_getElem hjLtC) hentSome).1
          have hrecTy := hgen.recTys_ok j w.p₁.recs[j] w.cvRis[j] w.rd.recCls[j] w.cvGs[j]
            (List.getElem?_eq_getElem hjLtR1) (List.getElem?_eq_getElem hjLtRi)
            (List.getElem?_eq_getElem hjLtC) (List.getElem?_eq_getElem hjLtG)
          obtain ⟨_, _, _, _, _, hccv, _, _, _⟩ := hrecTy
          have hnameG : w.cvGs[j].name = w.p₁.recs[j].cvR.name := by
            simpa using constantValCheckJ_name hccv
          have hrcMem0 : w.p₁.recs[j] ∈ w.p₀.recs := hp1Recs ▸ List.getElem_mem hjLtR1
          obtain ⟨c₀, hm0, hn0⟩ := hmemR w.p₁.recs[j] hrcMem0
          exact Or.inr (Or.inr (Or.inr ⟨c₀, hm0, (congrArg ConstantVal.name hout1).trans (hnameG.trans hn0.symm),
            Or.inr (Or.inr ⟨entry.1, mI, rP, rs, rfl⟩)⟩))
      · exact Or.inr (Or.inr (Or.inl hAux))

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
      EnvModelTU V .verified env →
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
      have ⟨⟨mp, _⟩, _⟩ := h0.toT
      obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
        checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnlaLim0 hcaps mp.base2.wf hrc
          mp.toEnvFacts.nat_op_guard hprim hd
      obtain ⟨_, _, _, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelTU hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      rcases checkDeclsTrieFinalLoop_keptIn hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 h ci hci with
        hIn1 | ⟨d', hd', hSt'⟩
      · rcases hstep with rfl | hrun
        · exact Or.inl hIn1
        · rcases declUniformRunJ_keptIn hrun ci hIn1 with hIn0 | hSt
          · exact Or.inl hIn0
          · exact Or.inr ⟨d, List.mem_cons_self, hSt⟩
      · exact Or.inr ⟨d', List.mem_cons_of_mem d hd', hSt'⟩

private theorem checkDeclsTrieFinalFromWithFinal_keptIn (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env₀ env : Env .anon} {plannedNew : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {ctx : FinalEnv .anon}
    (hrc0 : RecCtorsResolved env₀)
    (h0 : EnvModelTU V .verified env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx, env)) :
    ∀ ci ∈ env.consts, ci ∈ env₀.consts ∨ ∃ d ∈ ds, StoredFromDecl d ci := by
  unfold checkDeclsTrieFinalFromWithFinal at h
  dsimp only at h
  by_cases hrcOk :
      addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnvWith (!listHasNatOpRoleFO env₀.consts)
        (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length,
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
      have hcaps0 := FinalCapsMatch.mkFinalEnvWith (natOps := !listHasNatOpRoleFO env₀.consts) hag0
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      exact checkDeclsTrieFinalLoop_keptIn (V := V) hinv hag0 hnlaEnd hcaps0
        hrc0 (PrimEnableValid.none env₀) h0 hl
    · exact nomatch h

/-- **Kernel backward provenance:** every constant `ci ∈ env.consts` installed by an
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
      rcases checkDeclsTrieFinalFromWithFinal_keptIn V RecCtorsResolved.empty EnvModelTU.empty hc ci hci with
        hEmpty | hFound
      · exact nomatch hEmpty
      · exact hFound

/-! ### Builder Backward Provenance (`buildDeclsFromLoaded_decl_source`) -/

/-- Concrete provenance of a `.muts` block projection image `serWProjConstant v idx optCidx blk`:
`blk` is a `.muts ms` block loaded in `st.consts` (or `st.recsByMajor`), and `(v, idx, optCidx)`
identifies an actual member `ms[idx]?` (or constructor `ct ∈ ind.ctors`) of that block. -/
def LoadedBlockProjOrigin (st : LoadedEnv) (v idx : Nat) (optCidx : Option Nat) (blk : Addr64) : Prop :=
  ∃ (blkLC : LoadedConst) (ms : List WMutConst),
    (constTrieLookup st.consts blk = some blkLC ∨
     ∃ k, blkLC ∈ recsTrieLookup st.recsByMajor k ∧ blkLC.addr = blk) ∧
    blkLC.c.info = .muts ms ∧
    ((v = 4 ∧ ∃ (ind : WInd) (ct : WCtor), ms[idx]? = some (.indc ind) ∧ ct ∈ ind.ctors ∧ optCidx = some ct.cidx) ∨
     (v = 5 ∧ (∃ r, ms[idx]? = some (.recr r)) ∧ optCidx = none) ∨
     (v = 6 ∧ (∃ ind, ms[idx]? = some (.indc ind)) ∧ optCidx = none) ∨
     (v = 7 ∧ (∃ wd, ms[idx]? = some (.defn wd)) ∧ optCidx = none))

/-- Exact provenance of every `ConstantInfo` member placed inside an `.indDecl block _` built
by `convertMutsIndBlock rt b2m16PureAddr64 st`. -/
def IndBlockMemberOrigin (rt : WRoleTable) (st : LoadedEnv) (c₀ : ConstantInfo .anon) : Prop :=
  c₀.name.isAux = true ∨
  reservedBasisNames.contains c₀.name = true ∨
  (∃ v idx optCidx blk, (v = 4 ∨ v = 5 ∨ v = 6) ∧
    LoadedBlockProjOrigin st v idx optCidx blk ∧
    c₀.name = keyOfAddr rt (b2m16PureAddr64 (serWProjConstant v idx optCidx blk))) ∨
  (∃ recAddr recLC r, constTrieLookup st.consts recAddr = some recLC ∧
    recLC.c.info = .recr r ∧
    c₀.name = keyOfAddr rt recAddr) ∨
  (∃ k recLC r, recLC ∈ recsTrieLookup st.recsByMajor k ∧
    recLC.c.info = .recr r ∧
    c₀.name = keyOfAddr rt recLC.addr)

/-- Exact provenance of every `Declaration .anon` emitted by `buildDeclsFromLoaded rt b2m16PureAddr64 st`. -/
def DeclFromLoaded (rt : WRoleTable) (st : LoadedEnv) (d : Declaration .anon) : Prop :=
  (∃ (srcAddr : Addr64) (lc : LoadedConst) (pre1 : Bool),
    constTrieLookup st.consts srcAddr = some lc ∧
    (match lc.c.info with | .defn _ | .axio _ | .quot _ => True | _ => False) ∧
    wSingletonToDeclPre rt srcAddr lc.c (hintOfTag lc.hintTag) st.blobs = some (d, pre1)) ∨
  (∃ (block : List (ConstantInfo .anon)) (nP : Nat),
    d = .indDecl block nP ∧ ∀ c₀ ∈ block, IndBlockMemberOrigin rt st c₀) ∨
  (∃ (idx : Nat) (blk : Addr64) (cv : ConstantVal .anon),
    LoadedBlockProjOrigin st 7 idx none blk ∧
    cv.name = keyOfAddr rt (b2m16PureAddr64 (serWProjConstant 7 idx none blk)) ∧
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
    constructor
    · intro h; rcases h with h | rfl | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h
    · intro h; rcases h with (rfl | h) | h; exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)

private theorem mem_listReverseDecl {xs : List (Declaration .anon)} {d : Declaration .anon} :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [mem_listRevPrependDecl]
  simp

private theorem convertWCtors_origin {rt : WRoleTable} {st : LoadedEnv} {blockAddr : Addr64}
    {indIdx indLvls numParams : Nat} {shareTree : IdxExprTree} {ctx : ConvCtx}
    {blkLC : LoadedConst} {ms : List WMutConst} {ind : WInd}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (hAt : ms[indIdx]? = some (.indc ind)) :
    ∀ {cs : List WCtor} {pos : Nat} {out : List (ConstantInfo .anon)},
      (∀ ct ∈ cs, ct ∈ ind.ctors) →
      convertWCtors rt b2m16PureAddr64 blockAddr indIdx indLvls numParams shareTree ctx cs pos = some out →
      ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀
  | [], _, _, _, h, _, hm => by unfold convertWCtors at h; cases h; exact nomatch hm
  | ct :: _, _, _, hSub, h, c₀, hm => by
    unfold convertWCtors at h
    dsimp only at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    split at h
    · rename_i _ hrest
      cases h
      cases hm with
      | head =>
        exact Or.inr (Or.inr (Or.inl ⟨4, indIdx, some ct.cidx, blockAddr, Or.inl rfl,
          ⟨blkLC, ms, Or.inl hBlkLk, hBlkInfo, Or.inl ⟨rfl, ind, ct, hAt, hSub ct List.mem_cons_self, rfl⟩⟩,
          rfl⟩))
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

private theorem selectRecsForInd_mem {asm : AddrNatTrie} {hasBlockRecs : Bool}
    {numInds indLvls numParams indIndices numCtors : Nat} {lcs : List LoadedConst} {lc : LoadedConst}
    (h : lc ∈ selectRecsForInd asm hasBlockRecs numInds indLvls numParams indIndices numCtors lcs) :
    lc ∈ lcs := by
  unfold selectRecsForInd at h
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
      cases hnum : Nat.beq numInds 1 with
      | false => rw [hnum] at h; exact nomatch h
      | true =>
        rw [hnum] at h
        cases hfind : findFirstCanonicalAssumedRec asm indLvls numParams indIndices numCtors lcs with
        | none => rw [hfind] at h; exact nomatch h
        | some _ =>
          rw [hfind] at h
          cases h with
          | head => exact findFirstCanonicalAssumedRec_mem hfind
          | tail _ hm => exact nomatch hm

private theorem convertLoadedRecLC_origin {rt : WRoleTable} {st : LoadedEnv}
    {indLvls numParams numInds : Nat} {kSingle? : Option Bool}
    {firstIndAddr : Addr64} {firstCtorKeys : List (Key .anon)}
    {k : Addr64} {lc : LoadedConst} {out : List (ConstantInfo .anon)}
    (hmem : lc ∈ recsTrieLookup st.recsByMajor k)
    (h : convertLoadedRecLC rt b2m16PureAddr64 st indLvls numParams numInds kSingle?
      firstIndAddr firstCtorKeys lc = some out) :
    ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀ := by
  unfold convertLoadedRecLC at h
  cases huns : wConstIsUnsafe lc.c with
  | true => rw [huns] at h; exact nomatch h
  | false =>
    rw [huns] at h; dsimp only at h
    cases hinfo : lc.c.info with
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      rename_i _ hrInfo
      cases h
      intro c₀ hm
      cases hm with
      | head =>
        exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨k, lc, r, hmem, hinfo, convertWRec_name hrInfo⟩)))
      | tail _ htl => exact nomatch htl
    | muts rms =>
      rw [hinfo] at h; dsimp only at h
      cases hrms0 : rms with
      | nil => rw [hrms0] at h; exact nomatch h
      | cons _ _ =>
        rw [hrms0] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        rw [← hrms0] at h
        set rRefsTree := buildIdxDigestTree lc.c.refs
        set rRefKeysTree := buildRefKeysTree rt lc.c.refs
        set rRecurKeysTree := buildIdxKeyTree (mutRecurKeys rt b2m16PureAddr64 lc.addr 0 rms)
        generalize hrmsEq : rms = rms' at h
        have hShift0 : ∀ i x, rms'[i]? = some x → rms[0 + i]? = some x :=
          fun i x hx => by rw [← hrmsEq] at hx; simpa using hx
        clear hrmsEq hrms0
        generalize (0 : Nat) = j at h hShift0
        revert h; revert hShift0; revert out; revert j
        induction rms' with
        | nil =>
          intro _ _ _ h
          unfold convertLoadedRecLC.go at h
          cases h; intro _ hm; exact nomatch hm
        | cons m rest ih =>
          intro j _ hShift h
          have hShiftNext : ∀ i x, rest[i]? = some x → rms[Nat.succ j + i]? = some x := fun i x hx => by
            have := hShift (i + 1) x hx
            rwa [show j + (i + 1) = Nat.succ j + i by omega] at this
          unfold convertLoadedRecLC.go at h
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
                exact Or.inr (Or.inr (Or.inl ⟨5, j, none, lc.addr, Or.inr (Or.inl rfl),
                  ⟨lc, rms, Or.inr ⟨k, hmem, rfl⟩, hinfo, Or.inr (Or.inl ⟨rfl, ⟨r, hAt⟩, rfl⟩)⟩,
                  convertWRec_name hrInfo⟩))
              | tail _ htl => exact ih (Nat.succ j) hShiftNext hrest c₀ htl
            · exact nomatch h
          | indc _ | defn _ => exact nomatch h
    | defn _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at h; exact nomatch h

private theorem collectExternalRecs_origin {rt : WRoleTable} {st : LoadedEnv}
    {indLvls numParams numInds : Nat} {kSingle? : Option Bool}
    {firstIndAddr : Addr64} {firstCtorKeys : List (Key .anon)} {k : Addr64} :
    ∀ {lcs : List LoadedConst} {out : List (ConstantInfo .anon)},
      (∀ lc ∈ lcs, lc ∈ recsTrieLookup st.recsByMajor k) →
      collectExternalRecs rt b2m16PureAddr64 st indLvls numParams numInds kSingle?
        firstIndAddr firstCtorKeys lcs = some out →
      ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀
  | [], _, _, h, _, hm => by unfold collectExternalRecs at h; cases h; exact nomatch hm
  | lc :: rest, _, hsub, h, c₀, hm => by
    unfold collectExternalRecs at h
    cases h1 : convertLoadedRecLC rt b2m16PureAddr64 st indLvls numParams numInds kSingle?
        firstIndAddr firstCtorKeys lc with
    | none => rw [h1] at h; exact nomatch h
    | some rInfos =>
      rw [h1] at h; dsimp only at h
      cases h2 : collectExternalRecs rt b2m16PureAddr64 st indLvls numParams numInds kSingle?
          firstIndAddr firstCtorKeys rest with
      | none => rw [h2] at h; exact nomatch h
      | some restRs =>
        rw [h2] at h; cases h
        rcases mem_listAppendConstInfo.mp hm with hIn1 | hIn2
        · exact convertLoadedRecLC_origin (hsub lc List.mem_cons_self) h1 c₀ hIn1
        · exact collectExternalRecs_origin (fun x hx => hsub x (List.mem_cons_of_mem lc hx)) h2 c₀ hIn2

private theorem basisRecFallback?_reserved {k : Key .anon} {ci : ConstantInfo .anon}
    (h : basisRecFallback? k = some ci) : reservedBasisNames.contains ci.name = true := by
  unfold basisRecFallback? at h
  cases k with
  | id _ | aux _ _ => exact nomatch h
  | role r =>
    cases r <;> (cases h <;> decide)

private theorem synthRecFromParts_aux {cvT : ConstantVal .anon} {tty : Ix.Kernel.Expr .anon}
    {numParams indIndices : Nat} {large kFlag : Bool} {cs : List (ConstantVal .anon × Nat)}
    {out : List (ConstantInfo .anon)}
    (h : synthRecFromParts cvT tty numParams indIndices large kFlag cs = some out) :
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

private theorem synthRecName_isAux (firstKey : Key .anon) (c : Nat) :
    (synthRecName firstKey c).isAux = true := by
  cases c <;> rfl

private theorem synthRecCVs_aux {g : ClassGen .anon} {firstKey : Key .anon} {rlps : List LevelParam} :
    ∀ {c rem : Nat} {out : List (ConstantVal .anon)},
      synthRecCVs g firstKey rlps c rem = some out →
      ∀ cv ∈ out, cv.name.isAux = true
  | _, 0, _, h, _, hm => by unfold synthRecCVs at h; cases h; exact nomatch hm
  | c, rem + 1, _, h, cv, hm => by
    unfold synthRecCVs at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i _ hrest
    cases h
    cases hm with
    | head => exact synthRecName_isAux firstKey c
    | tail _ htl => exact synthRecCVs_aux hrest cv htl

private theorem synthRecInfos_aux {p : BlockShape .anon} {auxCount : Nat} {g : ClassGen .anon}
    {recCls : List Nat} {cvGsAll : List (ConstantVal .anon)} {rlvls : List Ix.Kernel.Level}
    {rulePrefix : Nat} :
    ∀ {c : Nat} {cvGs : List (ConstantVal .anon)} {Ms : List (TargetMajor .anon)}
      {out : List (ConstantInfo .anon)},
      (∀ cv ∈ cvGs, cv.name.isAux = true) →
      synthRecInfos p auxCount g recCls cvGsAll rlvls rulePrefix c cvGs Ms = some out →
      ∀ c₀ ∈ out, c₀.name.isAux = true
  | _, [], _, _, _, h, _, hm => by unfold synthRecInfos at h; cases h; exact nomatch hm
  | _, cvG :: _, [], _, _, h, _, _ => by unfold synthRecInfos at h; exact nomatch h
  | _, cvG :: _, _ :: _, _, haux, h, c₀, hm => by
    unfold synthRecInfos at h
    dsimp only at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    rename_i _ hrest
    cases h
    cases hm with
    | head => exact haux cvG List.mem_cons_self
    | tail _ htl =>
      exact synthRecInfos_aux (fun x hx => haux x (List.mem_cons_of_mem cvG hx)) hrest c₀ htl

private theorem synthBlockRecsGeneral_aux {trie : FinalTrie .anon}
    {indInfos ctorInfos : List (ConstantInfo .anon)} {numParams : Nat} {natOps : Bool}
    {out : List (ConstantInfo .anon)}
    (h : synthBlockRecsGeneral trie indInfos ctorInfos numParams natOps = some out) :
    ∀ c₀ ∈ out, c₀.name.isAux = true := by
  unfold synthBlockRecsGeneral at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  rename_i _ hcvs
  exact synthRecInfos_aux (synthRecCVs_aux hcvs) h

private theorem synthBlockRecs_origin {rt : WRoleTable} {st : LoadedEnv}
    {trieOpt : Option (FinalTrie .anon)} {indInfos ctorInfos : List (ConstantInfo .anon)}
    {numParams indIndices : Nat} {natOps : Bool} {out : List (ConstantInfo .anon)}
    (h : synthBlockRecs trieOpt indInfos ctorInfos numParams indIndices natOps = some out) :
    ∀ c₀ ∈ out, IndBlockMemberOrigin rt st c₀ := by
  unfold synthBlockRecs at h
  dsimp only at h
  split at h
  · rename_i recs hfast
    cases h
    cases indInfos with
    | nil => dsimp only at hfast; exact nomatch hfast
    | cons firstCi moreInds =>
      cases moreInds with
      | cons _ _ => cases firstCi <;> exact nomatch hfast
      | nil =>
        cases firstCi with
        | indInfo cvT _ =>
          dsimp only at hfast
          cases hfb : basisRecFallback? cvT.name with
          | some _ =>
            rw [hfb] at hfast; cases hfast
            intro c₀ hm
            cases hm with
            | head => exact Or.inr (Or.inl (basisRecFallback?_reserved hfb))
            | tail _ htl => exact nomatch htl
          | none =>
            rw [hfb] at hfast; dsimp only at hfast
            split at hfast; · exact nomatch hfast
            cases hpb : (piBindersFO cvT.type).2 with
            | sort resSort =>
              rw [hpb] at hfast; dsimp only at hfast
              split at hfast; · exact nomatch hfast
              intro c₀ hm; exact Or.inl (synthRecFromParts_aux hfast c₀ hm)
            | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
              rw [hpb] at hfast; exact nomatch hfast
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
          dsimp only at hfast; exact nomatch hfast
  · cases trieOpt with
    | none => exact nomatch h
    | some _ => intro c₀ hm; exact Or.inl (synthBlockRecsGeneral_aux h c₀ hm)

private theorem collectBlockRecs_origin {rt : WRoleTable} {st : LoadedEnv}
    {blockAddr : Addr64} {blkLC : LoadedConst} {c : WConstant} {ms : List WMutConst}
    {numParams indLvls : Nat} {refsTree : IdxDigestTree} {refKeysTree recurKeysTree : IdxKeyTree}
    {ctorKeys : List (Key .anon)} {numInline totalInlineRules : Nat} {inlineK? : Option Bool}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms) :
    ∀ {idx : Nat} {ms' : List WMutConst} {blockRecs : List (ConstantInfo .anon)},
      (∀ k x, ms'[k]? = some x → ms[idx + k]? = some x) →
      convertMutsIndBlock.collectBlockRecs rt b2m16PureAddr64 st blockAddr c numParams indLvls
        refsTree refKeysTree recurKeysTree ctorKeys numInline totalInlineRules inlineK? idx ms' =
        some blockRecs →
      ∀ c₀ ∈ blockRecs, IndBlockMemberOrigin rt st c₀
  | _, [], _, _, hBRecs, _, hm => by
    unfold convertMutsIndBlock.collectBlockRecs at hBRecs; cases hBRecs; exact nomatch hm
  | idx, m :: rest, blockRecs, hShift, hBRecs, c₀, hm => by
    have hShiftNext : ∀ k x, rest[k]? = some x → ms[Nat.succ idx + k]? = some x := fun k x hx => by
      have := hShift (k + 1) x hx
      rwa [show idx + (k + 1) = Nat.succ idx + k by omega] at this
    unfold convertMutsIndBlock.collectBlockRecs at hBRecs
    cases m with
    | recr r =>
      dsimp only at hBRecs
      split at hBRecs; · exact nomatch hBRecs
      split at hBRecs
      · rename_i _ _ hrInfo hrest
        cases hBRecs
        have hAt : ms[idx]? = some (.recr r) := hShift 0 (.recr r) rfl
        cases hm with
        | head =>
          exact Or.inr (Or.inr (Or.inl ⟨5, idx, none, blockAddr, Or.inr (Or.inl rfl),
            ⟨blkLC, ms, Or.inl hBlkLk, hBlkInfo, Or.inr (Or.inl ⟨rfl, ⟨r, hAt⟩, rfl⟩)⟩,
            convertWRec_name hrInfo⟩))
        | tail _ htl => exact collectBlockRecs_origin hBlkLk hBlkInfo hShiftNext hrest c₀ htl
      · exact nomatch hBRecs
    | indc _ =>
      dsimp only at hBRecs
      exact collectBlockRecs_origin hBlkLk hBlkInfo hShiftNext hBRecs c₀ hm
    | defn _ =>
      exact nomatch hBRecs

private theorem convertMutsIndBlock_origin {rt : WRoleTable} {st : LoadedEnv}
    {trieOpt : Option (FinalTrie .anon)} {blockAddr : Addr64}
    {blkLC : LoadedConst} {c : WConstant} {ms : List WMutConst} {natOps : Bool}
    {d : Declaration .anon}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (h : convertMutsIndBlock rt b2m16PureAddr64 st trieOpt blockAddr c ms natOps = some d) :
    ∃ block nP, d = .indDecl block nP ∧ ∀ c₀ ∈ block, IndBlockMemberOrigin rt st c₀ := by
  unfold convertMutsIndBlock at h
  dsimp only at h
  cases hnd : wMutConstsNoDefn ms with
  | false => rw [hnd] at h; exact nomatch h
  | true =>
  rw [hnd] at h; dsimp only at h
  cases hmr : mutsHasRecr ms with
  | true => rw [hmr] at h; exact nomatch h
  | false =>
  rw [hmr] at h; dsimp only at h
  cases hfi : findFirstIndc 0 ms with
  | none => rw [hfi] at h; exact nomatch h
  | some fp =>
  rw [hfi] at h; dsimp only at h
  obtain ⟨firstPos, firstInd⟩ := fp
  set refsTree := buildIdxDigestTree c.refs
  set refKeysTree := buildRefKeysTree rt c.refs
  set recurKeysTree := buildIdxKeyTree (mutRecurKeys rt b2m16PureAddr64 blockAddr 0 ms)
  set univsTree := buildIdxLevelTree (mapWUnivs c.univs)
  set ctx : ConvCtx := { refsTree, refKeysTree, recurKeysTree, univsTree, blobs := st.blobs }
  split at h; · exact nomatch h
  rename_i indInfos ctorInfos ctorKeys hInds
  have hIndsOrig : (∀ c₀ ∈ indInfos, IndBlockMemberOrigin rt st c₀) ∧
      (∀ c₀ ∈ ctorInfos, IndBlockMemberOrigin rt st c₀) := by
    clear h
    generalize hms : ms = ms' at hInds
    have hShift0 : ∀ k x, ms'[k]? = some x → ms[Nat.add 0 0 + k]? = some x :=
      fun k x hx => by rw [← hms] at hx; simpa using hx
    clear hms
    rw (occs := .pos [2]) [show (0 : Nat) = Nat.add 0 0 from rfl] at hInds
    generalize (Nat.add 0 0) = idx at hInds hShift0
    revert hInds; revert hShift0; revert ctorKeys; revert ctorInfos; revert indInfos; revert idx
    induction ms' with
    | nil =>
      intro _ _ _ _ _ hInds
      unfold convertMutsIndBlock.collectInds at hInds; cases hInds
      exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    | cons m rest ih =>
      intro idx _ _ _ hShift hInds
      have hShiftNext : ∀ k x, rest[k]? = some x → ms[Nat.succ idx + k]? = some x := fun k x hx => by
        have := hShift (k + 1) x hx
        rwa [show idx + (k + 1) = Nat.succ idx + k by omega] at this
      unfold convertMutsIndBlock.collectInds at hInds
      cases m with
      | indc ind =>
        dsimp only at hInds
        split at hInds; · exact nomatch hInds
        split at hInds; · exact nomatch hInds
        split at hInds; · exact nomatch hInds
        split at hInds; · exact nomatch hInds
        rename_i _ hctors
        split at hInds; · exact nomatch hInds
        rename_i _ _ _ hrest
        cases hInds
        have hAt : ms[idx]? = some (.indc ind) := hShift 0 (.indc ind) rfl
        obtain ⟨hI, hC⟩ := ih _ _ _ _ hShiftNext hrest
        refine ⟨fun c₀ hm => ?_, fun c₀ hm => ?_⟩
        · cases hm with
          | head =>
            exact Or.inr (Or.inr (Or.inl ⟨6, idx, none, blockAddr, Or.inr (Or.inr rfl),
              ⟨blkLC, ms, Or.inl hBlkLk, hBlkInfo, Or.inr (Or.inr (Or.inl ⟨rfl, ⟨ind, hAt⟩, rfl⟩))⟩,
              rfl⟩))
          | tail _ htl => exact hI c₀ htl
        · rcases mem_listAppendConstInfo.mp hm with h1 | h2
          · exact convertWCtors_origin hBlkLk hBlkInfo hAt (fun _ hct => hct) hctors c₀ h1
          · exact hC c₀ h2
      | recr _ =>
        dsimp only at hInds
        exact ih _ _ _ _ hShiftNext hInds
      | defn _ =>
        exact nomatch hInds
  split at h; · exact nomatch h
  rename_i blockRecs hBRecs
  have hBRecsOrig : ∀ c₀ ∈ blockRecs, IndBlockMemberOrigin rt st c₀ :=
    collectBlockRecs_origin hBlkLk hBlkInfo (fun k x hx => by simpa using hx) hBRecs
  try dsimp only at h
  split at h; · exact nomatch h
  rename_i extRecs hExtRecs
  have hExtOrig : ∀ c₀ ∈ extRecs, IndBlockMemberOrigin rt st c₀ :=
    collectExternalRecs_origin (fun _ hsel => selectRecsForInd_mem hsel) hExtRecs
  try dsimp only at h
  cases hall : listAppendConstInfo blockRecs extRecs with
  | nil =>
    rw [hall] at h; dsimp only at h
    cases hsyn : synthBlockRecs trieOpt indInfos ctorInfos firstInd.params firstInd.indices natOps with
    | none => rw [hsyn] at h; exact nomatch h
    | some _ =>
      rw [hsyn] at h; cases h
      refine ⟨_, firstInd.params, rfl, fun c₀ hm => ?_⟩
      rcases mem_listAppendConstInfo.mp hm with h1 | h23
      · exact hIndsOrig.1 c₀ h1
      · rcases mem_listAppendConstInfo.mp h23 with h2 | h3
        · exact hIndsOrig.2 c₀ h2
        · exact synthBlockRecs_origin hsyn c₀ h3
  | cons _ _ =>
    rw [hall] at h; cases h
    refine ⟨_, firstInd.params, rfl, fun c₀ hm => ?_⟩
    rcases mem_listAppendConstInfo.mp hm with h1 | h23
    · exact hIndsOrig.1 c₀ h1
    · rcases mem_listAppendConstInfo.mp h23 with h2 | h3
      · exact hIndsOrig.2 c₀ h2
      · rw [← hall] at h3
        rcases mem_listAppendConstInfo.mp h3 with hB | hE
        · exact hBRecsOrig c₀ hB
        · exact hExtOrig c₀ hE

private def MutsDefnDeclShape (rt : WRoleTable) (st : LoadedEnv) (blockAddr : Addr64)
    (d : Declaration .anon) : Prop :=
  ∃ (idx : Nat) (cv : ConstantVal .anon),
    LoadedBlockProjOrigin st 7 idx none blockAddr ∧
    cv.name = keyOfAddr rt (b2m16PureAddr64 (serWProjConstant 7 idx none blockAddr)) ∧
    ((∃ val hint, d = .defnDecl cv val hint) ∨
     (∃ val, d = .thmDecl cv val) ∨
     (∃ val, d = .opaqueDecl cv val))

private theorem convertMutsDefnBlock_origin {rt : WRoleTable} {st : LoadedEnv}
    {blockAddr : Addr64} {blkLC : LoadedConst} {c : WConstant} {ms : List WMutConst}
    {ds : List (Declaration .anon)} {pre : Bool}
    (hBlkLk : constTrieLookup st.consts blockAddr = some blkLC)
    (hBlkInfo : blkLC.c.info = .muts ms)
    (h : convertMutsDefnBlock rt b2m16PureAddr64 st blockAddr c ms = some (ds, pre)) :
    ∀ d ∈ ds, MutsDefnDeclShape rt st blockAddr d := by
  unfold convertMutsDefnBlock at h
  dsimp only at h
  set conv : ConvCtx :=
    { refsTree := buildIdxDigestTree c.refs
      refKeysTree := buildRefKeysTree rt c.refs
      recurKeysTree := buildIdxKeyTree (mutRecurKeys rt b2m16PureAddr64 blockAddr 0 ms)
      univsTree := buildIdxLevelTree (mapWUnivs c.univs)
      blobs := st.blobs }
  set rctx := mkRootConvCtx conv c.binders c.sharing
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

/-- **Builder backward provenance:** every `Declaration .anon` emitted by
`buildDeclsFromLoaded rt b2m16PureAddr64 st` satisfies `DeclFromLoaded rt st d`. -/
theorem buildDeclsFromLoaded_decl_source {rt : WRoleTable} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (h : buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk)) :
    ∀ d ∈ ds, DeclFromLoaded rt st d := by
  unfold buildDeclsFromLoaded at h
  dsimp only at h
  split at h; · exact nomatch h
  rename_i ds' pre1 hbl
  have hdsEq : ds = ds' := by
    split at h
    · cases h; rfl
    · split at h
      · exact nomatch h
      · split at h
        · cases h; rfl
        · exact nomatch h
  subst hdsEq
  have hrevInv : ∀ d ∈ ([] : List (Declaration .anon)), DeclFromLoaded rt st d :=
    fun _ hm => nomatch hm
  generalize (.empty : AddrNatTrie) = emitted at hbl
  generalize ([] : List (Declaration .anon)) = revDs at hbl hrevInv
  generalize true = pre0 at hbl
  generalize st.order = ord at hbl
  revert hrevInv; revert hbl; revert pre0; revert revDs; revert emitted
  induction ord with
  | nil =>
    intro _ _ _ hbl hrevInv
    unfold buildDeclsFromLoaded.buildList at hbl
    cases hbl
    intro d hm
    exact hrevInv d (mem_listReverseDecl.mp hm)
  | cons addr rest ih =>
    intro emitted revDs _ hbl hrevInv
    unfold buildDeclsFromLoaded.buildList at hbl
    cases hasm : addrSetContains st.assumedSet addr with
    | true => rw [hasm] at hbl; exact ih _ _ _ hbl hrevInv
    | false =>
      rw [hasm] at hbl; dsimp only at hbl
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at hbl; exact nomatch hbl
      | some lc =>
        rw [hlk] at hbl; dsimp only at hbl
        cases hinfo : lc.c.info with
        | defn _ | axio _ | quot _ =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hsing : wSingletonToDeclPre rt addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hsing] at hbl; exact nomatch hbl
          | some res =>
            rw [hsing] at hbl; dsimp only at hbl
            apply ih _ _ _ hbl
            intro x hx
            cases hx with
            | head => exact Or.inl ⟨addr, lc, res.2, hlk, by rw [hinfo]; trivial, hsing⟩
            | tail _ ht => exact hrevInv x ht
        | recr r =>
          rw [hinfo] at hbl; dsimp only at hbl
          split at hbl
          · split at hbl
            · exact ih _ _ _ hbl hrevInv
            · exact nomatch hbl
          · exact nomatch hbl
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at hbl; exact ih _ _ _ hbl hrevInv
        | muts ms =>
          rw [hinfo] at hbl; dsimp only at hbl
          cases hemit : addrSetContains emitted addr with
          | true => rw [hemit] at hbl; exact ih _ _ _ hbl hrevInv
          | false =>
            rw [hemit] at hbl; dsimp only at hbl
            cases hindc : mutsHasIndc ms with
            | true =>
              rw [hindc] at hbl; dsimp only at hbl
              split at hbl; · exact nomatch hbl
              cases h1 : convertMutsIndBlock rt b2m16PureAddr64 st none addr lc.c ms with
              | some dInd =>
                rw [h1] at hbl; dsimp only at hbl
                obtain ⟨blk, nP, rfl, horig⟩ := convertMutsIndBlock_origin hlk hinfo h1
                apply ih _ _ _ hbl
                intro x hx
                cases hx with
                | head => exact Or.inr (Or.inl ⟨blk, nP, rfl, horig⟩)
                | tail _ ht => exact hrevInv x ht
              | none =>
                rw [h1] at hbl; dsimp only at hbl
                cases hplan : planDeclsFinalLoop false
                    { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                    (listReverseDecl revDs) with
                | none => rw [hplan] at hbl; exact nomatch hbl
                | some acc =>
                  rw [hplan] at hbl; dsimp only at hbl
                  cases h2 : convertMutsIndBlock rt b2m16PureAddr64 st (some acc.trie) addr lc.c ms with
                  | none => rw [h2] at hbl; exact nomatch hbl
                  | some dInd =>
                    rw [h2] at hbl; dsimp only at hbl
                    obtain ⟨blk, nP, rfl, horig⟩ := convertMutsIndBlock_origin hlk hinfo h2
                    apply ih _ _ _ hbl
                    intro x hx
                    cases hx with
                    | head => exact Or.inr (Or.inl ⟨blk, nP, rfl, horig⟩)
                    | tail _ ht => exact hrevInv x ht
            | false =>
              rw [hindc] at hbl; dsimp only at hbl
              cases hallR : mutsAllRecr ms with
              | true =>
                rw [hallR] at hbl; dsimp only at hbl
                split at hbl
                · exact ih _ _ _ hbl hrevInv
                · exact nomatch hbl
              | false =>
                rw [hallR] at hbl; dsimp only at hbl
                cases hdef : convertMutsDefnBlock rt b2m16PureAddr64 st addr lc.c ms with
                | none => rw [hdef] at hbl; exact nomatch hbl
                | some res =>
                  rw [hdef] at hbl; dsimp only at hbl
                  have hDefOrig : ∀ x ∈ res.1, MutsDefnDeclShape rt st addr x :=
                    convertMutsDefnBlock_origin hlk hinfo hdef
                  apply ih _ _ _ hbl
                  intro x hx
                  rcases mem_listRevPrependDecl.mp hx with h1 | h2
                  · obtain ⟨idx, cv, hproj, hname, hcs⟩ := hDefOrig x h1
                    exact Or.inr (Or.inr ⟨idx, addr, cv, hproj, hname, hcs⟩)
                  · exact hrevInv x h2

/-! ### Master Byte-Tied Kept-In Theorem (`singleton_keptIn_of_origin`) -/

/-- Combined builder + kernel provenance of a constant `ci` stored in an accepted environment `env`. -/
def ConstOriginInLoaded (rt : WRoleTable) (st : LoadedEnv) (ci : ConstantInfo .anon) : Prop :=
  ∃ d : Declaration .anon, DeclFromLoaded rt st d ∧ StoredFromDecl d ci

/-- Exact byte-tied singleton match: `ci` was installed directly from `wSingletonToDeclPre`
on `(addr, c)` (exact `levelParams`, exact kind, `Rules.Annot 0 declTy ci.toConstantVal.type`,
and `Rules.Annot 0 declVal ciVal`). -/
def DeclMatchesSingleton (rt : WRoleTable) (blobs : BlobTrie)
    (addr : Addr64) (c : WConstant) (ci : ConstantInfo .anon) : Prop :=
  ∃ (hintTag : Nat) (d : Declaration .anon) (pre1 : Bool),
    wSingletonToDeclPre rt addr c (hintOfTag hintTag) blobs = some (d, pre1) ∧
    StoredFromDecl d ci

theorem serWProjConstant_parse_ne_defn_axio {v idx : Nat} {optCidx : Option Nat}
    {blk : Addr64} {pc : ParsedWConst}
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
          cases h3 : (parseAddr64 (parseTagN0Small (parseTagN0Small rest).rest).rest).ok <;> rw [h3] at hok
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
        cases h2 : (parseAddr64 (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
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
        cases h2 : (parseAddr64 (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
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
        cases h2 : (parseAddr64 (parseTagN0Small rest).rest).ok <;> rw [h2] at hok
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

theorem wSingletonToDeclPre_decl_name {rt : WRoleTable}
    {srcAddr : Addr64} {c : WConstant} {hint : ReducibilityHint} {blobs : BlobTrie}
    {d₀ : Declaration .anon} {pre1 : Bool}
    (h : wSingletonToDeclPre rt srcAddr c hint blobs = some (d₀, pre1)) :
    match d₀ with
    | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
      cv.name = keyOfAddr rt srcAddr
    | .quotDecl _ _ => True
    | .basisDecl _ | .indDecl _ _ => False := by
  unfold wSingletonToDeclPre at h
  dsimp only at h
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
        cases h; rfl
      | unsaf | part => rw [hs] at h; exact nomatch h
    | thm =>
      rw [hk] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases h; rfl
    | opaq =>
      rw [hk] at h; dsimp only at h
      cases hs : wd.safety with
      | unsaf => rw [hs] at h; exact nomatch h
      | safe | part =>
        rw [hs] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases h; rfl
  | axio a =>
    rw [hinfo] at h; dsimp only at h
    cases hu : a.isUnsafe with
    | true => rw [hu] at h; exact nomatch h
    | false =>
      rw [hu] at h; dsimp only at h
      split at h; · exact nomatch h
      · cases h; rfl
      · cases h; rfl
  | quot _ =>
    rw [hinfo] at h; dsimp only at h
    split at h; · exact nomatch h
    · cases h; trivial
    · cases h; trivial
  | recr _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ | muts _ =>
    rw [hinfo] at h; exact nomatch h

/-- **Master Byte-Tied Kept-In Theorem:**
for ANY singleton `.defn` (`.defn`/`.thm`/`.opaq`) or `.axio` constant `(addr, raw)` with
`b2m16PureAddr64 raw = addr` and `parseWConstantWithRefs raw = some pc` that is stored at
`env.find? (keyOfAddr rt addr) = some ci` in a verified environment with `ConstOriginInLoaded`:
EITHER
1. `DeclMatchesSingleton rt st.blobs addr pc.c ci` (exact byte-tied constant:
   exact kind, `levelParams`, and `Rules.Annot 0 declTy ci.toConstantVal.type`), OR
2. `reservedBasisNames.contains (keyOfAddr rt addr) = true` (one of the 19 pinned basis roles —
   impossible for every `.id _` key and all 89 non-basis roles), OR
3. `Blake3CollisionAt raw` (`∃ raw', raw' ≠ raw ∧ b2m16PureAddr64 raw' = b2m16PureAddr64 raw`). -/
theorem singleton_keptIn_of_origin {p : VerifyParams} {rAddr addr : Addr64}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {raw : ByteList} {pc : ParsedWConst}
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hOrig : ConstOriginInLoaded rt st ci)
    (hHash : b2m16PureAddr64 raw = addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a)) :
    DeclMatchesSingleton rt st.blobs addr pc.c ci ∨
    reservedBasisNames.contains (keyOfAddr rt addr) = true ∨
    Blake3CollisionAt raw := by
  have hciName : ci.name = keyOfAddr rt addr := find?_name_eq hFind
  have hOkAddr : Addr64Ok addr := hHash ▸ addr64Ok_b2m16PureAddr64 raw
  have hNotAux : ci.name.isAux = false := hciName ▸ keyOfAddr_isAux_false rt addr
  have hProjColl : ∀ (v idx : Nat) (optCidx : Option Nat) (blk : Addr64),
      (v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) →
      keyOfAddr rt (b2m16PureAddr64 (serWProjConstant v idx optCidx blk)) = keyOfAddr rt addr →
      Blake3CollisionAt raw := by
    intro v idx optCidx blk hv hkeyDirect
    have hEqAddr : b2m16PureAddr64 (serWProjConstant v idx optCidx blk) = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (addr64Ok_b2m16PureAddr64 _) hOkAddr hkeyDirect
    refine ⟨serWProjConstant v idx optCidx blk, ?_, hEqAddr.trans hHash.symm⟩
    intro hRawEq
    have hpProj : parseWConstantWithRefs (serWProjConstant v idx optCidx blk) = some pc :=
      hRawEq ▸ hParse
    obtain ⟨hNoDefn, hNoAxio⟩ := serWProjConstant_parse_ne_defn_axio hv hpProj
    rcases hKind with ⟨wd, hwd⟩ | ⟨a, ha⟩
    · exact hNoDefn wd hwd
    · exact hNoAxio a ha
  have hRecColl : ∀ (recAddr : Addr64) (recC : WConstant) (r : WRec),
      AuthConstStoreEq p.index recAddr recC →
      recC.info = .recr r →
      keyOfAddr rt recAddr = keyOfAddr rt addr →
      Blake3CollisionAt raw := by
    intro recAddr recC r hAuth hRecInfo hkeyDirect
    obtain ⟨recRaw, recPC, hRead, hRecParse, hRecCEq⟩ := hAuth
    obtain ⟨_, hRecHash⟩ := readAuth_sound hRead
    have hAddrEq : recAddr = addr :=
      keyOfAddr_inj_of_authRoleTable hRT (hRecHash ▸ addr64Ok_b2m16PureAddr64 recRaw) hOkAddr hkeyDirect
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
  rcases hdFrom with ⟨srcAddr, lc, pre1, hlk, _, hsing⟩ | ⟨block, nP, rfl, hBlk⟩ | ⟨idx, blk, cv, _, hcvName, hdMuts⟩
  · have hd0Name := wSingletonToDeclPre_decl_name hsing
    have hSelfOrBasis : ci.name = keyOfAddr rt srcAddr ∨ PinnedBasis ci := by
      cases d with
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
    rcases hSelfOrBasis with hEqKey | hPin
    · rw [hciName] at hEqKey
      obtain ⟨srcRaw, srcPC, hSrcRead, hSrcParse, hSrcCEq⟩ := hInv.consts srcAddr lc hlk
      obtain ⟨_, hSrcHash⟩ := readAuth_sound hSrcRead
      have hSrcAddrEq : srcAddr = addr :=
        keyOfAddr_inj_of_authRoleTable hRT (hSrcHash ▸ addr64Ok_b2m16PureAddr64 srcRaw) hOkAddr hEqKey.symm
      subst hSrcAddrEq
      by_cases hRawEq : srcRaw = raw
      · subst hRawEq
        rw [hParse] at hSrcParse
        cases hSrcParse
        rw [← hSrcCEq] at hsing
        exact Or.inl ⟨lc.hintTag, d, pre1, hsing, hStored⟩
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
        exact Or.inr (Or.inr (hProjColl v idx optCidx blk hv' hkey.symm))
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
      (hcvName.symm.trans hciCv.symm)))

/-- Exact annotation rigidity for constant references (`False`, `Empty`, alias `P`, etc.). -/
theorem rulesAnnot_const_eq {d : Nat} {k : Key .anon} {us : List Level} {e' : Ix.Kernel.Expr .anon}
    (h : Rules.Annot d (.const k us) e') : e' = .const k us := by
  cases h; rfl

/-- Extract the exact annotated type of a matched singleton constant (`DeclMatchesSingleton`). -/
theorem declMatchesSingleton_type_annot {rt : WRoleTable} {blobs : BlobTrie}
    {addr : Addr64} {c : WConstant} {ci : ConstantInfo .anon}
    (h : DeclMatchesSingleton rt blobs addr c ci)
    (hKind : (∃ wd, c.info = .defn wd) ∨ (∃ a, c.info = .axio a)) :
    ∃ (hintTag : Nat) (d₀ : Declaration .anon) (pre1 : Bool) (cv₀ : ConstantVal .anon),
      wSingletonToDeclPre rt addr c (hintOfTag hintTag) blobs = some (d₀, pre1) ∧
      (match d₀ with
       | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv => cv = cv₀
       | _ => False) ∧
      ci.toConstantVal.name = cv₀.name ∧
      ci.toConstantVal.levelParams = cv₀.levelParams ∧
      Rules.Annot 0 cv₀.type ci.toConstantVal.type := by
  obtain ⟨hintTag, d, pre1, hsing, hStored⟩ := h
  have hd0Kind : match d with
      | .defnDecl _ _ _ | .thmDecl _ _ | .opaqueDecl _ _ | .axiomDecl _ => True
      | _ => False := by
    unfold wSingletonToDeclPre at hsing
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
  cases d with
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

/-- Extract the exact annotated type AND value of a matched singleton `.defn`
(`wd.kind = .defn`, `wd.safety = .safe`). -/
theorem declMatchesSingleton_defn_annot {rt : WRoleTable} {blobs : BlobTrie}
    {addr : Addr64} {c : WConstant} {wd : WDef} {ci : ConstantInfo .anon}
    (h : DeclMatchesSingleton rt blobs addr c ci)
    (hInfo : c.info = .defn wd) (hKind : wd.kind = .defn) (hSafe : wd.safety = .safe) :
    ∃ (hintTag : Nat) (pre1 : Bool) (cv₀ : ConstantVal .anon) (val₀ type' val' : Ix.Kernel.Expr .anon),
      wSingletonToDeclPre rt addr c (hintOfTag hintTag) blobs =
        some (.defnDecl cv₀ val₀ (hintOfTag hintTag), pre1) ∧
      ci = .defnInfo { cv₀ with type := type' } val' (hintOfTag hintTag) ∧
      Rules.Annot 0 cv₀.type type' ∧
      Rules.Annot 0 val₀ val' := by
  obtain ⟨hintTag, d, pre1, hsing, hStored⟩ := h
  have hd0Shape : ∃ cv₀ val₀, d = .defnDecl cv₀ val₀ (hintOfTag hintTag) := by
    unfold wSingletonToDeclPre at hsing
    rw [hInfo] at hsing; dsimp only at hsing
    rw [hKind, hSafe] at hsing; dsimp only at hsing
    split at hsing; · exact nomatch hsing
    split at hsing; · exact nomatch hsing
    cases hsing; exact ⟨_, _, rfl⟩
  obtain ⟨cv₀, val₀, rfl⟩ := hd0Shape
  obtain ⟨type', val', rfl, hAnnTy, hAnnVal⟩ := hStored
  exact ⟨hintTag, pre1, cv₀, val₀, type', val', hsing, rfl, hAnnTy, hAnnVal⟩

/-! ### Claim-Bytes Self-Contained Frontier Discharge -/

/-- Purely syntactic claim-byte predicate asserting that a claim carries no assumption tree
(`optAsm = none` for `Check`/`CheckEnv`/`Eval`, or `Binding`/`Reveal`/`Contains`).
Inspects ONLY `claim` bytes, never `p.index`. -/
def ClaimBytesSelfContained (claim : ByteList) : Prop :=
  let hdr := parseClaimHeader claim
  match hdr.kind with
  | .check | .checkEnv =>
    let pCtx := parseClaimContext hdr.rest
    let pA := parseAddr64 pCtx.rest
    (parseOptAddr64 pA.rest).hasAddr = false
  | .eval =>
    let pCtx := parseClaimContext hdr.rest
    let pIn := parseAddr64 pCtx.rest
    let pOut := parseAddr64 pIn.rest
    (parseOptAddr64 pOut.rest).hasAddr = false
  | .binding | .reveal | .contains | .retired | .unknown => True

/-- **Claim-bytes discharge of `claimStoreFrontier = none`:**
any verifier consumer holding ONLY the claim bytes with `ClaimBytesSelfContained p.claim`
(i.e. `optAsm = none`, or a `Binding`/`Reveal`/`Contains` claim) unconditionally gets
`claimStoreFrontier p.index d0..d15 = none` without inspecting `p.index`. -/
theorem claimStoreFrontier_eq_none_of_claimBytes {p : VerifyParams}
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (hSC : ClaimBytesSelfContained p.claim) :
    claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = none := by
  unfold claimStoreFrontier
  cases hrc : p.index.readClaim ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ with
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
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (hKind : (parseClaimHeader p.claim).kind = .binding) :
    claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = none :=
  claimStoreFrontier_eq_none_of_claimBytes (by unfold ClaimBytesSelfContained; dsimp only; rw [hKind]; trivial)

/-! ## Section 4: Direct Per-Variant Semantic Soundness of `IxCCAiur.IxVM.verify` -/

/-- Full non-vacuous semantic conclusion for an accepted self-contained `Check` claim
under `IxCCAiur.IxVM.verify p d0..d15 = 1`. -/
def CheckSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pTarget : ParseAddr64)
    (pAsm : ParseOptAddr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .check ∧
    isCheckValidator hdr.validator = true ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddr64 pCtx.rest = pTarget ∧
    pTarget.ok = true ∧
    parseOptAddr64 pTarget.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    checkTrailingEvalRootStore p.index hdr.validator pAsm.rest = true ∧
    (ByteListOk p.claim → (hdr.validator = 3 ∨ hdr.validator = 4) →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.check
          { spec := addressOfAddr64 specDigest64
            binding := addressOfAddr64 pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfAddr64 pTarget.addr)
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
    BlobTrieAuthIn p st.blobs ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Full non-vacuous semantic conclusion for an accepted self-contained `CheckEnv` claim
under `IxCCAiur.IxVM.verify p d0..d15 = 1`. -/
def CheckEnvSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pRoot : ParseAddr64)
    (pAsm : ParseOptAddr64) (rt : WRoleTable) (st : LoadedEnv)
    (seeds : List Addr64) (env : Env .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .checkEnv ∧
    isCheckValidator hdr.validator = true ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddr64 pCtx.rest = pRoot ∧
    pRoot.ok = true ∧
    parseOptAddr64 pRoot.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    checkTrailingEvalRootStore p.index hdr.validator pAsm.rest = true ∧
    (ByteListOk p.claim → (hdr.validator = 3 ∨ hdr.validator = 4) →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.checkEnv
          { spec := addressOfAddr64 specDigest64
            binding := addressOfAddr64 pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
            bindingAssumed := Nat.beq hdr.validator 4
            literalClass := false }
          (addressOfAddr64 pRoot.addr)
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
    BlobTrieAuthIn p st.blobs ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Full non-vacuous semantic conclusion for an accepted self-contained `Eval` claim
under `IxCCAiur.IxVM.verify p d0..d15 = 1`. -/
def EvalSelfContainedSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pCtx : ParseClaimContext) (pIn pOut : ParseAddr64)
    (pAsm : ParseOptAddr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon)
    (hsem : EvalSound.EvalPairSemantic env (keyOfAddr rt pIn.addr) (keyOfAddr rt pOut.addr)),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .eval ∧
    hdr.validator = 3 ∧
    parseClaimContext hdr.rest = pCtx ∧
    pCtx.ok = true ∧
    parseAddr64 pCtx.rest = pIn ∧
    pIn.ok = true ∧
    parseAddr64 pIn.rest = pOut ∧
    pOut.ok = true ∧
    parseOptAddr64 pOut.rest = pAsm ∧
    pAsm.ok = true ∧
    pAsm.hasAddr = false ∧
    pAsm.rest = .nil ∧
    (ByteListOk p.claim →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.eval
          { spec := addressOfAddr64 specDigest64
            binding := addressOfAddr64 pCtx.bindingAddr
            axioms := if pCtx.hasAxioms then some (addressOfAddr64 pCtx.axiomsAddr) else none
            bindingAssumed := false
            literalClass := false }
          (addressOfAddr64 pIn.addr)
          (addressOfAddr64 pOut.addr)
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
    BlobTrieAuthIn p st.blobs ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Full non-vacuous semantic conclusion for an accepted `Binding` claim under
`IxCCAiur.IxVM.verify p d0..d15 = 1` (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`): unconditionally
delivers `BindingRoleShapes env`, `PrimEqnEnv env`, `PrimEqnEnv env.eraseThmVals`,
`∀ pe, PrimEnableValid pe env`, and `∀ pe, PrimEnableValidND pe env` alongside full
`LoadedEnvInv` and `ConstOriginInLoaded` provenance. -/
def BindingSemantic (V : Type w) [SetTheory V]
    (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pSpec pBind : ParseAddr64) (rt : WRoleTable) (st : LoadedEnv)
    (ctx : FinalEnv .anon) (env : Env .anon) (ev : Evidences .anon),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .binding ∧
    hdr.validator = 3 ∧
    parseAddr64 hdr.rest = pSpec ∧
    pSpec.ok = true ∧
    pSpec.addr = specDigest64 ∧
    parseAddr64 pSpec.rest = pBind ∧
    pBind.ok = true ∧
    pBind.rest = .nil ∧
    (ByteListOk p.claim →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.binding (addressOfAddr64 specDigest64) (addressOfAddr64 pBind.addr))) ∧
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
    BlobTrieAuthIn p st.blobs ∧
    (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)

/-- Semantic conclusion for an accepted `Contains` claim under `IxCCAiur.IxVM.verify p d0..d15 = 1`. -/
def ContainsSemantic (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pTree pTarget : ParseAddr64) (leaves : List Addr64),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .contains ∧
    hdr.validator = 0 ∧
    parseAddr64 hdr.rest = pTree ∧
    pTree.ok = true ∧
    parseAddr64 pTree.rest = pTarget ∧
    pTarget.ok = true ∧
    pTarget.rest = .nil ∧
    (ByteListOk p.claim →
      Ix.Claim.de (byteArrayOfByteList p.claim) =
        .ok (.contains (addressOfAddr64 pTree.addr) (addressOfAddr64 pTarget.addr))) ∧
    AuthATreeIn p pTree.addr leaves ∧
    pTarget.addr ∈ leaves

/-- Semantic conclusion for an accepted `Reveal` claim under `IxCCAiur.IxVM.verify p d0..d15 = 1`
(`S8-08` part 2): authenticates the claim header (`.reveal`, validator `0`), commitment address
`pComm.addr`, reveal-info payload `pInfo.val`, optional binding address `pBind`, and exhibits a
genuine BLAKE3 commitment preimage `cBytes` present in `p.consts` (`p.index.readConst pComm.addr =
some cBytes` and `b2m16PureAddr64 cBytes = pComm.addr`) satisfying `verifyRevealStreamWith`. -/
def RevealSemantic (p : VerifyParams) (d : Addr64) : Prop :=
  b2m16PureAddr64 p.claim = d ∧
  ∃ (hdr : ClaimHeader) (pComm : ParseAddr64) (pInfo : ParseRevealInfo)
    (pBind : ParseOptAddr64) (cBytes : ByteList),
    parseClaimHeader p.claim = hdr ∧
    hdr.ok = true ∧
    hdr.kind = .reveal ∧
    hdr.validator = 0 ∧
    parseAddr64 hdr.rest = pComm ∧
    pComm.ok = true ∧
    parseRevealInfo pComm.rest = pInfo ∧
    pInfo.ok = true ∧
    parseOptAddr64 pInfo.rest = pBind ∧
    pBind.ok = true ∧
    pBind.rest = .nil ∧
    (pComm.addr.lo, cBytes) ∈ p.consts ∧
    p.index.readConst pComm.addr = some cBytes ∧
    b2m16PureAddr64 cBytes = pComm.addr ∧
    verifyRevealStreamWith b2m16PureAddr64 cBytes pInfo.val pBind.hasAddr pBind.addr = true

/-- **Headline Theorem 1: Self-contained `Check` semantic soundness directly on
`IxCCAiur.IxVM.verify p d0..d15 = 1`.** -/
theorem verify_check_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = none) :
    CheckSelfContainedSemantic V p ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ with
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
            cases hseeds : seedsStored rt b2m16PureAddr64 st ctx.trie seeds with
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
                  set pTarget := parseAddr64 pCtx.rest with hpTarget
                  cases htok : pTarget.ok with
                  | false => rw [htok] at hprep; exact nomatch hprep
                  | true =>
                    rw [htok] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddr64 pTarget.rest with hpAsm
                    cases haok : pAsm.ok with
                    | false => rw [haok] at hprep; exact nomatch hprep
                    | true =>
                      rw [haok] at hprep; dsimp only at hprep
                      cases htr : checkTrailingEvalRootStore p.index hdr.validator pAsm.rest with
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
                                rw [hasm] at hprep; try dsimp only at hprep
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
                                        obtain ⟨hInv, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                          (default_loadedEnv_inv p.index)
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
                                          hpTarget.symm, htok, hpAsm.symm, haok, hasm, htr,
                                          ?_, loadRoleTableStore_sound hrt, ?_, hinert,
                                          hEnv, hB, hMod, hCons, hTargetStored,
                                          hInv, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                          hOrig⟩
                                        · intro hByteOk hVal34
                                          have hEnd := (checkTrailingEvalRootStore_3_4 hVal34).mp htr
                                          have hDe := wireCheck_refines_claimDe hByteOk hhdr.symm hok hKind hVal34
                                            hpCtx.symm hcok hpTarget.symm htok hpAsm.symm haok hEnd
                                          simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                        · intro hhasAx
                                          rw [hhasAx] at hax
                                          exact axiomsTreeOkStore_sound hax

/-- **Headline Theorem 2: Self-contained `CheckEnv` semantic soundness directly on
`IxCCAiur.IxVM.verify p d0..d15 = 1`.** -/
theorem verify_checkEnv_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = none) :
    CheckEnvSelfContainedSemantic V p ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ with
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
            cases hseeds : seedsStored rt b2m16PureAddr64 st ctx.trie seeds with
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
                  set pRoot := parseAddr64 pCtx.rest with hpRoot
                  cases hrok : pRoot.ok with
                  | false => rw [hrok] at hprep; exact nomatch hprep
                  | true =>
                    rw [hrok] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddr64 pRoot.rest with hpAsm
                    cases haok : pAsm.ok with
                    | false => rw [haok] at hprep; exact nomatch hprep
                    | true =>
                      rw [haok] at hprep; dsimp only at hprep
                      cases htr : checkTrailingEvalRootStore p.index hdr.validator pAsm.rest with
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
                                set ownedList := addr64ListToList (.cons hdLeaf tlLeaf)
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
                                            obtain ⟨hInv, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                              (default_loadedEnv_inv p.index)
                                              (default_loadedEnv_visitedStrict p.index)
                                              (fun a b hm => absurd hm (not_exit_mem_mkWorkItems false ownedList a b))
                                            have hAuthTree : AuthATreeIn p pRoot.addr ownedList := by
                                              have ht := loadAssumptionTreeStore_sound hrootRes.symm hrootOk
                                              rw [hleaves] at ht
                                              exact ht
                                            have hSeedsNe : ownedList ≠ [] := by
                                              change hdLeaf :: addr64ListToList tlLeaf ≠ []
                                              simp
                                            have hAllStored := seedsStored_sound hInv.consts hfind hseeds
                                            have hAllNonInert := anyAddrIsInertRole_eq_false hinert
                                            have hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci := by
                                              intro ci hci
                                              obtain ⟨d, hdMem, hStored⟩ := runCertifiedKernelTrie_keptIn V hrun ci hci
                                              exact ⟨d, buildDeclsFromLoaded_decl_source hbd d hdMem, hStored⟩
                                            refine ⟨hhash, hdr, pCtx, pRoot, pAsm, rt, st, ownedList, env,
                                              hhdr.symm, hok, hKind, hval, hpCtx.symm, hcok,
                                              hpRoot.symm, hrok, hpAsm.symm, haok, hasm, htr,
                                              ?_, loadRoleTableStore_sound hrt, ?_, hAuthTree, hSeedsNe,
                                              hEnv, hB, hMod, hCons,
                                              fun a ha => ⟨hAllNonInert a ha, hAllStored a ha⟩,
                                              hInv, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                              hOrig⟩
                                            · intro hByteOk hVal34
                                              have hEnd := (checkTrailingEvalRootStore_3_4 hVal34).mp htr
                                              have hDe := wireCheckEnv_refines_claimDe hByteOk hhdr.symm hok hKind hVal34
                                                hpCtx.symm hcok hpRoot.symm hrok hpAsm.symm haok hEnd
                                              simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                            · intro hhasAx
                                              rw [hhasAx] at hax
                                              exact axiomsTreeOkStore_sound hax

/-- **Headline Theorem 3: Self-contained `Eval` semantic soundness
directly on `IxCCAiur.IxVM.verify p d0..d15 = 1`.** -/
theorem verify_eval_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .eval)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = none) :
    EvalSelfContainedSemantic V p ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ with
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
                set pIn := parseAddr64 pCtx.rest with hpIn
                cases hiok : pIn.ok with
                | false => rw [hiok] at hprep; exact nomatch hprep
                | true =>
                  rw [hiok] at hprep; dsimp only at hprep
                  set pOut := parseAddr64 pIn.rest with hpOut
                  cases hook : pOut.ok with
                  | false => rw [hook] at hprep; exact nomatch hprep
                  | true =>
                    rw [hook] at hprep; dsimp only at hprep
                    set pAsm := parseOptAddr64 pOut.rest with hpAsm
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
                                      obtain ⟨hInv, hEnt⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
                                        (default_loadedEnv_inv p.index)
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
                                        hInv, blobTrieAuthStrict_to_verifyParams hInv.blobs,
                                        hOrig⟩
                                      · intro hByteOk
                                        have hDe := wireEval_refines_claimDe hByteOk hhdr.symm hok hKind hvalEq
                                          hpCtx.symm hcok hpIn.symm hiok hpOut.symm hook hpAsm.symm haok hprest
                                        simpa only [hasm, Bool.false_eq_true, ↓reduceIte] using hDe
                                      · intro hhasAx
                                        rw [hhasAx] at hax
                                        exact axiomsTreeOkStore_sound hax

/-- **Headline Theorem 4 (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`): `Binding` semantic soundness
directly on `IxCCAiur.IxVM.verify p d0..d15 = 1`.** Unconditionally delivers `BindingRoleShapes env`,
`PrimEqnEnv env`, `PrimEqnEnv env.eraseThmVals`, `∀ pe, PrimEnableValid pe env`, and
`∀ pe, PrimEnableValidND pe env` alongside full `LoadedEnvInv` and `ConstOriginInLoaded`. -/
theorem verify_binding_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .binding) :
    BindingSemantic V p ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ with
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
      obtain ⟨hInv, _⟩ := collectStoreFuel_selfContained_authStrict claimWalkFuel hcol
        (default_loadedEnv_inv p.index)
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
        hInv, blobTrieAuthStrict_to_verifyParams hInv.blobs,
        hOrig⟩
      intro hByteOk
      have hSpecEq : addr64Eq pSpec.addr specDigest64 = true := by
        rw [hSpecAddr]; exact addr64Eq_refl specDigest64
      exact wireBinding_refines_claimDe hByteOk hhdr.symm hok hKind hvalEq
        hpSpec hSpecOk hSpecEq hpBind hBindOk hBindRest

/-- Any verified typing environment `envT` extending a `PrimEqnEnv`-certified Binding
environment `envB` (`EnvExt envB envT`) inherits `Ix.Kernel.PrimEnableValid pe envT`. -/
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
`IxCCAiur.IxVM.verify p d0..d15 = 1`.** -/
theorem verify_contains_semantic
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .contains) :
    ContainsSemantic p ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ with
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
        set pTree := parseAddr64 hdr.rest with hpTree
        cases htok : pTree.ok with
        | false => rw [htok] at h; exact nomatch h
        | true =>
          rw [htok] at h; dsimp only at h
          set pTarget := parseAddr64 pTree.rest with hpTarget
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
                cases hmem : addr64InList pTarget.addr tRes.leaves with
                | false => rw [hmem] at h; exact nomatch h
                | true =>
                  refine ⟨hhash, hdr, pTree, pTarget, addr64ListToList tRes.leaves,
                    hhdr.symm, hok, hKind, hvalEq, hpTree.symm, htok,
                    hpTarget.symm, htgok, hrest, ?_,
                    loadAssumptionTreeStore_sound htRes.symm htrok,
                    digestWordsInList_mem hmem⟩
                  intro hByteOk
                  exact wireContains_refines_claimDe hByteOk hhdr.symm hok hKind hvalEq
                    hpTree.symm htok hpTarget.symm htgok hrest

/-- **Headline Theorem 6 (`S8-08` part 2): `Reveal` commitment-preimage semantic soundness directly
on `IxCCAiur.IxVM.verify p d0..d15 = 1`.** -/
theorem verify_reveal_semantic
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .reveal) :
    RevealSemantic p ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ := by
  unfold IxCCAiur.IxVM.verify verifyClaimStore at h
  cases hrc : p.index.readClaim ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ with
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
        set pComm := parseAddr64 hdr.rest with hpComm
        cases hcok : pComm.ok with
        | false => rw [hcok] at h; exact nomatch h
        | true =>
          rw [hcok] at h; dsimp only at h
          set pInfo := parseRevealInfo pComm.rest with hpInfo
          cases hiok : pInfo.ok with
          | false => rw [hiok] at h; exact nomatch h
          | true =>
            rw [hiok] at h; dsimp only at h
            set pBind := parseOptAddr64 pInfo.rest with hpBind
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
                  cases hrev : verifyRevealStreamWith b2m16PureAddr64 cBytes pInfo.val pBind.hasAddr pBind.addr with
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
    (p : VerifyParams) (d : Addr64) : Prop where
  | check : CheckSelfContainedSemantic V p d → VerifySelfContainedSemantic V p d
  | checkEnv : CheckEnvSelfContainedSemantic V p d → VerifySelfContainedSemantic V p d
  | eval : EvalSelfContainedSemantic V p d → VerifySelfContainedSemantic V p d
  | binding : BindingSemantic V p d → VerifySelfContainedSemantic V p d

/-- **Unified Non-Vacuous Headline Theorem:**
whenever `IxCCAiur.IxVM.verify p d0..d15 = 1` on a self-contained kernel-checked claim
(`Eval`, `Check`, `CheckEnv`, or `Binding`) with `claimStoreFrontier = none`, the full
claim-tied semantic conclusion `VerifySelfContainedSemantic V p ⟨d0..d15⟩` holds in every
set theory `V`. -/
theorem verify_selfContained_semantic (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind :
      let hdr := parseClaimHeader p.claim
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hNoAsm : claimStoreFrontier p.index d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = none) :
    VerifySelfContainedSemantic V p ⟨⟨d0, d1, d2, d3, d4, d5, d6, d7⟩, ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩⟩ := by
  rcases hKind with hk | hk | hk | hk
  · exact .eval (verify_eval_selfContained_semantic V h hk hNoAsm)
  · exact .check (verify_check_selfContained_semantic V h hk hNoAsm)
  · exact .checkEnv (verify_checkEnv_selfContained_semantic V h hk hNoAsm)
  · exact .binding (verify_binding_semantic V h hk)

/-- **Formal Anti-Vacuity Certification:**
every case of `VerifySelfContainedSemantic V p d` yields a certified environment `env` that is
strictly non-empty (`env.consts ≠ []`), proving `Env.empty` can never witness any accepted
self-contained `Check`, `CheckEnv`, `Eval`, or `Binding` claim. -/
theorem verifySelfContainedSemantic_nonempty_env (V : Type w) [SetTheory V]
    {p : VerifyParams} {d : Addr64}
    (h : VerifySelfContainedSemantic V p d) :
    ∃ env : Env .anon,
      env.consts ≠ [] ∧
      EnvModelT V .verified env ∧
      KernelModelBundle V env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env := by
  cases h with
  | check hc =>
    obtain ⟨_, _, _, _, _, _, _, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hEnv, hB, hM, hC, hSeed, _, _, _⟩ := hc
    exact ⟨env, seedStoredInEnv_env_nonempty hSeed, hEnv, hB, hM, hC⟩
  | checkEnv hce =>
    obtain ⟨_, _, _, _, _, _, _, seeds, env, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hNe, hEnv, hB, hM, hC, hAll, _, _, _⟩ := hce
    cases seeds with
    | nil => exact absurd rfl hNe
    | cons s0 _ =>
      exact ⟨env, seedStoredInEnv_env_nonempty (hAll s0 (List.Mem.head _)).2, hEnv, hB, hM, hC⟩
  | eval he =>
    obtain ⟨_, _, _, _, _, _, _, _, env, hsem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hEnv, hB, hM, hC, _, _, _, _, _, _, _⟩ := he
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
      _, _, _, _, _, _, _, hEnv, hB, hM, hC, hSeeds, _, _, _, _, _, _, _, _, _⟩ := hb
    obtain ⟨bNat, hbNat, hidxNat⟩ := hallR .nat
    have hni : roleIdxIsNeverInstalled bNat.roleIdx = false := by
      rw [hidxNat]; decide
    exact ⟨env, seedStoredInEnv_env_nonempty (hSeeds bNat hbNat hni), hEnv, hB, hM, hC⟩

/-! ## Section 5B: Byte-Tied `no-False`, `SeedsInhabited`, and Alias-`False` Refutations -/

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
    (addr : Addr64) : Prop :=
  ∃ raw pc,
    (addr.lo, raw) ∈ p.consts ∧
    b2m16PureAddr64 raw = addr ∧
    parseWConstantWithRefs raw = some pc ∧
    match pc.c.info with
    | .muts ms =>
      ms ≠ [] ∧
      (∀ (idx : Nat) (m : WMutConst), ms[idx]? = some m →
        (∃ ci, env.find? (keyOfAddr rt (mutMemberProjAddr b2m16PureAddr64 addr idx m)) = some ci ∧
          ConstOriginInLoaded rt st ci ∧
          ∀ (M : Ix.Kernel.Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V),
            ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧
              SetTheory.Mem (M.cval ci.name φ) T) ∧
        match m with
        | .indc ind =>
          ∀ ct ∈ ind.ctors,
            ∃ ci, env.find? (keyOfAddr rt (mutCtorProjAddr b2m16PureAddr64 addr idx ct.cidx)) = some ci ∧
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
    {rt : WRoleTable} {p : VerifyParams} {st : LoadedEnv} {env : Env .anon} {addr : Addr64}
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
    {env : Env .anon} {addr : Addr64} {raw : ByteList} {pc : ParsedWConst}
    (hSeed : SeedStoredInEnv rt p env addr)
    (hHash : b2m16PureAddr64 raw = addr)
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

private theorem singleton_false_collision {p : VerifyParams} {rAddr addr : Addr64}
    {rt : WRoleTable} {st : LoadedEnv} {env : Env .anon} {ci : ConstantInfo .anon}
    {raw : ByteList} {pc : ParsedWConst}
    (hRT : AuthRoleTableIn p rAddr rt)
    (hInv : LoadedEnvInv p.index st)
    (hOrig : ∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci)
    (hCons : Ix.Kernel.Consistent env)
    (hFind : env.find? (keyOfAddr rt addr) = some ci)
    (hHash : b2m16PureAddr64 raw = addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hKind : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : reservedBasisNames.contains (keyOfAddr rt addr) = false)
    (hTypeFalse : ∀ hintTag d₀ pre1,
      wSingletonToDeclPre rt addr pc.c (hintOfTag hintTag) st.blobs = some (d₀, pre1) →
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

private theorem wSingletonToDeclPre_defn_lps_nil {rt : WRoleTable} {addr : Addr64}
    {c : WConstant} {wd : WDef} {hint : ReducibilityHint} {blobs : BlobTrie}
    {cv₀ : ConstantVal .anon} {val₀ : Ix.Kernel.Expr .anon} {hint' : ReducibilityHint} {pre1 : Bool}
    (hInfo : c.info = .defn wd) (hKind : wd.kind = .defn) (hSafe : wd.safety = .safe)
    (hLvls : wd.lvls = 0)
    (h : wSingletonToDeclPre rt addr c hint blobs = some (.defnDecl cv₀ val₀ hint', pre1)) :
    cv₀.levelParams = [] := by
  unfold wSingletonToDeclPre at h
  rw [hInfo] at h; dsimp only at h
  rw [hKind, hSafe, hLvls] at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases h; rfl

/-- **Byte-Tied `Check` `SeedsInhabited` Theorem:**
every accepted self-contained `Check` claim yields an authenticated role table `rt`, collector
state `st`, and verified environment `env` with `Nonempty (Ix.Kernel.Model V env)`,
`Ix.Kernel.Consistent env`, and `SeedAllInhabited V rt p st env targetAddr` (storing every
covered constant with `ConstOriginInLoaded rt st ci` and set-theoretic type inhabitation in EVERY
`Model V env`). -/
theorem verify_check_seeds_inhabited (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      SeedAllInhabited V rt p st env
        (parseAddr64 (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSC
  obtain ⟨_, hdr, pCtx, pTarget, _, rt, st, env, hhdr, _, _, _, hpCtx, _, hpTarget, _,
    _, _, _, _, _, hRT, _, _, _, _, hMod, hCons, hSeed, hInv, hBlobs, hOrig⟩ :=
    verify_check_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpTarget
  exact ⟨rt, st, env, hRT, hInv, hBlobs, hMod, hCons,
    seedAllInhabited_of_stored V hSeed hOrig⟩

/-- **Byte-Tied `CheckEnv` `SeedsInhabited` Theorem:**
every accepted self-contained `CheckEnv` claim yields an authenticated role table `rt`, collector
state `st`, non-empty authenticated seed list `seeds`, and verified environment `env` with
`Nonempty (Ix.Kernel.Model V env)`, `Ix.Kernel.Consistent env`, and `SeedAllInhabited V rt p st env a`
for EVERY `a ∈ seeds`. -/
theorem verify_checkEnv_seeds_inhabited (V : Type w) [SetTheory V]
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      AuthATreeIn p (parseAddr64 (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds ∧
      seeds ≠ [] ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ a ∈ seeds, SeedAllInhabited V rt p st env a) := by
  have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes (d0 := d0) (d1 := d1) (d2 := d2) (d3 := d3)
    (d4 := d4) (d5 := d5) (d6 := d6) (d7 := d7)
      (d8 := d8) (d9 := d9) (d10 := d10) (d11 := d11) (d12 := d12) (d13 := d13) (d14 := d14) (d15 := d15) hSC
  obtain ⟨_, hdr, pCtx, pRoot, _, rt, st, seeds, env, hhdr, _, _, _, hpCtx, _, hpRoot, _,
    _, _, _, _, _, hRT, _, hAuthTree, hNe, _, _, hMod, hCons, hAll, hInv, hBlobs, hOrig⟩ :=
    verify_checkEnv_selfContained_semantic V h hKind hNoAsm
  subst hhdr; subst hpCtx; subst hpRoot
  exact ⟨rt, st, seeds, env, hRT, hAuthTree, hNe, hInv, hBlobs, hMod, hCons,
    fun a ha => seedAllInhabited_of_stored V (hAll a ha).2 hOrig⟩

/-! ## Section 6: Binding + Typing Composition -/

/-- Concrete role-table BLAKE3 collision between a `Binding` run `pB` and a typing run `pT`
sharing the role-table address `bindAddr`. -/
def RoleTableCollisionAt (pB pT : VerifyParams) (bindAddr : Addr64) : Prop :=
  ∃ rawB rawT : ByteList,
    (bindAddr.lo, rawB) ∈ pB.roles ∧
    (bindAddr.lo, rawT) ∈ pT.roles ∧
    rawB ≠ rawT ∧
    b2m16PureAddr64 rawB = bindAddr ∧
    b2m16PureAddr64 rawT = bindAddr

/-- **Binding + Self-Contained `Check` Composition (`§3.4`, `B2b-1`, `B2b-2`, `A2 N2/N3`):**
given an accepted `Binding` run `(pB, dB)` and an accepted self-contained `Check` run `(pT, dT)`
sharing `bindAddr`, EITHER `RoleTableCollisionAt pB pT bindAddr` OR both runs share the EXACT same
108-role table `rt`, with unconditional `BindingRoleShapes envB`, `PrimEqnEnv envB`,
`PrimEqnEnv envB.eraseThmVals`, native-op validity transport across BOTH `EnvExt envB X` AND
`EnvExtThmBlind envB X` (zero `PrimOpsPreserved`!), full models & consistency for both `envB` and
`envT`, and byte-tied `ConstOriginInLoaded` + `SeedStoredInEnv` for `Check`'s target. -/
theorem verify_binding_and_check_composed (V : Type w) [SetTheory V]
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .check)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let targetAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    BindingSemantic V pB ⟨⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩, ⟨dB8, dB9, dB10, dB11, dB12, dB13, dB14, dB15⟩⟩ ∧
    CheckSelfContainedSemantic V pT ⟨⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩, ⟨dT8, dT9, dT10, dT11, dT12, dT13, dT14, dT15⟩⟩ ∧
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
    (d4 := dT4) (d5 := dT5) (d6 := dT6) (d7 := dT7)
      (d8 := dT8) (d9 := dT9) (d10 := dT10) (d11 := dT11) (d12 := dT12) (d13 := dT13) (d14 := dT14) (d15 := dT15) hSC
  have hSemB := verify_binding_semantic V hB hKindB
  have hSemT := verify_check_selfContained_semantic V hT hKindT hNoAsm
  refine ⟨hSemB, hSemT, ?_⟩
  obtain ⟨_, hdrB, pSpec, pBind, rtB, stB, _, envB, _, hhdrB, _, _, _, hpSpec, _, _,
    hpBind, _, _, _, hRTB, hallB, _, hallE, _, _, _, _, _, _, _, _, _, hModB, hConsB,
    _, _, hbrS, hpe, hpeE, hPVal, hPValND, hInvB, _, hOrigB⟩ := hSemB
  obtain ⟨_, hdrT, pCtx, pTarget, _, rtT, stT, envT, hhdrT, _, _, _, hpCtx, _, hpTarget, _,
    _, _, _, _, _, hRTT, _, _, _, _, hModT, hConsT, hSeedT, hInvT, _, hOrigT⟩ := hSemT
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
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let rootAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    BindingSemantic V pB ⟨⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩, ⟨dB8, dB9, dB10, dB11, dB12, dB13, dB14, dB15⟩⟩ ∧
    CheckEnvSelfContainedSemantic V pT ⟨⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩, ⟨dT8, dT9, dT10, dT11, dT12, dT13, dT14, dT15⟩⟩ ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (seeds : List Addr64) (envB envT : Env .anon),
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
    (d4 := dT4) (d5 := dT5) (d6 := dT6) (d7 := dT7)
      (d8 := dT8) (d9 := dT9) (d10 := dT10) (d11 := dT11) (d12 := dT12) (d13 := dT13) (d14 := dT14) (d15 := dT15) hSC
  have hSemB := verify_binding_semantic V hB hKindB
  have hSemT := verify_checkEnv_selfContained_semantic V hT hKindT hNoAsm
  refine ⟨hSemB, hSemT, ?_⟩
  obtain ⟨_, hdrB, pSpec, pBind, rtB, stB, _, envB, _, hhdrB, _, _, _, hpSpec, _, _,
    hpBind, _, _, _, hRTB, hallB, _, hallE, _, _, _, _, _, _, _, _, _, hModB, hConsB,
    _, _, hbrS, hpe, hpeE, hPVal, hPValND, hInvB, _, hOrigB⟩ := hSemB
  obtain ⟨_, hdrT, pCtx, pRoot, _, rtT, stT, seeds, envT, hhdrT, _, _, _, hpCtx, _, hpRoot, _,
    _, _, _, _, _, hRTT, _, hAuthTree, hNe, _, _, hModT, hConsT, hAllT, hInvT, _, hOrigT⟩ := hSemT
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
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .eval)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let pIn := parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest
    let pOut := parseAddr64 pIn.rest
    BindingSemantic V pB ⟨⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩, ⟨dB8, dB9, dB10, dB11, dB12, dB13, dB14, dB15⟩⟩ ∧
    EvalSelfContainedSemantic V pT ⟨⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩, ⟨dT8, dT9, dT10, dT11, dT12, dT13, dT14, dT15⟩⟩ ∧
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
    (d4 := dT4) (d5 := dT5) (d6 := dT6) (d7 := dT7)
      (d8 := dT8) (d9 := dT9) (d10 := dT10) (d11 := dT11) (d12 := dT12) (d13 := dT13) (d14 := dT14) (d15 := dT15) hSC
  have hSemB := verify_binding_semantic V hB hKindB
  have hSemT := verify_eval_selfContained_semantic V hT hKindT hNoAsm
  refine ⟨hSemB, hSemT, ?_⟩
  obtain ⟨_, hdrB, pSpec, pBind, rtB, stB, _, envB, _, hhdrB, _, _, _, hpSpec, _, _,
    hpBind, _, _, _, hRTB, hallB, _, hallE, _, _, _, _, _, _, _, _, _, hModB, hConsB,
    _, _, hbrS, hpe, hpeE, hPVal, hPValND, hInvB, _, hOrigB⟩ := hSemB
  obtain ⟨_, hdrT, pCtx, pIn, pOut, _, rtT, stT, envT, hsem, hhdrT, _, _, _, hpCtx, _,
    hpIn, _, hpOut, _, _, _, _, _, _, hRTT, _, _, _, _, _, hModT, hConsT, _, hdef, _, _,
    hInvT, _, hOrigT⟩ := hSemT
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

/-- info: 'IxCCAiur.IxVM.VerifySemantics.keyOfAddr_inj_of_authRoleTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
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

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_check_seeds_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_seeds_inhabited

/-- info: 'IxCCAiur.IxVM.VerifySemantics.verify_checkEnv_seeds_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_seeds_inhabited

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
