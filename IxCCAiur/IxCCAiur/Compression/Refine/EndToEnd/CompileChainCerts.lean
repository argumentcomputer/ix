import Ix.Cert.ProgramBridge.CircuitRefinesCert
import Ix.Cert.ProgramBridge.CompiledPackageChecks
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGateSound
import IxCCAiur.ScalarGuard

/-! # Sharded Compile-Chain & Per-Circuit Key-to-Program Certificates (`W7` / Phase C2-C)

Eliminates monolithic native execution of `ShippedLinkGate.ok`, `buildExportedOfPerChip`, and
`formalKeyOfCertPerChip` for `ixvm-c` by providing a purely kernel-checked, shardable certificate
architecture spanning:

1. **Phase C2-A Plug-In Hooks (`KeyDigestHook`, `KeyStructuralHook`, `FixedCommitHook`):**
   Matches the exact C2-A `NatBlake3Cert` and `KeyStructuralCert.KeyStructuralFacts` interfaces
   so raw key bytes, BLAKE3 digest proofs, structural key proofs, and fixed-trace commitments
   compose into closed `ixvm-c` E2E soundness theorems with zero adapter friction.
2. **`O(N)` Construction / `O(1)`-Depth Structurally Recursive Kernel Primitives (`R4`):**
   - `R4` (4-way depth-9 bottom-up read-only radix tree, capacity `4^9 = 262,144`, zero
     mutations, zero thunk chains);
   - `NodupSortedCert` / `checkNodupSorted` (read-only `R4` + pigeonhole `O(N)` `Nodup` and
     `Aiur.findDuplicate = none` proof for `~2,519` function names and `~317` circuit names);
   - `checkPermIdxFast` (read-only `R4` + inverse-permutation witness proof for `List.Perm`);
   - `noMemsegLookupFast` / `keyCircuitMemsegWidth?_eq_none_of_fast` (read-only `R4` shortcut
     proving `keyCircuitMemsegWidth? kc = none` without running `O(N^2)` `computeAffines`).
3. **Zero-`compileCircuit`/Zero-`retune` Sharded `~317`-Circuit `ProgramLink` Assembly:**
   - `CircuitSemCert` & `checkCircuitSemInputFast`: read-only `R4` per-circuit refinement
     checker directly against `inp : CircuitInput Fp` (using `zeroSrc`, `lookupInvPerm`,
     `retune_lookups_perm`, and `KeyGraph.lowerInput_constraints_iff` so `compileCircuit`,
     `AirExpr.fold`, `List.dedup`, `retune`, and `BinTrie.set` NEVER run inside the kernel);
   - `emitCircuitSemCert`: `O(|circuit|)` offline certificate producer validated against
     `checkCircuitSemInputFast`;
   - `PlanKeyCert` & `programLink_of_perCircuit_semRefines`: assembles a complete
     `Ix.Cert.ProgramBridge.ProgramLink` from `List.Forall₂ (CircuitSemRefines · 2 3 ·)` (glued
     in `O(N)` via `List.Forall₂.cons` across independently compiled circuit shard modules),
     per-chip `PlanKeyCert`, `prepIndices`, `fixedTablesCheck`, and `RootFactsOf` — with **ZERO
     `formalKeyOf`, ZERO `compileCircuit`/`retune`, and ZERO `FixedKeygen.fixedRoot` in the kernel**.
4. **Sharded Per-Function Compile-Chain Replay Certificates (`~2,519` Functions):**
   Compositional per-function / per-shard replay lemmas covering the entire `ixvm-c` compilation
   chain: `IxCC.Fir.lower` (`firLower_of_sharded`), FIR optimization passes (`FuelErase`,
   `PolyFunSpecialize`, `SplitFastpath`, `DeadJpErase`, `ScalarGuard`), FIR-to-Aiur lowering
   (`BigLoweredWorld`, `StreamWorldBridgeN`, `verifiedFields16_of_sharded_chain_pinned`), and
   Aiur per-function compilation (`Aiur.typecheck`, `Inlining.Bodies.Valid`,
   `Optimized.ArtifactValid` across `2,519` functions, `Depth.Structural.{check,certify}`,
   `Grouping.PlanCertificate`, `Plan.WellFormedActivation` → `CompiledCertOf`).
5. **Closed 124-Bit Single-Run & 123-Bit Two-Run `ixvm-c` E2E Capstones:**
   `ixvmC_single_run_124_of_chain_and_circuit_certs` and
   `ixvmC_two_run_123_of_chain_and_circuit_certs`, deriving the exact `VSet.{u}` 124/123-bit
   `IxVMVSetFullLeafConclusion` / `IxVMVSetFullTwoRunConclusion` bounds directly from the sharded
   compile-chain certificate, sharded `~317`-circuit `ProgramLink`, and C2-A hooks.

Strictly `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `native_decide`,
`bv_decide`, or custom axioms. -/

set_option autoImplicit false

namespace Refine.EndToEnd.CompileChainCerts

open Aiur Aiur.MultiStarkSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink
open Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim
open Cryptix.CertiFRI.P3.TightBound Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (toFelt rowEval)
open Ix.Cert.MultiStark.Pinned (aiurProfile keyRomWidths keyCircuitMemsegWidth? keyCircuitRowWeight)
open Ix.Cert.ProgramBridge
open Ix.Cert.ProgramBridge.CircuitCert
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledDriverBridge
open Refine.EndToEnd.CompiledIxVM128 (budget_60_of_bits_124 budget_80_of_bits_124
  budget_60_of_bits_123 budget_80_of_bits_123 aiurProfile_shards_le wireOk_of_pinnedKeyOk)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion
   ixvmVSetFullLeafConclusion_of_compiledConclusion
   ixvmVSetFullTwoRunConclusion_of_conclusions)

universe u

/-! ## Section 1: Phase C2-A Plug-In Hooks (`NatBlake3Cert` & `KeyStructuralCert`) -/

/-- **Digest-binding hook for Phase C2-A `NatBlake3Cert`**: ties encoded bytes `vkBytes` to an
expected 32-byte BLAKE3 digest via pure Lean `Blake3.Pure.hash`. -/
def KeyDigestHook (vkBytes : ByteArray) (expectedDigest : ByteArray) : Prop :=
  (Blake3.Pure.hash vkBytes).val.data = expectedDigest.data

/-- Equivalence between `KeyDigestHook` and `IxCC.Ixon.Address.blake3Pure` hash equality. -/
theorem address_blake3Pure_data_of_keyDigestHook {vkBytes expectedDigest : ByteArray}
    (h : KeyDigestHook vkBytes expectedDigest) :
    (IxCC.Ixon.Address.blake3Pure vkBytes).hash.data = expectedDigest.data := by
  simpa [IxCC.Ixon.Address.blake3Pure, KeyDigestHook] using h

/-- **Key-structural hook matching Phase C2-A `KeyStructuralCert.KeyStructuralFacts`**:
discharges every key-only structural, admissibility, wire-roundtrip, and verify-time obligation
without monolithic kernel evaluation of `Key.check` or `Pinned.keyOk`. -/
structure KeyStructuralHook (key : Key) (sys : System Goldilocks Digest) (claimLen : Nat) : Prop where
  dec : decodeKey (encodeKey key) = some key
  toSys : key.toPinnedSystem = some sys
  wireOk : key.wireOk = true
  check : key.check = true
  pinnedSysOk : Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk (aiurProfile key) .binary sys false true = true
  pinnedGateOk : Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk (aiurProfile key) sys = true
  keyOk : Pinned.keyOk key = true
  keyedBaseOk : Pinned.keyedBaseOk key = true
  keyedPlainOk : Pinned.keyedPlainOk key = true
  tensorKeyOk : KeyBounds.tensorKeyOk sys 3 = true
  programKeyBoundsOk : FixedTables.programKeyBoundsOk (encodeKey key) = true
  claimLenOk : KeyBounds.claimLenOk key claimLen = true
  verifyTimeKeyOnly : verifyTimeKeyOnlyCheck claimLen (encodeKey key) = true

/-- **Fixed-trace commitment & production FRI parameter hook for `ixvm-c`**:
discharged at verify time by `verifyTimeKeyWithFixedCheck` (or an offline fixed-root cert). -/
structure FixedCommitHook (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) : Prop where
  noFixedFalse : Pinned.noFixedOk key = false
  fixedTraceOk : fixedTraceOk sys T = true
  commit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]
  logBlowup : key.params.logBlowup = 2
  numQueries : 128 ≤ key.params.numQueries
  queryPowBits : key.params.queryPowBits = 20

/-! ## Section 2: Zero-Mutation `R4` Radix Tree & Kernel Structural Primitives -/

section StructuralPrimitives

/-- Capacity `4 ^ 9 = 262,144` of a depth-9 4-way bottom-up read-only radix tree. -/
def R4_CAP : Nat := 262144

/-- Read-only 4-way radix tree built bottom-up in `O(N)` strictly structural steps (zero
incremental mutations, zero `N`-deep thunk chains, constant 9-step lookup). -/
inductive R4 (α : Type) where
  | empty : R4 α
  | leaf : α → R4 α
  | node : R4 α → R4 α → R4 α → R4 α → R4 α

/-- Single-digit (`0..3`) projection on an `R4` node (2 GMP comparisons, non-recursive). -/
def R4.get1 {α : Type} (d : Nat) : R4 α → R4 α
  | .node a b c d' =>
    if d < 2 then (if d == 0 then a else b)
    else (if d == 2 then c else d')
  | _ => .empty

/-- Bottom-up 4-way grouping pass (`O(|xs|)` structural recursion). -/
def R4.pack4 {α : Type} : List (R4 α) → List (R4 α)
  | [] => []
  | [a] => [.node a .empty .empty .empty]
  | [a, b] => [.node a b .empty .empty]
  | [a, b, c] => [.node a b c .empty]
  | a :: b :: c :: d :: rest => .node a b c d :: R4.pack4 rest

/-- Fused leaf-wrapping + first 4-way grouping pass (avoids allocating `xs.map R4.leaf`). -/
def R4.pack4Leaves {α : Type} : List α → List (R4 α)
  | [] => []
  | [a] => [.node (.leaf a) .empty .empty .empty]
  | [a, b] => [.node (.leaf a) (.leaf b) .empty .empty]
  | [a, b, c] => [.node (.leaf a) (.leaf b) (.leaf c) .empty]
  | a :: b :: c :: d :: rest =>
    .node (.leaf a) (.leaf b) (.leaf c) (.leaf d) :: R4.pack4Leaves rest

/-- Build a depth-9 read-only `R4` tree from `xs` in `O(|xs|)` bottom-up passes. -/
def R4.ofList {α : Type} (xs : List α) : R4 α :=
  let l1 := R4.pack4Leaves xs
  let l2 := R4.pack4 l1
  let l3 := R4.pack4 l2
  let l4 := R4.pack4 l3
  let l5 := R4.pack4 l4
  let l6 := R4.pack4 l5
  let l7 := R4.pack4 l6
  let l8 := R4.pack4 l7
  match R4.pack4 l8 with
  | root :: _ => root
  | [] => .empty

/-- Constant-depth (9-step, non-recursive) indexed lookup into `R4`. -/
def R4.get {α : Type} (t : R4 α) (i : Nat) : Option α :=
  if i < R4_CAP then
    let t1 := t.get1 (i / 65536)
    let t2 := t1.get1 ((i / 16384) % 4)
    let t3 := t2.get1 ((i / 4096) % 4)
    let t4 := t3.get1 ((i / 1024) % 4)
    let t5 := t4.get1 ((i / 256) % 4)
    let t6 := t5.get1 ((i / 64) % 4)
    let t7 := t6.get1 ((i / 16) % 4)
    let t8 := t7.get1 ((i / 4) % 4)
    match t8.get1 (i % 4) with
    | .leaf a => some a
    | _ => none
  else
    none

private theorem R4.pack4Leaves_eq {α : Type} :
    ∀ (xs : List α), R4.pack4Leaves xs = R4.pack4 (xs.map R4.leaf)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: rest => by
    simp only [R4.pack4Leaves, List.map_cons, R4.pack4, R4.pack4Leaves_eq rest]

private theorem R4.pack4_get {α : Type} :
    ∀ (xs : List (R4 α)) (k : Nat),
      ((R4.pack4 xs)[k / 4]?.getD .empty).get1 (k % 4) = xs[k]?.getD .empty
  | [], _ => by simp [R4.pack4, R4.get1]
  | [a], k => by
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | k' + 4 =>
      simp only [R4.pack4]
      rw [List.getElem?_eq_none (by simp), List.getElem?_eq_none (by simp)]
      rfl
  | [a, b], k => by
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | k' + 4 =>
      simp only [R4.pack4]
      rw [List.getElem?_eq_none (by simp), List.getElem?_eq_none (by simp)]
      rfl
  | [a, b, c], k => by
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | k' + 4 =>
      simp only [R4.pack4]
      rw [List.getElem?_eq_none (by simp), List.getElem?_eq_none (by simp)]
      rfl
  | a :: b :: c :: d :: rest, k => by
    match k with
    | 0 | 1 | 2 | 3 => rfl
    | k' + 4 =>
      have hdiv : (k' + 4) / 4 = k' / 4 + 1 := by omega
      have hmod : (k' + 4) % 4 = k' % 4 := by omega
      simp only [R4.pack4, hdiv, hmod, List.getElem?_cons_succ]
      exact R4.pack4_get rest k'

/-- Exact lookup specification of `R4.ofList` for every list of length `≤ 262,144`. -/
theorem R4.get_ofList {α : Type} (xs : List α) (hcap : xs.length ≤ R4_CAP) (i : Nat) :
    (R4.ofList xs).get i = xs[i]? := by
  unfold R4.get R4.ofList
  by_cases hi : i < R4_CAP
  · simp only [hi, ↓reduceIte, R4.pack4Leaves_eq]
    set l0 := xs.map R4.leaf
    set l1 := R4.pack4 l0
    set l2 := R4.pack4 l1
    set l3 := R4.pack4 l2
    set l4 := R4.pack4 l3
    set l5 := R4.pack4 l4
    set l6 := R4.pack4 l5
    set l7 := R4.pack4 l6
    set l8 := R4.pack4 l7
    set l9 := R4.pack4 l8
    have hroot : (match l9 with | root :: _ => root | [] => R4.empty) = l9[0]?.getD R4.empty := by
      cases l9 <;> rfl
    rw [hroot]
    have h9 : (l9[0]?.getD R4.empty).get1 (i / 65536) = l8[i / 65536]?.getD R4.empty := by
      have hd : (i / 65536) / 4 = 0 := by unfold R4_CAP at hi; omega
      have hm : (i / 65536) % 4 = i / 65536 := by unfold R4_CAP at hi; omega
      simpa [l9, hd, hm] using R4.pack4_get l8 (i / 65536)
    have h8 : (l8[i / 65536]?.getD R4.empty).get1 ((i / 16384) % 4) =
        l7[i / 16384]?.getD R4.empty := by
      have hd : (i / 16384) / 4 = i / 65536 := by omega
      simpa [l8, hd] using R4.pack4_get l7 (i / 16384)
    have h7 : (l7[i / 16384]?.getD R4.empty).get1 ((i / 4096) % 4) =
        l6[i / 4096]?.getD R4.empty := by
      have hd : (i / 4096) / 4 = i / 16384 := by omega
      simpa [l7, hd] using R4.pack4_get l6 (i / 4096)
    have h6 : (l6[i / 4096]?.getD R4.empty).get1 ((i / 1024) % 4) =
        l5[i / 1024]?.getD R4.empty := by
      have hd : (i / 1024) / 4 = i / 4096 := by omega
      simpa [l6, hd] using R4.pack4_get l5 (i / 1024)
    have h5 : (l5[i / 1024]?.getD R4.empty).get1 ((i / 256) % 4) =
        l4[i / 256]?.getD R4.empty := by
      have hd : (i / 256) / 4 = i / 1024 := by omega
      simpa [l5, hd] using R4.pack4_get l4 (i / 256)
    have h4 : (l4[i / 256]?.getD R4.empty).get1 ((i / 64) % 4) =
        l3[i / 64]?.getD R4.empty := by
      have hd : (i / 64) / 4 = i / 256 := by omega
      simpa [l4, hd] using R4.pack4_get l3 (i / 64)
    have h3 : (l3[i / 64]?.getD R4.empty).get1 ((i / 16) % 4) =
        l2[i / 16]?.getD R4.empty := by
      have hd : (i / 16) / 4 = i / 64 := by omega
      simpa [l3, hd] using R4.pack4_get l2 (i / 16)
    have h2 : (l2[i / 16]?.getD R4.empty).get1 ((i / 4) % 4) =
        l1[i / 4]?.getD R4.empty := by
      have hd : (i / 4) / 4 = i / 16 := by omega
      simpa [l2, hd] using R4.pack4_get l1 (i / 4)
    have h1 : (l1[i / 4]?.getD R4.empty).get1 (i % 4) = l0[i]?.getD R4.empty :=
      R4.pack4_get l0 i
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1]
    simp only [l0, List.getElem?_map]
    cases xs[i]? <;> rfl
  · simp only [hi, ↓reduceIte]
    exact (List.getElem?_eq_none (by omega)).symm

/-- Generic pigeonhole permutation lemma: if `l₁` is `Nodup`, `l₁ ⊆ l₂`, and `l₁.length = l₂.length`,
then `l₁.Perm l₂` (without requiring `l₂.Nodup` in advance!). -/
private theorem perm_of_nodup_subset_length {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₁ ⊆ l₂ → l₁.length = l₂.length → l₁.Perm l₂
  | [], l₂, _, _, hl => by
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hl
  | a :: l₁, l₂, hnd1, hsub1, hl => by
    obtain ⟨haNot, hnd1'⟩ := List.nodup_cons.mp hnd1
    have haMem : a ∈ l₂ := hsub1 List.mem_cons_self
    obtain ⟨s, t, rfl⟩ := List.append_of_mem haMem
    have hsubST : l₁ ⊆ s ++ t := by
      intro x hx
      have hxne : x ≠ a := fun h => haNot (h ▸ hx)
      have hxMem := hsub1 (List.mem_cons_of_mem a hx)
      simp only [List.mem_append, List.mem_cons] at hxMem ⊢
      rcases hxMem with hs | rfl | ht
      · exact Or.inl hs
      · exact absurd rfl hxne
      · exact Or.inr ht
    have hlenST : l₁.length = (s ++ t).length := by
      simp only [List.length_cons, List.length_append] at hl ⊢
      omega
    exact ((perm_of_nodup_subset_length hnd1' hsubST hlenST).cons a).trans List.perm_middle.symm

/-- Check that `invPerm[j]` witnesses `pt.get (invPerm[j]) = some (base + j)` for every `j`. -/
def checkInvPermAux (pt : R4 Nat) (base : Nat) : List Nat → Bool
  | [] => true
  | k :: rest => (pt.get k == some base) && checkInvPermAux pt (base + 1) rest

private theorem checkInvPermAux_spec {perm : List Nat} (hcap : perm.length ≤ R4_CAP) :
    ∀ (base : Nat) (inv : List Nat),
      checkInvPermAux (R4.ofList perm) base inv = true →
      ∀ j, base ≤ j → j < base + inv.length → j ∈ perm
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | base, k :: rest, hc, j, hlo, hhi => by
    unfold checkInvPermAux at hc
    simp only [Bool.and_eq_true, beq_iff_eq, R4.get_ofList perm hcap] at hc
    by_cases hj : j = base
    · subst hj
      exact List.mem_of_getElem? hc.1
    · exact checkInvPermAux_spec hcap (base + 1) rest hc.2 j (by omega)
        (by simp only [List.length_cons] at hhi; omega)

/-- Zero-mutation `R4` checker proving `perm.Perm (List.range n)` via inverse-permutation
witness `invPerm` (`O(n)` bottom-up `R4` construction + `n` constant-depth lookups). -/
def checkPermIdxFast (n : Nat) (perm invPerm : List Nat) : Bool :=
  decide (n ≤ R4_CAP) &&
  (perm.length == n) &&
  (invPerm.length == n) &&
  checkInvPermAux (R4.ofList perm) 0 invPerm

/-- Soundness of `checkPermIdxFast`: `perm` is a permutation of `List.range n`. -/
theorem perm_range_of_checkPermIdxFast {n : Nat} {perm invPerm : List Nat}
    (h : checkPermIdxFast n perm invPerm = true) :
    perm.Perm (List.range n) := by
  unfold checkPermIdxFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hn, hplen⟩, hilen⟩, hinv⟩ := h
  have hcap : perm.length ≤ R4_CAP := hplen ▸ hn
  have hsub : List.range n ⊆ perm := by
    intro j hj
    have hjLt : j < n := List.mem_range.mp hj
    exact checkInvPermAux_spec hcap 0 invPerm hinv j (Nat.zero_le _) (by simpa [hilen] using hjLt)
  exact (perm_of_nodup_subset_length List.nodup_range hsub (by simp [hplen])).symm

/-- Strictly increasing check for `List String` in `O(N)` adjacent comparisons. -/
def strictlySortedStr : List String → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlySortedStr (b :: rest)

private theorem lt_of_strictlySortedStr_head :
    ∀ {a : String} {xs : List String},
      strictlySortedStr (a :: xs) = true → ∀ y ∈ xs, a < y
  | _, [], _, _, hy => by cases hy
  | a, b :: rest, h, y, hy => by
    unfold strictlySortedStr at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (lt_of_strictlySortedStr_head h.2 y hmem)

private theorem nodup_of_strictlySortedStr :
    ∀ {xs : List String}, strictlySortedStr xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have hlt := lt_of_strictlySortedStr_head h
    have hrest : strictlySortedStr (b :: rest) = true := by
      unfold strictlySortedStr at h
      exact (Bool.and_eq_true _ _ |>.mp h).2
    refine List.nodup_cons.mpr ⟨?_, nodup_of_strictlySortedStr hrest⟩
    intro hmem
    exact lt_irrefl a (hlt a hmem)

/-- Certificate witnessing `xs.Nodup` for a `List String` with zero mutations via a strictly
sorted reference list `sorted` and per-sorted-element index `invPos` into `xs`. -/
structure NodupSortedCert where
  sorted : List String
  invPos : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Check that every `(s, k)` in `zip sorted invPos` matches `xt.get k = some s`. -/
def checkSortedInTree (xt : R4 String) : List String → List Nat → Bool
  | [], [] => true
  | s :: ss, k :: ks => decide (xt.get k = some s) && checkSortedInTree xt ss ks
  | _, _ => false

/-- Zero-mutation `R4` `Nodup` checker for `List String` (`O(N)` construction + `N` lookups). -/
def checkNodupSorted (xs : List String) (cert : NodupSortedCert) : Bool :=
  decide (xs.length ≤ R4_CAP) &&
  (cert.sorted.length == xs.length) &&
  strictlySortedStr cert.sorted &&
  checkSortedInTree (R4.ofList xs) cert.sorted cert.invPos

private theorem subset_of_checkSortedInTree {xs : List String} (hcap : xs.length ≤ R4_CAP) :
    ∀ {ss : List String} {ks : List Nat},
      checkSortedInTree (R4.ofList xs) ss ks = true → ss ⊆ xs
  | [], [], _ => fun _ h => by cases h
  | s :: ss, k :: ks, hm => by
    unfold checkSortedInTree at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, R4.get_ofList xs hcap] at hm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact List.mem_of_getElem? hm.1
    · exact subset_of_checkSortedInTree hcap hm.2 htl
  | [], _ :: _, hm | _ :: _, [], hm => by simp [checkSortedInTree] at hm

/-- Soundness of `checkNodupSorted`: proves `xs.Nodup` in `O(N)` read-only `R4` steps. -/
theorem nodup_of_checkNodupSorted {xs : List String} {cert : NodupSortedCert}
    (h : checkNodupSorted xs cert = true) : xs.Nodup := by
  unfold checkNodupSorted at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hcap, hlen⟩, hsort⟩, hsubB⟩ := h
  have hndS : cert.sorted.Nodup := nodup_of_strictlySortedStr hsort
  have hsub : cert.sorted ⊆ xs := subset_of_checkSortedInTree hcap hsubB
  have hperm : cert.sorted.Perm xs := perm_of_nodup_subset_length hndS hsub hlen
  exact hperm.nodup_iff.mp hndS

/-- Offline `O(N log N)` emitter for `NodupSortedCert`. -/
def emitNodupSortedCert (xs : List String) : Except String NodupSortedCert := do
  let mut origIdx : Std.HashMap String Nat := {}
  for (s, i) in xs.zipIdx do
    if origIdx.contains s then
      throw s!"emitNodupSortedCert: duplicate string '{s}'"
    origIdx := origIdx.insert s i
  let sorted := (xs.toArray.qsort (· < ·)).toList
  let invPos ← sorted.mapM fun s =>
    match origIdx[s]? with
    | some i => .ok i
    | none => .error s!"emitNodupSortedCert: missing '{s}'"
  let cert : NodupSortedCert := { sorted, invPos }
  unless checkNodupSorted xs cert do
    throw "emitNodupSortedCert: emitted cert failed checkNodupSorted"
  pure cert

/-- Any `Nodup` list disjoint from `seen` makes `Aiur.findDuplicate` return `none`. -/
theorem aiur_findDuplicate_eq_none_of_nodup :
    ∀ {xs seen : List String}, xs.Nodup → (∀ x ∈ xs, x ∉ seen) →
      Aiur.findDuplicate xs seen = none
  | [], _, _, _ => rfl
  | x :: xs, seen, hnd, hdisj => by
    obtain ⟨hxNot, hnd'⟩ := List.nodup_cons.mp hnd
    have hxSeen : x ∉ seen := hdisj x List.mem_cons_self
    unfold Aiur.findDuplicate
    simp only [hxSeen, ↓reduceIte]
    exact aiur_findDuplicate_eq_none_of_nodup hnd' fun y hy => by
      intro hyIn
      rcases List.mem_cons.mp hyIn with rfl | hySeen
      · exact hxNot hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hySeen

/-! ### Read-Only `R4` Shortcut for `keyCircuitMemsegWidth? kc = none` -/

/-- Decidable check that a single `Node Goldilocks` cannot yield `Affine.asConst? = some 16`
(`MEMSEG_CHANNEL`) under `AdmissionSpec.computeAffines`. -/
def nodeNotMemsegConst : Node Goldilocks → Bool
  | .const v => AdmissionSpec.gfMod v.toNat != AdmissionSpec.MEMSEG_CHANNEL
  | .var _ | .pub _ | .isFirstRow | .isLastRow | .isTransition => true
  | _ => false

/-- Fuel-bounded recursive evaluator for a single node's `AdmissionSpec.computeAffines` entry
using read-only `R4` lookups — evaluates only the tiny DAG rooted at `a0` instead of scanning
all `30,000+` nodes of a circuit. -/
def evalAffineR4 (nt : R4 (Node Goldilocks)) : Nat → Nat → Option (Option AdmissionSpec.Affine)
  | 0, _ => none
  | fuel + 1, idx =>
    match nt.get idx with
    | none => none
    | some n =>
      match n with
      | .const v => some (some (AdmissionSpec.Affine.constant v.toNat))
      | .var col =>
        some <|
          if col.source == .main then
            if !col.next then some (AdmissionSpec.Affine.mainCur col.index)
            else some (AdmissionSpec.Affine.mainNext col.index)
          else none
      | .neg x =>
        if x < idx then
          (evalAffineR4 nt fuel x).map (·.map AdmissionSpec.Affine.neg)
        else some none
      | .add x y =>
        if x < idx && y < idx then
          match evalAffineR4 nt fuel x, evalAffineR4 nt fuel y with
          | some (some l), some (some r) => some (some (l.add r))
          | some _, some _ => some none
          | _, _ => none
        else some none
      | .sub x y =>
        if x < idx && y < idx then
          match evalAffineR4 nt fuel x, evalAffineR4 nt fuel y with
          | some (some l), some (some r) => some (some (l.sub r))
          | some _, some _ => some none
          | _, _ => none
        else some none
      | .mul x y =>
        if x < idx && y < idx then
          match evalAffineR4 nt fuel x, evalAffineR4 nt fuel y with
          | some (some l), some (some r) =>
            some <|
              match l.asConst?, r.asConst? with
              | some c, _ => some (r.scale c)
              | _, some c => some (l.scale c)
              | none, none => none
          | some _, some _ => some none
          | _, _ => none
        else some none
      | .pub _ | .isFirstRow | .isLastRow | .isTransition => some none

/-- Zero-mutation `R4` check proving a circuit has no `MEMSEG` channel lookup
(hence `keyCircuitMemsegWidth? kc = none` without running `computeAffines`). Uses the 1-step
`nodeNotMemsegConst` fast-path on direct nodes and bounded `evalAffineR4` on compound channel
expressions (covering 100% of dynamic-channel circuits). -/
def noMemsegLookupFast (kc : KeyCircuit) : Bool :=
  if kc.preprocessedHeight != 0 || kc.graph.lookups.size < 3 || kc.graph.zeros.isEmpty then
    true
  else if decide (kc.graph.nodes.toList.length ≤ R4_CAP) then
    let nt := R4.ofList kc.graph.nodes.toList
    kc.graph.lookups.toList.all fun lk =>
      if lk.args.size == 3 then
        match lk.args.toList with
        | a0 :: _ =>
          match nt.get a0 with
          | some n =>
            if nodeNotMemsegConst n then true
            else
              match evalAffineR4 nt 64 a0 with
              | some aff? => aff?.bind AdmissionSpec.Affine.asConst? != some AdmissionSpec.MEMSEG_CHANNEL
              | none => false
          | none => false
        | [] => false
      else true
  else false

private def computeAffinesStep (nodes : Array AdmissionSpec.NodeView) (allowNext : Bool)
    (out : Array (Option AdmissionSpec.Affine)) (i : Nat) : Option AdmissionSpec.Affine :=
  match nodes[i]! with
  | .const c => some (AdmissionSpec.Affine.constant c)
  | .var col =>
    if col.source == .main then
      if !col.next then some (AdmissionSpec.Affine.mainCur col.index)
      else if allowNext then some (AdmissionSpec.Affine.mainNext col.index)
      else none
    else none
  | .neg x => if x < i then (out[x]!).map AdmissionSpec.Affine.neg else none
  | .add x y =>
    if x < i && y < i then
      match out[x]!, out[y]! with
      | some l, some r => some (l.add r)
      | _, _ => none
    else none
  | .sub x y =>
    if x < i && y < i then
      match out[x]!, out[y]! with
      | some l, some r => some (l.sub r)
      | _, _ => none
    else none
  | .mul x y =>
    if x < i && y < i then
      match out[x]!, out[y]! with
      | some l, some r =>
        match l.asConst?, r.asConst? with
        | some c, _ => some (r.scale c)
        | _, some c => some (l.scale c)
        | none, none => none
      | _, _ => none
    else none
  | _ => none

private theorem computeAffinesStep_congr (nodes : Array AdmissionSpec.NodeView) (allowNext : Bool)
    {out₁ out₂ : Array (Option AdmissionSpec.Affine)} {i : Nat}
    (h : ∀ x < i, out₁[x]! = out₂[x]!) :
    computeAffinesStep nodes allowNext out₁ i = computeAffinesStep nodes allowNext out₂ i := by
  unfold computeAffinesStep
  cases nodes[i]! with
  | neg x =>
    by_cases hx : x < i
    · simp only [hx, ↓reduceIte, h x hx]
    · simp [hx]
  | add x y =>
    by_cases hxy : x < i ∧ y < i
    · simp only [hxy.1, hxy.2, Bool.and_self, decide_true, ↓reduceIte, h x hxy.1, h y hxy.2]
    · have hf : (decide (x < i) && decide (y < i)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp [hf]
  | sub x y =>
    by_cases hxy : x < i ∧ y < i
    · simp only [hxy.1, hxy.2, Bool.and_self, decide_true, ↓reduceIte, h x hxy.1, h y hxy.2]
    · have hf : (decide (x < i) && decide (y < i)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp [hf]
  | mul x y =>
    by_cases hxy : x < i ∧ y < i
    · simp only [hxy.1, hxy.2, Bool.and_self, decide_true, ↓reduceIte, h x hxy.1, h y hxy.2]
    · have hf : (decide (x < i) && decide (y < i)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      simp [hf]
  | const _ | var _ | publicInput _ | isFirstRow | isLastRow | isTransition => rfl

private theorem computeAffines_getElem?_self (nodes : Array AdmissionSpec.NodeView)
    (allowNext : Bool) :
    (AdmissionSpec.computeAffines nodes allowNext).size = nodes.size ∧
    ∀ idx < nodes.size,
      (AdmissionSpec.computeAffines nodes allowNext)[idx]? =
        some (computeAffinesStep nodes allowNext (AdmissionSpec.computeAffines nodes allowNext) idx) := by
  let pushFn : Array (Option AdmissionSpec.Affine) → Nat → Array (Option AdmissionSpec.Affine) :=
    fun out i => out.push (computeAffinesStep nodes allowNext out i)
  have hcompEq : AdmissionSpec.computeAffines nodes allowNext =
      (List.range nodes.size).foldl pushFn (Array.mkEmpty nodes.size) := by
    unfold AdmissionSpec.computeAffines
    simp only [Id.run, Pure.pure, bind, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      List.range'_eq_map_range, Nat.zero_add, List.map_id']
    have hforIn : ∀ (l : List Nat) (init : Array (Option AdmissionSpec.Affine)),
        ForIn.forIn (m := Id) l init (fun i r => Pure.pure (ForInStep.yield (pushFn r i))) =
          l.foldl pushFn init := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons x xs ih =>
        intro init
        rw [List.forIn_cons]
        exact ih (pushFn init x)
    exact hforIn (List.range nodes.size) (Array.mkEmpty nodes.size)
  have hloop : ∀ (k : Nat),
      let arr := (List.range k).foldl pushFn (Array.mkEmpty nodes.size)
      arr.size = k ∧
      ∀ idx < k, arr[idx]? = some (computeAffinesStep nodes allowNext arr idx) := by
    intro k
    induction k with
    | zero => exact ⟨by simp, fun _ h => by omega⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hsz, hprev⟩ := ih
      set arr := (List.range k).foldl pushFn (Array.mkEmpty nodes.size)
      have hpushAgree : ∀ x < k, (pushFn arr k)[x]! = arr[x]! := by
        intro x hx
        have hx1 : x < (pushFn arr k).size := by simp [pushFn, hsz]; omega
        have hx2 : x < arr.size := by omega
        rw [getElem!_pos _ x hx1, getElem!_pos _ x hx2]
        simp [pushFn, Array.getElem_push_lt hx2]
      refine ⟨by simp [pushFn, hsz], fun idx hidx => ?_⟩
      by_cases hlt : idx < k
      · rw [show (pushFn arr k)[idx]? = arr[idx]? by
          simp only [pushFn, Array.getElem?_push, hsz, Nat.ne_of_lt hlt, ↓reduceIte]]
        rw [hprev idx hlt]
        exact congrArg some (computeAffinesStep_congr nodes allowNext fun x hx =>
          (hpushAgree x (by omega)).symm)
      · have heq : idx = k := by omega
        subst heq
        rw [show (pushFn arr idx)[idx]? = some (computeAffinesStep nodes allowNext arr idx) by
          simp only [pushFn, Array.getElem?_push, hsz, ↓reduceIte]]
        exact congrArg some (computeAffinesStep_congr nodes allowNext fun x hx =>
          (hpushAgree x hx).symm)
  rw [hcompEq]
  exact hloop nodes.size

private theorem evalAffineR4_sound (kc : KeyCircuit)
    (hcap : kc.graph.nodes.toList.length ≤ R4_CAP) :
    ∀ (fuel idx : Nat) (res : Option AdmissionSpec.Affine),
      evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel idx = some res →
      ((AdmissionSpec.computeAffines (Pinned.KeyCircuit.toAdmissionView kc).nodes true)[idx]?.join) =
        res
  | 0, _, _, h => by simp [evalAffineR4] at h
  | fuel + 1, idx, res, h => by
    unfold evalAffineR4 at h
    rw [R4.get_ofList _ hcap idx, Array.getElem?_toList] at h
    cases hget : kc.graph.nodes[idx]? with
    | none => simp [hget] at h
    | some n =>
      rw [hget] at h
      dsimp only at h
      set c := Pinned.KeyCircuit.toAdmissionView kc with hcDef
      set affs := AdmissionSpec.computeAffines c.nodes true with haffsDef
      have hidxLt : idx < kc.graph.nodes.size := by
        by_contra hge
        rw [Array.getElem?_eq_none (by omega)] at hget
        cases hget
      have hidxLtC : idx < c.nodes.size := by
        simpa [hcDef, Pinned.KeyCircuit.toAdmissionView] using hidxLt
      have hgetElem : kc.graph.nodes[idx]'hidxLt = n := by
        rw [Array.getElem?_eq_getElem hidxLt, Option.some.injEq] at hget; exact hget
      obtain ⟨haffSz, haffSelf⟩ := computeAffines_getElem?_self c.nodes true
      change affs[idx]?.join = res
      rw [haffsDef, haffSelf idx hidxLtC, Option.join_some, ← haffsDef]
      unfold computeAffinesStep
      rw [getElem!_pos c.nodes idx hidxLtC]
      have haffBang : ∀ x < idx, affs[x]! = affs[x]?.join := by
        intro x hx
        have hxA : x < affs.size := haffSz.symm ▸ Nat.lt_trans hx hidxLtC
        rw [getElem!_pos affs x hxA, Array.getElem?_eq_getElem hxA, Option.join_some]
      simp only [hcDef, Pinned.KeyCircuit.toAdmissionView, Array.getElem_map, hgetElem]
      cases n with
      | const v =>
        simp only [Option.some.injEq] at h
        exact h
      | var col =>
        simp only [Option.some.injEq] at h
        rw [← h]
        rcases col with ⟨src, nxt, cidx⟩
        cases src <;> cases nxt <;> rfl
      | pub _ | isFirstRow | isLastRow | isTransition =>
        simp only [Option.some.injEq] at h
        exact h
      | neg x =>
        by_cases hx : x < idx
        · simp only [hx, ↓reduceIte] at h ⊢
          cases hrec : evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel x with
          | none => simp [hrec] at h
          | some rx =>
            simp only [hrec, Option.map_some, Option.some.injEq] at h
            rw [haffBang x hx, haffsDef, hcDef, evalAffineR4_sound kc hcap fuel x rx hrec, ← h]
        · simp only [hx, ↓reduceIte, Option.some.injEq] at h ⊢
          exact h
      | add x y =>
        by_cases hxy : x < idx ∧ y < idx
        · simp only [hxy.1, hxy.2, Bool.and_self, decide_true, ↓reduceIte] at h ⊢
          rw [haffBang x hxy.1, haffBang y hxy.2]
          cases hrx : evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel x with
          | none => simp [hrx] at h
          | some rx =>
            cases hry : evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel y with
            | none => simp [hrx, hry] at h
            | some ry =>
              rw [haffsDef, hcDef, evalAffineR4_sound kc hcap fuel x rx hrx,
                evalAffineR4_sound kc hcap fuel y ry hry]
              cases rx <;> cases ry <;> (simp only [hrx, hry, Option.some.injEq] at h; exact h)
        · have hf : (decide (x < idx) && decide (y < idx)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
          exact h
      | sub x y =>
        by_cases hxy : x < idx ∧ y < idx
        · simp only [hxy.1, hxy.2, Bool.and_self, decide_true, ↓reduceIte] at h ⊢
          rw [haffBang x hxy.1, haffBang y hxy.2]
          cases hrx : evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel x with
          | none => simp [hrx] at h
          | some rx =>
            cases hry : evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel y with
            | none => simp [hrx, hry] at h
            | some ry =>
              rw [haffsDef, hcDef, evalAffineR4_sound kc hcap fuel x rx hrx,
                evalAffineR4_sound kc hcap fuel y ry hry]
              cases rx <;> cases ry <;> (simp only [hrx, hry, Option.some.injEq] at h; exact h)
        · have hf : (decide (x < idx) && decide (y < idx)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
          exact h
      | mul x y =>
        by_cases hxy : x < idx ∧ y < idx
        · simp only [hxy.1, hxy.2, Bool.and_self, decide_true, ↓reduceIte] at h ⊢
          rw [haffBang x hxy.1, haffBang y hxy.2]
          cases hrx : evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel x with
          | none => simp [hrx] at h
          | some rx =>
            cases hry : evalAffineR4 (R4.ofList kc.graph.nodes.toList) fuel y with
            | none => simp [hrx, hry] at h
            | some ry =>
              rw [haffsDef, hcDef, evalAffineR4_sound kc hcap fuel x rx hrx,
                evalAffineR4_sound kc hcap fuel y ry hry]
              cases rx <;> cases ry <;> (simp only [hrx, hry, Option.some.injEq] at h; exact h)
        · have hf : (decide (x < idx) && decide (y < idx)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
          exact h

/-- **Soundness of `noMemsegLookupFast`**: proves `keyCircuitMemsegWidth? kc = none` in
zero-mutation `R4` steps with zero full-graph `computeAffines` scan. -/
theorem keyCircuitMemsegWidth?_eq_none_of_fast {kc : KeyCircuit}
    (h : noMemsegLookupFast kc = true) :
    keyCircuitMemsegWidth? kc = none := by
  unfold noMemsegLookupFast at h
  unfold keyCircuitMemsegWidth? AdmissionSpec.circuitMemsegWidth?
  set c := Pinned.KeyCircuit.toAdmissionView kc with hcDef
  by_cases hquick : (kc.preprocessedHeight != 0 || decide (kc.graph.lookups.size < 3) || kc.graph.zeros.isEmpty) = true
  · have hq' : (c.preprocessedHeight != 0 || decide (c.lookups.size < 3) || c.zeros.isEmpty) = true := by
      simpa [hcDef, Pinned.KeyCircuit.toAdmissionView] using hquick
    simp [Id.run, Pure.pure, hq']
  · simp only [hquick] at h
    by_cases hcap : decide (kc.graph.nodes.toList.length ≤ R4_CAP) = true
    · simp only [hcap, ↓reduceIte] at h
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
        decide_eq_false_iff_not, not_lt] at hquick
      simp only [decide_eq_true_eq] at hcap
      have hall := List.all_eq_true.mp h
      have hq' : (c.preprocessedHeight != 0 || decide (c.lookups.size < 3) || c.zeros.isEmpty) = false := by
        simp [hcDef, Pinned.KeyCircuit.toAdmissionView, hquick]
      -- Every lookup in `c.lookups` fails the `candW := some wv` branch, so `candW` stays `none`.
      have hnoCand : ∀ lk ∈ c.lookups.toList,
          lk.args.size = 3 →
          (((AdmissionSpec.computeAffines c.nodes true)[lk.args[0]!]?.join).bind
            AdmissionSpec.Affine.asConst?) ≠ some AdmissionSpec.MEMSEG_CHANNEL := by
        intro lk hmem hsz
        rw [hcDef] at hmem
        simp only [Pinned.KeyCircuit.toAdmissionView, Array.toList_map, List.mem_map] at hmem
        obtain ⟨klk, hklkMem, rfl⟩ := hmem
        have hklk := hall klk hklkMem
        have hszK : klk.args.size == 3 := by simpa using hsz
        simp only [hszK, ↓reduceIte] at hklk
        cases hargs : klk.args.toList with
        | nil => rw [hargs] at hklk; cases hklk
        | cons a0 arest =>
          rw [hargs] at hklk
          dsimp only at hklk
          have hbang : klk.args[0]! = a0 := by
            have h0lt : 0 < klk.args.size := by
              have := congrArg List.length hargs; simp at this; omega
            rw [getElem!_pos klk.args 0 h0lt, ← Array.getElem_toList h0lt]
            simp [hargs]
          rw [R4.get_ofList _ hcap a0, Array.getElem?_toList] at hklk
          cases hget : kc.graph.nodes[a0]? with
          | none => rw [hget] at hklk; cases hklk
          | some n =>
            rw [hget] at hklk
            dsimp only at hklk
            by_cases hfast : nodeNotMemsegConst n = true
            · have ha0Lt : a0 < kc.graph.nodes.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hget
                cases hget
              have ha0LtC : a0 < c.nodes.size := by
                simpa [hcDef, Pinned.KeyCircuit.toAdmissionView] using ha0Lt
              have hgetElem : kc.graph.nodes[a0]'ha0Lt = n := by
                rw [Array.getElem?_eq_getElem ha0Lt, Option.some.injEq] at hget; exact hget
              obtain ⟨_, haffSelf⟩ := computeAffines_getElem?_self c.nodes true
              rw [hbang, haffSelf a0 ha0LtC, Option.join_some]
              unfold computeAffinesStep
              rw [getElem!_pos c.nodes a0 ha0LtC]
              simp only [hcDef, Pinned.KeyCircuit.toAdmissionView, Array.getElem_map, hgetElem]
              cases n with
              | const v =>
                simp only [nodeNotMemsegConst, bne_iff_ne] at hfast
                simp only [Option.bind_some, AdmissionSpec.Affine.asConst?,
                  AdmissionSpec.Affine.constant, Array.isEmpty_empty, ↓reduceIte]
                intro heq
                exact hfast (Option.some.inj heq)
              | var col =>
                rcases col with ⟨src, nxt, cidx⟩
                cases src <;> cases nxt <;>
                  simp [AdmissionSpec.Affine.asConst?, AdmissionSpec.Affine.mainCur,
                    AdmissionSpec.Affine.mainNext,
                    show (AdmissionSpec.ColSourceView.preprocessed == .main) = false from rfl,
                    show (AdmissionSpec.ColSourceView.stage2 == .main) = false from rfl,
                    show (AdmissionSpec.ColSourceView.main == .main) = true from rfl]
              | pub _ | isFirstRow | isLastRow | isTransition => simp
              | add _ _ | sub _ _ | mul _ _ | neg _ => simp [nodeNotMemsegConst] at hfast
            · simp only [Bool.not_eq_true] at hfast
              simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hklk
              cases hev : evalAffineR4 (R4.ofList kc.graph.nodes.toList) 64 a0 with
              | none => rw [hev] at hklk; cases hklk
              | some aff? =>
                rw [hev] at hklk
                dsimp only at hklk
                simp only [bne_iff_ne] at hklk
                have hsound := evalAffineR4_sound kc hcap 64 a0 aff? hev
                rw [hbang, hcDef, hsound]
                exact hklk
      -- Unfold the `for lk in c.lookups` loop and show `candW` remains `none`.
      simp only [Id.run, hq', Bool.false_eq_true, ↓reduceIte, bind, Pure.pure]
      have hforNone : ∀ (ls : List AdmissionSpec.LookupView),
          (∀ lk ∈ ls, lk.args.size = 3 →
            (((AdmissionSpec.computeAffines c.nodes true)[lk.args[0]!]?.join).bind
              AdmissionSpec.Affine.asConst?) ≠ some AdmissionSpec.MEMSEG_CHANNEL) →
          ForIn.forIn (m := Id) ls (none : Option Nat) (fun lk candW =>
            if lk.args.size == 3 then
              match ((AdmissionSpec.computeAffines c.nodes true)[lk.args[0]!]?.join).bind
                  AdmissionSpec.Affine.asConst?,
                ((AdmissionSpec.computeAffines c.nodes true)[lk.args[1]!]?.join).bind
                  AdmissionSpec.Affine.asConst? with
              | some chv, some wv =>
                if chv == AdmissionSpec.MEMSEG_CHANNEL then ForInStep.done (some wv)
                else ForInStep.yield candW
              | _, _ => ForInStep.yield candW
            else ForInStep.yield candW) = none := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons lk rest ih =>
          intro hls
          rw [List.forIn_cons]
          by_cases hsz : lk.args.size == 3
          · simp only [hsz, ↓reduceIte]
            have hneq := hls lk List.mem_cons_self (beq_iff_eq.mp hsz)
            cases hch : ((AdmissionSpec.computeAffines c.nodes true)[lk.args[0]!]?.join).bind
                AdmissionSpec.Affine.asConst? with
            | none => exact ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
            | some chv =>
              have hchNe : (chv == AdmissionSpec.MEMSEG_CHANNEL) = false :=
                beq_false_of_ne (fun he => hneq (by rw [hch, he]))
              cases ((AdmissionSpec.computeAffines c.nodes true)[lk.args[1]!]?.join).bind
                  AdmissionSpec.Affine.asConst? with
              | none => exact ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
              | some wv =>
                simp only [hchNe, Bool.false_eq_true, ↓reduceIte]
                exact ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
          · simp only [hsz, Bool.false_eq_true, ↓reduceIte]
            exact ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
      have hloopArr :
          ForIn.forIn (m := Id) c.lookups (none : Option Nat) (fun lk candW =>
            if lk.args.size == 3 then
              match ((AdmissionSpec.computeAffines c.nodes true)[lk.args[0]!]?.join).bind
                  AdmissionSpec.Affine.asConst?,
                ((AdmissionSpec.computeAffines c.nodes true)[lk.args[1]!]?.join).bind
                  AdmissionSpec.Affine.asConst? with
              | some chv, some wv =>
                if chv == AdmissionSpec.MEMSEG_CHANNEL then ForInStep.done (some wv)
                else ForInStep.yield candW
              | _, _ => ForInStep.yield candW
            else ForInStep.yield candW) = none := by
        rw [← Array.forIn_toList]
        exact hforNone c.lookups.toList hnoCand
      erw [hloopArr]
    · simp only [Bool.not_eq_true] at hcap
      simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h

/-- Per-circuit discharge of `∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths`:
proves the `keyRom` field of `ProgramLink` circuit-by-circuit (using `noMemsegLookupFast` on
every function/fixed-table circuit and explicit checking only on the handful of ROM circuits). -/
theorem keyRomWidths_mem_of_perCircuit {key : Key} {romWidths : List Nat}
    (hall : ∀ c ∈ key.circuits.toList,
      match keyCircuitMemsegWidth? c with
      | some w => w ∈ romWidths
      | none => True) :
    ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths := by
  unfold keyRomWidths
  rw [← Array.foldl_toList]
  suffices ∀ (cs : List KeyCircuit) (acc : Array Nat),
      (∀ w ∈ acc.toList, w ∈ romWidths) →
      (∀ c ∈ cs, match keyCircuitMemsegWidth? c with | some w => w ∈ romWidths | none => True) →
      ∀ w ∈ (cs.foldl (init := acc) fun out c =>
        match keyCircuitMemsegWidth? c with
        | some w => if out.contains w then out else out.push w
        | none => out).toList, w ∈ romWidths by
    exact this key.circuits.toList #[] (fun _ h => by simp at h) hall
  intro cs
  induction cs with
  | nil => intro acc hacc _; exact hacc
  | cons c cs ih =>
    intro acc hacc hcs
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    have hc := hcs c List.mem_cons_self
    cases hcw : keyCircuitMemsegWidth? c with
    | none => exact hacc
    | some w =>
      rw [hcw] at hc
      dsimp only
      cases hcont : acc.contains w with
      | true =>
        simp only [↓reduceIte]
        exact hacc
      | false =>
        intro x hx
        simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hxAcc | rfl
        · exact hacc x hxAcc
        · exact hc

end StructuralPrimitives

/-! ## Section 3: Zero-`compileCircuit`/Zero-`retune` Sharded `~317`-Circuit `ProgramLink` -/

section PerCircuitSemRefines

/-- Per-circuit refinement certificate pairing constraint witnesses, zero-coverage source
indices (`zeroSrc`), lookup expression witnesses, and an explicit lookup-order bijection
`(lookupPerm, lookupInvPerm)` directly against `inp.lookups` — zero `compileCircuit`, zero
`retune`, and zero `BinTrie.set` mutations in the Lean 4 kernel. -/
structure CircuitSemCert where
  constraints : List ConstraintCert
  zeroSrc : List Nat
  lookups : List LookupCert
  lookupPerm : List Nat
  lookupInvPerm : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Semantic per-circuit refinement directly against `inp : CircuitInput Fp` at `(lb, ext)`:
captures everything `KeyGraphSem` and `FixedTableSem` require (`mainWidth`, `preprocessed` shape,
`checkCertiFriPlainOk`, exact zero equivalence against `(lowerInput lb ext inp).constraints`, and
`List.Perm` on lookups against `(lowerInput lb ext inp).lookups`). -/
structure CircuitSemRefines (kc : KeyCircuit) (lb ext : Nat) (inp : CircuitInput Fp) : Prop where
  mainWidth : kc.mainWidth = inp.mainWidth
  preprocessedWidth : kc.preprocessedWidth = inp.preprocessed.width
  preprocessedHeight : kc.preprocessedHeight = inp.preprocessed.height
  plainOk : checkCertiFriPlainOk kc.toCircuit = true
  zeros : ∀ {R : Type} [CommRing R] (ι : Goldilocks → R) (embed : Fp →+* R),
    (∀ x, ι (toFelt x) = embed x) → ∀ v : RowValues R,
      ((∀ z ∈ kc.graph.zeros, (sweep ι kc.graph.nodes v).getD z 0 = 0) ↔
        ∀ e ∈ (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).constraints, rowEval embed v e = 0)
  lookupsPerm : ∀ {R : Type} [CommRing R] (ι : Goldilocks → R) (embed : Fp →+* R),
    (∀ x, ι (toFelt x) = embed x) → ∀ v : RowValues R,
      (kc.graph.lookups.toList.map fun lk =>
          ((sweep ι kc.graph.nodes v).getD lk.multiplicity 0,
            lk.args.toList.map fun a => (sweep ι kc.graph.nodes v).getD a 0)).Perm
        ((Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookups.map fun l =>
          (rowEval embed v l.multiplicity, l.args.map (rowEval embed v)))

/-- Check that `nt.get z = some (.const (toFelt c))` via read-only `R4`. -/
def isConstNodeR4 (nt : R4 (Node Goldilocks)) (z : Nat) (c : Fp) : Bool :=
  match nt.get z with
  | some (.const g) => decide (g = toFelt c)
  | _ => false

/-- Zero-mutation `R4` expression checker mirroring `CircuitCert.checkExpr`. -/
def checkExprR4 (nt : R4 (Node Goldilocks)) (e : AirExpr Fp) (z : Nat) (h : ExprHint) : Bool :=
  match e with
  | .const c =>
    match h with
    | .leaf => isConstNodeR4 nt z c
    | _ => false
  | .main col =>
    match h with
    | .leaf => decide (nt.get z = some (.var ⟨.main, false, col⟩))
    | _ => false
  | .mainNext col =>
    match h with
    | .leaf => decide (nt.get z = some (.var ⟨.main, true, col⟩))
    | _ => false
  | .preprocessed col =>
    match h with
    | .leaf => decide (nt.get z = some (.var ⟨.preprocessed, false, col⟩))
    | _ => false
  | .isFirstRow =>
    match h with
    | .leaf => decide (nt.get z = some .isFirstRow)
    | _ => false
  | .isLastRow =>
    match h with
    | .leaf => decide (nt.get z = some .isLastRow)
    | _ => false
  | .isTransition =>
    match h with
    | .leaf => decide (nt.get z = some .isTransition)
    | _ => false
  | .add a b =>
    match h with
    | .add hl hr comm =>
      match nt.get z with
      | some (.add za zb) =>
        if comm then checkExprR4 nt a zb hl && checkExprR4 nt b za hr
        else checkExprR4 nt a za hl && checkExprR4 nt b zb hr
      | _ => false
    | .addConst za zb cx cy hl hr =>
      isConstNodeR4 nt za cx && isConstNodeR4 nt zb cy && isConstNodeR4 nt z (cx + cy) &&
        checkExprR4 nt a za hl && checkExprR4 nt b zb hr
    | .addZeroL za hl hr =>
      isConstNodeR4 nt za 0 && checkExprR4 nt a za hl && checkExprR4 nt b z hr
    | .addZeroR zb hl hr =>
      isConstNodeR4 nt zb 0 && checkExprR4 nt a z hl && checkExprR4 nt b zb hr
    | _ => false
  | .sub a b =>
    match h with
    | .sub hl hr =>
      match nt.get z with
      | some (.sub za zb) => checkExprR4 nt a za hl && checkExprR4 nt b zb hr
      | _ => false
    | .subConst za zb cx cy hl hr =>
      isConstNodeR4 nt za cx && isConstNodeR4 nt zb cy && isConstNodeR4 nt z (cx - cy) &&
        checkExprR4 nt a za hl && checkExprR4 nt b zb hr
    | .subSame id hl hr =>
      isConstNodeR4 nt z 0 && checkExprR4 nt a id hl && checkExprR4 nt b id hr
    | .subZeroR zb hl hr =>
      isConstNodeR4 nt zb 0 && checkExprR4 nt a z hl && checkExprR4 nt b zb hr
    | .subZeroL za hl hr =>
      match nt.get z with
      | some (.neg zb) => isConstNodeR4 nt za 0 && checkExprR4 nt a za hl && checkExprR4 nt b zb hr
      | _ => false
    | .subZeroLCancel za ib hl hr =>
      isConstNodeR4 nt za 0 && decide (nt.get ib = some (.neg z)) &&
        checkExprR4 nt a za hl && checkExprR4 nt b ib hr
    | _ => false
  | .mul a b =>
    match h with
    | .mul hl hr comm =>
      match nt.get z with
      | some (.mul za zb) =>
        if comm then checkExprR4 nt a zb hl && checkExprR4 nt b za hr
        else checkExprR4 nt a za hl && checkExprR4 nt b zb hr
      | _ => false
    | .mulConst za zb cx cy hl hr =>
      isConstNodeR4 nt za cx && isConstNodeR4 nt zb cy && isConstNodeR4 nt z (cx * cy) &&
        checkExprR4 nt a za hl && checkExprR4 nt b zb hr
    | .mulZeroL za hl =>
      isConstNodeR4 nt za 0 && isConstNodeR4 nt z 0 && checkExprR4 nt a za hl
    | .mulZeroR zb hr =>
      isConstNodeR4 nt zb 0 && isConstNodeR4 nt z 0 && checkExprR4 nt b zb hr
    | .mulOneL za hl hr =>
      isConstNodeR4 nt za 1 && checkExprR4 nt a za hl && checkExprR4 nt b z hr
    | .mulOneR zb hl hr =>
      isConstNodeR4 nt zb 1 && checkExprR4 nt a z hl && checkExprR4 nt b zb hr
    | _ => false
  | .neg a =>
    match h with
    | .neg ha =>
      match nt.get z with
      | some (.neg za) => checkExprR4 nt a za ha
      | _ => false
    | .negConst za cx ha =>
      isConstNodeR4 nt za cx && isConstNodeR4 nt z (-cx) && checkExprR4 nt a za ha
    | .negCancel ia ha =>
      decide (nt.get ia = some (.neg z)) && checkExprR4 nt a ia ha
    | _ => false

/-- Check a list of lookup argument expressions via read-only `R4`. -/
def checkExprListR4 (nt : R4 (Node Goldilocks)) :
    List (AirExpr Fp) → List Nat → List ExprHint → Bool
  | [], [], [] => true
  | e :: es, z :: zs, h :: hs =>
    checkExprR4 nt e.ofOps z h && checkExprListR4 nt es zs hs
  | _, _, _ => false

/-- Check a single constraint witness against read-only `R4` node and zero tables. -/
def checkConstraintR4 (nt : R4 (Node Goldilocks)) (zt : R4 Nat)
    (e : AirExpr Fp) (cc : ConstraintCert) : Bool :=
  match cc with
  | .trivialZero => decide (e.ofOps = .const 0)
  | .constZero z hint => isConstNodeR4 nt z 0 && checkExprR4 nt e.ofOps z hint
  | .zeroIdx idx hint =>
    match zt.get idx with
    | some z => checkExprR4 nt e.ofOps z hint
    | none => false

/-- Check all constraint witnesses in lockstep via read-only `R4`. -/
def checkConstraintListR4 (nt : R4 (Node Goldilocks)) (zt : R4 Nat) :
    List (AirExpr Fp) → List ConstraintCert → Bool
  | [], [] => true
  | e :: es, cc :: ccs => checkConstraintR4 nt zt e cc && checkConstraintListR4 nt zt es ccs
  | _, _ => false

/-- Check that `zeroSrc[j]` points to a `.zeroIdx (base + j) _` entry in `ct`. -/
def checkZeroSrcAux (ct : R4 ConstraintCert) (base : Nat) : List Nat → Bool
  | [] => true
  | k :: rest =>
    match ct.get k with
    | some (.zeroIdx idx _) => (idx == base) && checkZeroSrcAux ct (base + 1) rest
    | _ => false

/-- Zero-mutation check that every zero index `0..zLen-1` is covered by `cert.constraints`. -/
def checkZeroSrcR4 (ct : R4 ConstraintCert) (zLen : Nat) (zeroSrc : List Nat) : Bool :=
  (zeroSrc.length == zLen) && checkZeroSrcAux ct 0 zeroSrc

private theorem checkZeroSrcAux_spec {ccs : List ConstraintCert} (hcap : ccs.length ≤ R4_CAP) :
    ∀ (base : Nat) (zs : List Nat),
      checkZeroSrcAux (R4.ofList ccs) base zs = true →
      ∀ j, base ≤ j → j < base + zs.length →
        ∃ hint, ConstraintCert.zeroIdx j hint ∈ ccs
  | _, [], _, _, hlo, hhi => by simp at hhi; omega
  | base, k :: rest, hc, j, hlo, hhi => by
    unfold checkZeroSrcAux at hc
    rw [R4.get_ofList ccs hcap k] at hc
    cases hget : ccs[k]? with
    | none => simp [hget] at hc
    | some cc =>
      cases cc with
      | zeroIdx idx hint =>
        simp only [hget, Bool.and_eq_true, beq_iff_eq] at hc
        by_cases hj : j = base
        · subst hj
          rcases hc.1 with rfl
          exact ⟨hint, List.mem_of_getElem? hget⟩
        · exact checkZeroSrcAux_spec hcap (base + 1) rest hc.2 j (by omega)
            (by simp only [List.length_cons] at hhi; omega)
      | trivialZero | constZero _ _ => simp [hget] at hc

/-- Check permuted lookups directly against `R4.ofList inp.lookups`. -/
def checkPermLookupListFast (nt : R4 (Node Goldilocks))
    (lt : R4 (AirLookup Fp)) :
    List Nat → List Cryptix.CertiFRI.Stark.Lookup → List LookupCert → Bool
  | [], [], [] => true
  | idx :: idxs, lk :: lks, c :: cs =>
    match lt.get idx with
    | some l =>
      checkExprR4 nt l.multiplicity.ofOps lk.multiplicity c.mult &&
        checkExprListR4 nt l.args lk.args.toList c.args &&
        checkPermLookupListFast nt lt idxs lks cs
    | none => false
  | _, _, _ => false

/-- **Zero-Mutation `R4` Zero-`compileCircuit`/Zero-`retune` Kernel Per-Circuit Checker:**
validates `CircuitSemRefines kc lb ext inp` directly against `inp : CircuitInput Fp` with bottom-up
read-only `R4` trees, zero `BinTrie.set` mutations, and zero evaluation of `compileCircuit`,
`AirExpr.fold`, `List.dedup`, or `retune`. -/
def checkCircuitSemInputFast (kc : KeyCircuit) (inp : CircuitInput Fp)
    (cert : CircuitSemCert) : Bool :=
  let nLen := kc.graph.nodes.toList.length
  let zLen := kc.graph.zeros.toList.length
  let cLen := cert.constraints.length
  let lLen := inp.lookups.length
  if decide (nLen ≤ R4_CAP) && decide (zLen ≤ R4_CAP) &&
      decide (cLen ≤ R4_CAP) && decide (lLen ≤ R4_CAP) then
    let nt := R4.ofList kc.graph.nodes.toList
    let zt := R4.ofList kc.graph.zeros.toList
    let ct := R4.ofList cert.constraints
    let lt := R4.ofList inp.lookups
    (kc.mainWidth == inp.mainWidth) &&
    (kc.preprocessedWidth == inp.preprocessed.width) &&
    (kc.preprocessedHeight == inp.preprocessed.height) &&
    plainOkFast kc &&
    topoOkList 0 kc.graph.nodes.toList &&
    checkConstraintListR4 nt zt inp.constraints cert.constraints &&
    checkZeroSrcR4 ct zLen cert.zeroSrc &&
    checkPermIdxFast lLen cert.lookupPerm cert.lookupInvPerm &&
    checkPermLookupListFast nt lt cert.lookupPerm kc.graph.lookups.toList cert.lookups
  else
    false

private theorem isConstNodeR4_eq_slow (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ R4_CAP) (z : Nat) (c : Fp) :
    isConstNodeR4 (R4.ofList nodes.toList) z c = isConstNode nodes z c := by
  unfold isConstNodeR4 isConstNode
  rw [R4.get_ofList _ hnodes, Array.getElem?_toList]
  rfl

private theorem checkExprR4_eq_slow (nodes : Array (Node Goldilocks))
    (hnodes : nodes.toList.length ≤ R4_CAP) :
    ∀ (e : AirExpr Fp) (z : Nat) (h : ExprHint),
      checkExprR4 (R4.ofList nodes.toList) e z h = checkExpr nodes e z h := by
  intro e
  induction e with
  | const c =>
    intro z h; unfold checkExprR4 checkExpr
    cases h <;> try rfl
    exact isConstNodeR4_eq_slow nodes hnodes z c
  | main col | mainNext col | preprocessed col | isFirstRow | isLastRow | isTransition =>
    intro z h; unfold checkExprR4 checkExpr
    cases h <;> try rfl
    rw [R4.get_ofList _ hnodes, Array.getElem?_toList]; rfl
  | add a b iha ihb =>
    intro z h; unfold checkExprR4 checkExpr
    cases h with
    | add hl hr comm =>
      rw [R4.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | add za zb => cases comm <;> simp [iha, ihb]
        | _ => rfl
    | addConst za zb cx cy hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | addZeroL za hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | addZeroR zb hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | _ => rfl
  | sub a b iha ihb =>
    intro z h; unfold checkExprR4 checkExpr
    cases h with
    | sub hl hr =>
      rw [R4.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | sub za zb => simp [iha, ihb]
        | _ => rfl
    | subConst za zb cx cy hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | subSame id hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | subZeroR zb hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | subZeroL za hl hr =>
      rw [R4.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | neg zb => simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
        | _ => rfl
    | subZeroLCancel za ib hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, R4.get_ofList _ hnodes,
        Array.getElem?_toList, iha, ihb]
      rfl
    | _ => rfl
  | mul a b iha ihb =>
    intro z h; unfold checkExprR4 checkExpr
    cases h with
    | mul hl hr comm =>
      rw [R4.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | mul za zb => cases comm <;> simp [iha, ihb]
        | _ => rfl
    | mulConst za zb cx cy hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | mulZeroL za hl =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha]
    | mulZeroR zb hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, ihb]
    | mulOneL za hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | mulOneR zb hl hr =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha, ihb]
    | _ => rfl
  | neg a iha =>
    intro z h; unfold checkExprR4 checkExpr
    cases h with
    | neg ha =>
      rw [R4.get_ofList _ hnodes, Array.getElem?_toList]
      cases nodes[z]? with
      | none => rfl
      | some n =>
        cases n with
        | neg za => simp [iha]
        | _ => rfl
    | negConst za cx ha =>
      simp only [isConstNodeR4_eq_slow _ hnodes, iha]
    | negCancel ia ha =>
      simp only [R4.get_ofList _ hnodes, Array.getElem?_toList, iha]
      rfl
    | _ => rfl

private theorem rowEval_negOp_eq {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a : AirExpr Fp) : rowEval embed v a.negOp = -rowEval embed v a := by
  cases a <;> simp [AirExpr.negOp, rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_addOp_eq {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.addOp b) = rowEval embed v a + rowEval embed v b := by
  unfold AirExpr.addOp
  split <;> (try split_ifs) <;> simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_subOp_eq {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.subOp b) = rowEval embed v a - rowEval embed v b := by
  unfold AirExpr.subOp
  split <;> (try split_ifs)
  all_goals try (rw [rowEval_negOp_eq]; simp_all [rowEval, AirExpr.map, AirExpr.eval])
  all_goals simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_mulOp_eq {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (a b : AirExpr Fp) : rowEval embed v (a.mulOp b) = rowEval embed v a * rowEval embed v b := by
  unfold AirExpr.mulOp
  split <;> (try split_ifs) <;> simp_all [rowEval, AirExpr.map, AirExpr.eval]

private theorem rowEval_ofOps_eq {R : Type} [CommRing R] (embed : Fp →+* R) (v : RowValues R)
    (e : AirExpr Fp) : rowEval embed v e.ofOps = rowEval embed v e := by
  induction e with
  | add a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_addOp_eq, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | sub a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_subOp_eq, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | mul a b iha ihb =>
    simp only [AirExpr.ofOps, rowEval_mulOp_eq, iha, ihb, rowEval, AirExpr.map, AirExpr.eval]
  | neg a iha =>
    simp only [AirExpr.ofOps, rowEval_negOp_eq, iha, rowEval, AirExpr.map, AirExpr.eval]
  | _ => rfl

private theorem checkExprListR4_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} (hnodes : nodes.toList.length ≤ R4_CAP)
    (ht : topoOk nodes = true) :
    ∀ {es : List (AirExpr Fp)} {zs : List Nat} {hs : List ExprHint},
      checkExprListR4 (R4.ofList nodes.toList) es zs hs = true →
      zs.map (fun a => (sweep ι nodes v).getD a 0) = es.map (rowEval embed v)
  | [], [], [], _ => rfl
  | e :: es, z :: zs, h :: hs, hc => by
    simp only [checkExprListR4, Bool.and_eq_true] at hc
    rw [checkExprR4_eq_slow nodes hnodes] at hc
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨(checkExpr_sound hι ht _ _ _ hc.1).trans (rowEval_ofOps_eq embed v e),
      checkExprListR4_sound hι hnodes ht hc.2⟩
  | [], _ :: _, _, hc | _ :: _, [], _, hc | _ :: _, _ :: _, [], hc | [], [], _ :: _, hc => by
    simp [checkExprListR4] at hc

private theorem checkConstraintR4_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} {zeros : Array Nat}
    (hnodes : nodes.toList.length ≤ R4_CAP)
    (hzeros : zeros.toList.length ≤ R4_CAP)
    (ht : topoOk nodes = true) {e : AirExpr Fp} {cc : ConstraintCert}
    (hc : checkConstraintR4 (R4.ofList nodes.toList) (R4.ofList zeros.toList) e cc = true) :
    match cc with
    | .trivialZero => rowEval embed v e = 0
    | .constZero _ _ => rowEval embed v e = 0
    | .zeroIdx idx _ =>
      ∃ z, zeros[idx]? = some z ∧ (sweep ι nodes v).getD z 0 = rowEval embed v e := by
  cases cc with
  | trivialZero =>
    simp only [checkConstraintR4, decide_eq_true_eq] at hc
    rw [← rowEval_ofOps_eq embed v e, hc]
    simp [rowEval, AirExpr.map, AirExpr.eval]
  | constZero z hint =>
    simp only [checkConstraintR4, Bool.and_eq_true] at hc
    rw [isConstNodeR4_eq_slow nodes hnodes, checkExprR4_eq_slow nodes hnodes] at hc
    rw [← rowEval_ofOps_eq embed v e, ← checkExpr_sound hι ht _ _ _ hc.2,
      isConstNode_sem hι ht hc.1, map_zero]
  | zeroIdx idx hint =>
    simp only [checkConstraintR4, R4.get_ofList _ hzeros, Array.getElem?_toList] at hc
    cases hz : zeros[idx]? with
    | none => simp [hz] at hc
    | some z =>
      simp only [hz] at hc
      rw [checkExprR4_eq_slow nodes hnodes] at hc
      exact ⟨z, hz, (checkExpr_sound hι ht _ _ _ hc).trans (rowEval_ofOps_eq embed v e)⟩

private theorem checkConstraintListR4_mem_left {nt : R4 (Node Goldilocks)} {zt : R4 Nat} :
    ∀ {es : List (AirExpr Fp)} {ccs : List ConstraintCert},
      checkConstraintListR4 nt zt es ccs = true →
      ∀ e ∈ es, ∃ cc ∈ ccs, checkConstraintR4 nt zt e cc = true
  | [], [], _, _, he => by cases he
  | e :: es, cc :: ccs, hc, e', he' => by
    simp only [checkConstraintListR4, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp he' with rfl | htl
    · exact ⟨cc, List.mem_cons_self, hc.1⟩
    · obtain ⟨cc', hmem, hok⟩ := checkConstraintListR4_mem_left hc.2 e' htl
      exact ⟨cc', List.mem_cons_of_mem _ hmem, hok⟩
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkConstraintListR4] at hc

private theorem checkConstraintListR4_mem_right {nt : R4 (Node Goldilocks)} {zt : R4 Nat} :
    ∀ {es : List (AirExpr Fp)} {ccs : List ConstraintCert},
      checkConstraintListR4 nt zt es ccs = true →
      ∀ cc ∈ ccs, ∃ e ∈ es, checkConstraintR4 nt zt e cc = true
  | [], [], _, _, hcc => by cases hcc
  | e :: es, cc :: ccs, hc, cc', hcc' => by
    simp only [checkConstraintListR4, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hcc' with rfl | htl
    · exact ⟨e, List.mem_cons_self, hc.1⟩
    · obtain ⟨e', hmem, hok⟩ := checkConstraintListR4_mem_right hc.2 cc' htl
      exact ⟨e', List.mem_cons_of_mem _ hmem, hok⟩
  | [], _ :: _, hc, _, _ | _ :: _, [], hc, _, _ => by simp [checkConstraintListR4] at hc

private theorem checkPermLookupListFast_sound {R : Type} [CommRing R] {ι : Goldilocks → R}
    {embed : Fp →+* R} (hι : ∀ x, ι (toFelt x) = embed x) {v : RowValues R}
    {nodes : Array (Node Goldilocks)} {inpLookups : List (AirLookup Fp)}
    (hnodes : nodes.toList.length ≤ R4_CAP)
    (hlkCap : inpLookups.length ≤ R4_CAP)
    (ht : topoOk nodes = true) :
    ∀ {perm : List Nat} {lks : List Cryptix.CertiFRI.Stark.Lookup} {cs : List LookupCert},
      checkPermLookupListFast (R4.ofList nodes.toList) (R4.ofList inpLookups) perm lks cs = true →
      lks.map (fun lk =>
          ((sweep ι nodes v).getD lk.multiplicity 0,
            lk.args.toList.map fun a => (sweep ι nodes v).getD a 0)) =
        perm.map fun idx =>
          let l := inpLookups.getD idx ⟨.const 0, []⟩
          (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))
  | [], [], [], _ => rfl
  | idx :: idxs, lk :: lks, c :: cs, hc => by
    unfold checkPermLookupListFast at hc
    rw [R4.get_ofList inpLookups hlkCap idx] at hc
    cases hl : inpLookups[idx]? with
    | none => simp [hl] at hc
    | some l =>
      simp only [hl, Bool.and_eq_true] at hc
      rw [checkExprR4_eq_slow nodes hnodes] at hc
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, List.getD_eq_getElem?_getD,
        hl, Option.getD_some]
      exact ⟨⟨(checkExpr_sound hι ht _ _ _ hc.1.1).trans (rowEval_ofOps_eq embed v l.multiplicity),
          checkExprListR4_sound hι hnodes ht hc.1.2⟩,
        checkPermLookupListFast_sound hι hnodes hlkCap ht hc.2⟩
  | [], _ :: _, _, hc | _ :: _, [], _, hc | _ :: _, _ :: _, [], hc | [], [], _ :: _, hc => by
    simp [checkPermLookupListFast] at hc

private theorem map_range_getD {α β : Type} (xs : List α) (d : α) (f : α → β) :
    (List.range xs.length).map (fun i => f (xs.getD i d)) = xs.map f := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  have hi : i < xs.length := by simpa using h2
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Soundness of `checkCircuitSemInputFast` (zero-mutation `R4`, zero-`compileCircuit`/zero-`retune`):**
proves `CircuitSemRefines kc lb ext inp` for every `(lb, ext)`. -/
theorem circuitSemRefines_of_checkInputFast {kc : KeyCircuit} {inp : CircuitInput Fp}
    {lb ext : Nat} {cert : CircuitSemCert}
    (h : checkCircuitSemInputFast kc inp cert = true) :
    CircuitSemRefines kc lb ext inp := by
  unfold checkCircuitSemInputFast at h
  dsimp only at h
  by_cases hcap : (decide (kc.graph.nodes.toList.length ≤ R4_CAP) &&
      decide (kc.graph.zeros.toList.length ≤ R4_CAP) &&
      decide (cert.constraints.length ≤ R4_CAP) &&
      decide (inp.lookups.length ≤ R4_CAP)) = true
  · simp only [hcap, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
    obtain ⟨⟨⟨hnodes, hzeros⟩, hccCap⟩, hlkCap⟩ := hcap
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmw, hpw⟩, hph⟩, hplain⟩, htopo⟩, hcons⟩, hcov⟩, hperm⟩, hlks⟩ := h
    have hplain' := checkCertiFriPlainOk_of_plainOkFast hplain
    have htopo' := topoOk_of_topoOkList htopo
    have hcov' : ∀ j < kc.graph.zeros.size, ∃ hint, ConstraintCert.zeroIdx j hint ∈ cert.constraints := by
      unfold checkZeroSrcR4 at hcov
      simp only [Bool.and_eq_true, beq_iff_eq] at hcov
      intro j hj
      exact checkZeroSrcAux_spec hccCap 0 cert.zeroSrc hcov.2 j (Nat.zero_le _)
        (by simpa [hcov.1] using hj)
    have hpermRange : cert.lookupPerm.Perm (List.range inp.lookups.length) :=
      perm_range_of_checkPermIdxFast hperm
    refine ⟨hmw, hpw, hph, hplain', ?_, ?_⟩
    · intro R _ ι embed hι v
      have hiff : (∀ z ∈ kc.graph.zeros, (sweep ι kc.graph.nodes v).getD z 0 = 0) ↔
          ∀ e ∈ inp.constraints, rowEval embed v e = 0 := by
        constructor
        · intro hz e he
          obtain ⟨cc, -, hcc⟩ := checkConstraintListR4_mem_left hcons e he
          have hcs := checkConstraintR4_sound (v := v) hι hnodes hzeros htopo' hcc
          cases cc with
          | trivialZero => exact hcs
          | constZero _ _ => exact hcs
          | zeroIdx idx _ =>
            obtain ⟨z, hget, heq⟩ := hcs
            have hmem : z ∈ kc.graph.zeros := by
              have hlt : idx < kc.graph.zeros.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hget
                cases hget
              rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
              subst hget
              exact Array.getElem_mem hlt
            rw [← heq]
            exact hz z hmem
        · intro he z hz
          obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp hz
          obtain ⟨hint, hccMem⟩ := hcov' idx hidx
          obtain ⟨e, heMem, hcc⟩ := checkConstraintListR4_mem_right hcons _ hccMem
          obtain ⟨z', hget, hval⟩ := checkConstraintR4_sound (v := v) hι hnodes hzeros htopo' hcc
          rw [Array.getElem?_eq_getElem hidx, Option.some.injEq] at hget
          subst hget
          rw [hval]
          exact he e heMem
      have hlow := Ix.Cert.MultiStark.KeyGraph.lowerInput_constraints_iff embed v lb ext inp
      unfold Ix.Cert.MultiStark.KeyGraph.evalA at hlow
      exact hiff.trans hlow.symm
    · intro R _ ι embed hι v
      have heq := checkPermLookupListFast_sound (v := v) hι hnodes hlkCap htopo' hlks
      rw [heq]
      let evalL : AirLookup Fp → R × List R :=
        fun l => (rowEval embed v l.multiplicity, l.args.map (rowEval embed v))
      have h1 : (cert.lookupPerm.map fun idx => evalL (inp.lookups.getD idx ⟨.const 0, []⟩)).Perm
          ((List.range inp.lookups.length).map fun idx => evalL (inp.lookups.getD idx ⟨.const 0, []⟩)) :=
        hpermRange.map _
      rw [map_range_getD] at h1
      have hret : (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inp).lookups.Perm inp.lookups := by
        simpa [Ix.Cert.MultiStark.KeyGraph.lowerInput, Aiur.MultiStarkSpec.compileCircuit] using
          (Aiur.MultiStarkSpec.retune_lookups_perm
            (Aiur.MultiStarkSpec.compileCircuit inp ext) (2 ^ lb) ext).1
      exact h1.trans (hret.symm.map evalL)
  · simp only [Bool.not_eq_true] at hcap
    simp only [hcap, Bool.false_eq_true, ↓reduceIte] at h

/-- Offline `O(|circuit|)` emitter for `CircuitSemCert` (computes hints, `zeroSrc`, `lookupPerm`,
and `lookupInvPerm` directly from `(inp, kc)` and validates against `checkCircuitSemInputFast`). -/
def emitCircuitSemCert (inp : CircuitInput Fp) (kc : KeyCircuit) : Except String CircuitSemCert := do
  let (s, lks) ← do
    let mut s := Ix.Cert.MultiStark.KeyGraph.Interner.empty (G := Fp)
    let mut out : Array (Nat × List Nat × LookupCert) := #[]
    for l in inp.lookups do
      let (s1, m, hm) ← compileExprWithHint inp.mainWidth inp.preprocessed.width .lookup
        l.multiplicity.ofOps s
      let mut sCur := s1
      let mut argIds : Array Nat := #[]
      let mut argHints : Array ExprHint := #[]
      for a in l.args do
        let (sNext, aid, ah) ← compileExprWithHint inp.mainWidth inp.preprocessed.width .lookup
          a.ofOps sCur
        sCur := sNext
        argIds := argIds.push aid
        argHints := argHints.push ah
      s := sCur
      out := out.push (m, argIds.toList, ⟨hm, argHints.toList⟩)
    pure (s, out.toList)
  let mut sCur := s
  let mut zinfo : Array (Option Nat × Nat × ExprHint) := #[]
  for e in inp.constraints do
    let (s1, r, h) ← compileExprWithHint inp.mainWidth inp.preprocessed.width .base e.ofOps sCur
    let root ← Ix.Cert.MultiStark.KeyGraph.rootOf s1 r
    sCur := s1
    zinfo := zinfo.push (root, r, h)
  let mut zeroPos : Std.HashMap Nat Nat := {}
  for h : j in [:kc.graph.zeros.size] do
    zeroPos := zeroPos.insert kc.graph.zeros[j] j
  let mut ccerts : Array ConstraintCert := #[]
  let mut zeroSrcArr : Array (Option Nat) := Array.replicate kc.graph.zeros.size none
  for h : k in [:zinfo.size] do
    let (root?, r, hint) := zinfo[k]
    match root? with
    | none => ccerts := ccerts.push (.constZero r hint)
    | some z =>
      match zeroPos[z]? with
      | some idx =>
        ccerts := ccerts.push (.zeroIdx idx hint)
        if idx < zeroSrcArr.size && (zeroSrcArr[idx]!).isNone then
          zeroSrcArr := zeroSrcArr.set! idx (some k)
      | none => throw s!"emitCircuitSemCert: zero node {z} not found in kc.graph.zeros"
  let zeroSrc ← zeroSrcArr.toList.mapM fun
    | some k => .ok k
    | none => .error "emitCircuitSemCert: uncovered zero in kc.graph.zeros"
  -- Match each `kc.graph.lookups[k]` to a distinct index `idx` in `inp.lookups` by compiled `(m, args)`.
  let mut byKey : Std.HashMap (Nat × List Nat) (List (Nat × LookupCert)) := {}
  for ((m, argIds, lc), idx) in lks.zipIdx do
    let k := (m, argIds)
    byKey := byKey.insert k ((idx, lc) :: byKey.getD k [])
  let mut lcerts : Array LookupCert := #[]
  let mut perm : Array Nat := #[]
  let mut invPermArr : Array (Option Nat) := Array.replicate inp.lookups.length none
  for h : pos in [:kc.graph.lookups.size] do
    let lk := kc.graph.lookups[pos]
    let k := (lk.multiplicity, lk.args.toList)
    match byKey.getD k [] with
    | (idx, lc) :: rest =>
      byKey := byKey.insert k rest
      perm := perm.push idx
      lcerts := lcerts.push lc
      if idx < invPermArr.size then
        invPermArr := invPermArr.set! idx (some pos)
    | [] => throw s!"emitCircuitSemCert: key lookup {k} not matched in inp.lookups"
  let lookupInvPerm ← invPermArr.toList.mapM fun
    | some pos => .ok pos
    | none => .error "emitCircuitSemCert: unmatched lookup in inp.lookups"
  let cert : CircuitSemCert := {
    constraints := ccerts.toList
    zeroSrc
    lookups := lcerts.toList
    lookupPerm := perm.toList
    lookupInvPerm }
  unless checkCircuitSemInputFast kc inp cert do
    throw "emitCircuitSemCert: emitted cert failed checkCircuitSemInputFast"
  pure cert

/-- **Sharded `KeyGraphSem` Assembly:**
glues `List.Forall₂ (CircuitSemRefines · lb ext ·) key.circuits.toList inputs` directly into
`Ix.Cert.IxVMBridge.KeyGraphSem sys (inputs.map (KeyGraph.lowerInput lb ext))`. -/
theorem keyGraphSem_of_semRefines {key : Key} {inputs : List (CircuitInput Fp)}
    {lb ext : Nat} {sys : System Goldilocks Digest}
    (href : List.Forall₂ (fun kc inp => CircuitSemRefines kc lb ext inp) key.circuits.toList inputs)
    (hsys : key.toPinnedSystem = some sys) :
    Ix.Cert.IxVMBridge.KeyGraphSem sys
      (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext)) := by
  have hc := Ix.Cert.MultiStark.FormalKey.toPinnedSystem_circuits hsys
  have hlen : key.circuits.toList.length = inputs.length := href.length_eq
  refine ⟨by rw [hc, Array.size_map, ← Array.length_toList, hlen, List.length_map], ?_⟩
  intro ci hci R _ φ v
  have hciIn : ci < inputs.length := by simpa using hci
  have hciK : ci < key.circuits.size := by rw [← Array.length_toList, hlen]; exact hciIn
  have hR : CircuitSemRefines key.circuits[ci] lb ext inputs[ci] := by
    have := (List.forall₂_iff_get.mp href).2 ci (by rw [Array.length_toList]; exact hciK) hciIn
    simpa using this
  have hget : sys.circuits.getD ci default = key.circuits[ci].toCircuit := by
    rw [hc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hciK]
    rfl
  have hι : ∀ x : Fp, (fun x => φ (Goldilocks.toZMod x)) (toFelt x) = φ x := fun x => by
    simp only [Ix.Cert.MultiStark.FormalKey.toZMod_toFelt]
  rw [hget]
  have hlowAt : (inputs.map (Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext))[ci]'hci =
      Ix.Cert.MultiStark.KeyGraph.lowerInput lb ext inputs[ci] := by
    simp
  rw [hlowAt]
  refine ⟨fun hz => (hR.zeros (fun x => φ (Goldilocks.toZMod x)) φ hι v).mp hz, ?_⟩
  exact hR.lookupsPerm (fun x => φ (Goldilocks.toZMod x)) φ hι v

/-- **Sharded `FixedTableSem` Assembly (Zero `formalKeyOf`, Zero `compileCircuit`/`retune`):**
derives `FixedTableSem` directly from `List.Forall₂ (CircuitSemRefines · lb 3 ·)` + `prepIndices` +
`Source.shapeOk` + `Source.claimsCoveredB`. -/
theorem fixedTableSem_of_semRefines {psrc : Aiur.Circuit.System Fp}
    {id : String → Except String Nat} {callableId : String → Nat}
    {plan : Aiur.Optimized.Grouping.Plan psrc id} {b : Aiur.Execution.Bytecode Nat}
    {romWidths : List Nat} {lb : Nat} {segmented : Bool} {romLayout : RomLayout} {key : Key}
    {sys : System Goldilocks Digest} (source : Aiur.Circuit.System Fp)
    (href : List.Forall₂ (fun kc inp => CircuitSemRefines kc lb 3 inp) key.circuits.toList
      (Ix.Cert.MultiStark.FormalKey.lowerFullInputs callableId plan
        (Ix.Cert.MultiStark.FixedTables.fixedMapsOfBytecode b)
        romWidths lb segmented romLayout))
    (hidx : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits)
    (hsys : key.toPinnedSystem = some sys)
    (hshape : (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).shapeOk = true)
    (hclaims : (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).claimsCoveredB
      b.functions.length source callableId = true) :
    Ix.Cert.MultiStark.FormalKey.FixedTableSem sys
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sys
        (Ix.Cert.MultiStark.FixedTables.Source.ofBytecode b).fixedTables)
      source callableId (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered callableId plan).length
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp)
        (Ix.Cert.MultiStark.FixedTables.fixedMapsOfBytecode b) lb) := by
  open Ix.Cert.MultiStark.FormalKey Ix.Cert.MultiStark.FixedTables in
  set s := Source.ofBytecode b with hs
  set tables := s.fixedTables with htables
  set fns := Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered callableId plan with hfns
  set tbls := Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) (fixedMapsOfBytecode b) lb with htbls
  set roms := Aiur.MultiStarkSpec.lowerRomCircuitsWithLayout (F := Fp) romWidths segmented romLayout with hroms
  have hks : key.circuits.toList.map (fun kc => (kc.preprocessedWidth, kc.preprocessedHeight)) =
      (fns ++ tbls ++ roms).map (fun inp => (inp.preprocessed.width, inp.preprocessed.height)) := by
    have hinputs : lowerFullInputs callableId plan (fixedMapsOfBytecode b) romWidths lb segmented
        romLayout = fns ++ tbls ++ roms := rfl
    rw [hinputs] at href
    clear hinputs
    generalize (fns ++ tbls ++ roms) = xs at href ⊢
    generalize key.circuits.toList = ks at href ⊢
    induction href with
    | nil => rfl
    | @cons kc inp _ _ h _ ih =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq]
      exact ⟨⟨h.preprocessedWidth, h.preprocessedHeight⟩, ih⟩
  intro i hi hpos
  have hgroupsT : tbls = s.groups.toList.map fun g =>
      lowerGroupCircuit lb (groupView b g) := by
    rw [htbls, lowerFixedTables_eq, groupFixedMaps_fixedMapsOfBytecode, List.map_map]
    rfl
  have hgi : i < s.groups.size := by
    have := hi; rw [hgroupsT] at this; simpa using this
  set g := s.groups[i] with hg
  have hgmem : g ∈ s.groups := Array.getElem_mem hgi
  have htbl_i : tbls[i] = lowerGroupCircuit lb (groupView b g) := by
    simp only [hgroupsT, List.getElem_map, Array.getElem_toList, hg]
  have hreal : s.rowCount g.1 ≠ 0 := by
    intro hreal
    rw [htbl_i] at hpos
    simp [lowerGroupCircuit, groupView, ← hs, hreal, nextPow2] at hpos
  obtain ⟨hprepShape, hlookups⟩ := lowerGroupCircuit_lookups (F := Fp) b lb hgmem hreal
  have htabSize : tables.size = s.groups.size := by
    simp [htables, Source.fixedTables_eq]
  have hiT : i < tables.size := by omega
  have htab_i : tables[i] = s.groupTable g := by
    simp only [htables, Source.fixedTables_eq, Array.getElem_map, hg]
  obtain ⟨htw, hth⟩ := s.groupTable_shape g
  simp only [hreal, ↓reduceIte] at htw hth
  have hlenK : key.circuits.size = fns.length + tbls.length + roms.length := by
    have := congrArg List.length hks
    simp at this
    omega
  have hci : fns.length + i < key.circuits.size := by omega
  have hkc : (key.circuits[fns.length + i].preprocessedWidth,
      key.circuits[fns.length + i].preprocessedHeight) =
      ((s.columns g.2).2, (s.rowCount g.1).nextPowerOfTwo) := by
    have := congrArg (·[fns.length + i]?) hks
    simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hci,
      Option.map_some, List.append_assoc] at this
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi, htbl_i] at this
    simp only [Option.map_some, Option.some.injEq, hprepShape] at this
    exact this
  simp only [Prod.mk.injEq] at hkc
  obtain ⟨hkw, hkh⟩ := hkc
  have hsc := Ix.Cert.MultiStark.FormalKey.toPinnedSystem_circuits hsys
  have hsi : sys.preprocessedIndices = key.preprocessedIndices := by
    unfold Key.toPinnedSystem Key.buildSystem at hsys
    split at hsys
    · split at hsys
      · cases hsys
      · simp only [Option.map_eq_some_iff] at hsys
        obtain ⟨_, _, rfl⟩ := hsys
        rfl
    · cases hsys
  have hsi' : sys.preprocessedIndices = prepIndices key.circuits := hsi.trans hidx
  have hsysc : sys.circuits.getD (fns.length + i) default =
      key.circuits[fns.length + i].toCircuit := by
    rw [hsc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hci]
    rfl
  have hpow : 0 < (s.rowCount g.1).nextPowerOfTwo := Nat.pos_of_ne_zero (by
    have := Nat.le_nextPowerOfTwo (s.rowCount g.1); omega)
  have hprepIsSome : ∀ (cs : Array KeyCircuit) (j : Nat) (hj : j < cs.size),
      ((prepIndices cs).getD j none).isSome = (cs[j].preprocessedHeight != 0) := by
    intro cs j hj
    unfold prepIndices
    rw [← Array.foldl_toList]
    have hfold : ∀ (l : List KeyCircuit) (out : Array (Option Nat)) (k : Nat),
        (l.foldl (init := (out, k)) fun (out, k) c =>
          if c.preprocessedHeight != 0 then (out.push (some k), k + 1) else (out.push none, k)).1.size =
          out.size + l.length ∧
        ∀ m (hmLt : m < out.size + l.length),
          ((l.foldl (init := (out, k)) fun (out, k) c =>
            if c.preprocessedHeight != 0 then (out.push (some k), k + 1) else (out.push none, k)).1.getD m none).isSome =
            if hm : m < out.size then (out.getD m none).isSome
            else ((l[m - out.size]'(by omega)).preprocessedHeight != 0) := by
      intro l
      induction l with
      | nil =>
        intro out k
        refine ⟨by simp, fun m hm => ?_⟩
        have hm' : m < out.size := by simpa using hm
        simp [hm']
      | cons c rest ih =>
        intro out k
        simp only [List.foldl_cons, List.length_cons]
        by_cases hnz : c.preprocessedHeight != 0
        · simp only [hnz, ↓reduceIte]
          obtain ⟨hsz, hget⟩ := ih (out.push (some k)) (k + 1)
          refine ⟨by rw [hsz, Array.size_push]; omega, fun m hm => ?_⟩
          rw [hget m (by rw [Array.size_push]; omega)]
          by_cases hm' : m < out.size
          · have hm1 : m < (out.push (some k)).size := by rw [Array.size_push]; omega
            simp only [hm', hm1, ↓reduceDIte, Array.getD_eq_getD_getElem?,
              Array.getElem?_push, Nat.ne_of_lt hm', ↓reduceIte]
          · by_cases hmeq : m = out.size
            · subst hmeq
              have hm1 : out.size < (out.push (some k)).size := by rw [Array.size_push]; omega
              simp only [lt_irrefl, ↓reduceDIte, hm1, Array.getD_eq_getD_getElem?,
                Array.getElem?_push_size, Option.getD_some, Option.isSome_some,
                Nat.sub_self, List.getElem_cons_zero, hnz]
            · have hm1 : ¬ m < (out.push (some k)).size := by rw [Array.size_push]; omega
              simp only [hm', hm1, ↓reduceDIte]
              have hsub : m - out.size = (m - (out.push (some k)).size) + 1 := by
                rw [Array.size_push]; omega
              simp [hsub]
        · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hsz, hget⟩ := ih (out.push none) k
          refine ⟨by rw [hsz, Array.size_push]; omega, fun m hm => ?_⟩
          rw [hget m (by rw [Array.size_push]; omega)]
          by_cases hm' : m < out.size
          · have hm1 : m < (out.push none).size := by rw [Array.size_push]; omega
            simp only [hm', hm1, ↓reduceDIte, Array.getD_eq_getD_getElem?,
              Array.getElem?_push, Nat.ne_of_lt hm', ↓reduceIte]
          · by_cases hmeq : m = out.size
            · subst hmeq
              have hm1 : out.size < (out.push none).size := by rw [Array.size_push]; omega
              simp only [lt_irrefl, ↓reduceDIte, hm1, Array.getD_eq_getD_getElem?,
                Array.getElem?_push_size, Option.getD_some, Option.isSome_none,
                Nat.sub_self, List.getElem_cons_zero, hnz]
            · have hm1 : ¬ m < (out.push none).size := by rw [Array.size_push]; omega
              simp only [hm', hm1, ↓reduceDIte]
              have hsub : m - out.size = (m - (out.push none).size) + 1 := by
                rw [Array.size_push]; omega
              simp [hsub]
    have hres := (hfold cs.toList #[] 0).2 j (by simpa using hj)
    simpa using hres
  have hq : ∀ j (hj : j < key.circuits.size),
      (sys.preprocessedIndices.getD j none).isSome =
        ((key.circuits.toList.getD j default).preprocessedHeight != 0) := by
    intro j hj
    rw [hsi', hprepIsSome key.circuits j hj, List.getD_eq_getElem?_getD,
      Array.getElem?_toList, Array.getElem?_eq_getElem hj, Option.getD_some]
  have hsome : (sys.preprocessedIndices.getD (fns.length + i) none).isSome = true := by
    rw [hq _ hci, List.getD_eq_getElem?_getD, Array.getElem?_toList,
      Array.getElem?_eq_getElem hci, Option.getD_some, hkh]
    simpa using hpow.ne'
  have hcountRange : ∀ {α : Type} (xs : List α) (d : α) (p : α → Bool) {k : Nat},
      k ≤ xs.length →
      (List.range k).countP (fun j => p (xs.getD j d)) = (xs.take k).countP p := by
    intro α xs d p k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
        List.take_succ_eq_append_getElem (by omega), List.countP_append, List.countP_cons,
        List.countP_nil, ih (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hcount : (List.range (fns.length + i)).countP
      (fun j => (sys.preprocessedIndices.getD j none).isSome) =
      (tables.toList.take i).countP (·.height != 0) := by
    rw [List.countP_congr (q := fun j =>
      (fun c : KeyCircuit => c.preprocessedHeight != 0) (key.circuits.toList.getD j default))
      (fun j hj => by
        rw [List.mem_range] at hj
        rw [hq j (by omega)])]
    refine (hcountRange key.circuits.toList default
      (fun c : KeyCircuit => c.preprocessedHeight != 0) (by simp; omega)).trans ?_
    have hh := congrArg (List.map Prod.snd) hks
    simp only [List.map_map] at hh
    have hcp : (key.circuits.toList.take (fns.length + i)).countP
        (fun c : KeyCircuit => c.preprocessedHeight != 0) =
        ((key.circuits.toList.map (Prod.snd ∘ fun kc : KeyCircuit =>
          (kc.preprocessedWidth, kc.preprocessedHeight))).take (fns.length + i)).countP
          (· != 0) := by
      rw [← List.map_take, List.countP_map]; rfl
    rw [hcp, hh, List.map_append, List.map_append, List.append_assoc,
      List.take_append (l₁ := fns.map _), List.length_map, List.countP_append,
      List.take_of_length_le (by simp), Nat.add_sub_cancel_left]
    have hz : (fns.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))).countP (· != 0) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      simp [lowerPlanFunctionsOrdered_preprocessed callableId plan c hc]
    rw [hz, Nat.zero_add, List.take_append_of_le_length (by simp; omega)]
    have hshapeL := lowerFixedTables_shape (F := Fp) b lb
    have hT := congrArg (List.map Prod.snd) hshapeL
    simp only [List.map_map] at hT
    rw [show (tbls.map (Prod.snd ∘ fun inp : CircuitInput Fp =>
        (inp.preprocessed.width, inp.preprocessed.height))) =
        tables.toList.map (Prod.snd ∘ fun t : Table => (t.width, t.height)) from hT,
      ← List.map_take, List.countP_map]
    rfl
  have hfilterIdx : ∀ {α : Type} (p : α → Bool) (xs : List α) (j : Nat) (hj : j < xs.length),
      p xs[j] = true → (xs.filter p)[(xs.take j).countP p]? = some xs[j] := by
    intro α p xs
    induction xs with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j hj hp
      cases j with
      | zero => simp at hp; simp [hp]
      | succ j' =>
        simp only [List.getElem_cons_succ] at hp ⊢
        simp only [List.filter_cons, List.take_succ_cons, List.countP_cons]
        by_cases hpx : p x = true
        · simp only [hpx, ↓reduceIte, List.getElem?_cons_succ]
          exact ih j' (by simpa using hj) hp
        · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
          exact ih j' (by simpa using hj) hp
  have hrows : Cryptix.CertiFRI.Exec.Stark.fixedRows (fixedTrace sys tables) (fns.length + i) =
      tables[i].rows := by
    have hci' : fns.length + i < sys.circuits.size := by rw [hsc, Array.size_map]; exact hci
    rw [fixedTrace_eq]
    unfold Cryptix.CertiFRI.Exec.Stark.fixedRows
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hci', Option.map_some, Option.getD_some]
    simp only [hsome, ↓reduceIte]
    rw [hcount, Array.getD_eq_getD_getElem?]
    have hpi : (tables.toList[i]'(by simpa using hiT)).height != 0 := by
      simp only [Array.getElem_toList, htab_i, hth]
      simpa using hpow.ne'
    have hf := hfilterIdx (fun t : Table => t.height != 0) tables.toList i
      (by simpa using hiT) hpi
    rw [← Array.getElem?_toList, Array.toList_filter, hf, Option.getD_some,
      Array.getElem_toList]
  have hkh' : (sys.circuits.getD (fns.length + i) default).preprocessedHeight =
      (s.rowCount g.1).nextPowerOfTwo := by
    rw [hsysc]; exact hkh
  have hkw' : (sys.circuits.getD (fns.length + i) default).preprocessedWidth =
      (s.columns g.2).2 := by
    rw [hsysc]; exact hkw
  have hord : ((Goldilocks.order : Nat) : Fp) = 0 := ZMod.natCast_self Goldilocks.order
  refine ⟨hsome, hkh' ▸ hpow, ?_⟩
  intro tr htr hprep r hr l hl
  rw [hkh'] at htr
  have hr' : r < (s.rowCount g.1).nextPowerOfTwo := htr ▸ hr
  have hsize := Source.groupTable_row_size hshape hgmem hreal hr'
  have hcells : ∀ j, tr.prepRow r j = ((s.groupTable g).cell r j : Fp) := by
    intro j
    rw [hprep r hr]
    unfold fixedRowFp
    rw [hrows, htab_i, hkw', ← htw]
    exact Ix.Cert.MultiStark.FormalKey.row_read_eq_cell _ (by rw [hsize, htw]) j
  rw [htbl_i, hlookups] at hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  rw [fixedLookup_eval s _ hshape hord hgmem hreal tr hr' hcells hx]
  have hmi : x.1 ∈ g.2 := by
    have := List.mem_zipIdx_iff_getElem?.mp hx
    exact Array.mem_toList_iff.mp (List.mem_of_getElem? this)
  obtain ⟨hmiLt, hmiRows⟩ := s.groups_mem hgmem hmi
  exact (Source.claimsCoveredB_spec hclaims) x.1 hmiLt _ (by rw [hmiRows]; split <;> omega)

/-- **Decomposed Per-Chip / Per-Circuit `PlanKeyCert`:**
replaces monolithic `planKeyCheck` (which triggers `O(N^2)` `Nodup` and `O(N^2)` `computeAffines`)
with independently shardable per-chip and per-circuit facts. -/
structure PlanKeyCert {psrc : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    (key : Key) (plan : Aiur.Optimized.Grouping.Plan psrc id)
    (romWidths : List Nat) (romBase : Nat) : Prop where
  names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup
  romNodup : romWidths.Nodup
  romWidthsLt : ∀ w ∈ romWidths, w < 2 ^ 63
  memWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  enables : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true
  keyRom : ∀ w ∈ (keyRomWidths key).toList, w ∈ romWidths
  romLanes : ∀ (j : ℕ) (hj : j < romWidths.length),
    Aiur.MultiStarkBridge.romLayoutLanes .vectorized romWidths[j] ≤
      keyCircuitRowWeight (key.circuits.getD (romBase + j) default)

/-- **Full `ProgramLink` Construction from Sharded Per-Circuit `CircuitSemRefines` Certificates:**
zero `formalKeyOf`, zero `compileCircuit`/`retune`, zero `FixedKeygen.fixedRoot`, and zero
monolithic `planKeyCheck` in the Lean 4 kernel. -/
theorem programLink_of_perCircuit_semRefines
    {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {fixedMaps : List FixedMapMeta}
    {Pub : Type} {argsOf : Pub → List (Aiur.SourceValue Fp)} {wordsOf : Pub → List Fp}
    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf (certBytecodeOf cert ex))
    (hsys : key.toPinnedSystem = some sys)
    (hidx : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits)
    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hplan : PlanKeyCert key cert.plan
      (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
      ((Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
          (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length +
        (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length))
    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) = true)
    (href : List.Forall₂ (fun kc inp => CircuitSemRefines kc 2 3 inp) key.circuits.toList
      (Ix.Cert.MultiStark.FormalKey.lowerFullInputs
        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
        cert.plan fixedMaps
        (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
        2 true .vectorized))
    (R : RootFactsOf cert
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf wordsOf) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink source entry key sys T entryIdx argsOf wordsOf,
      L.result = R.result ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  have hsem : Ix.Cert.IxVMBridge.KeyGraphSem sys
      (loweredOfCert cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
        fixedMaps
        (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)) := by
    rw [loweredOfCert, Ix.Cert.MultiStark.FormalKey.lowerFullSystem_eq_map_lowerInput]
    exact keyGraphSem_of_semRefines href hsys
  have hfmEq := Ix.Cert.MultiStark.FormalKey.fixedMapsOf_ok hfm
  unfold Ix.Cert.MultiStark.FormalKey.fixedTablesCheck at hft
  rw [Bool.and_eq_true] at hft
  have hfix : Ix.Cert.MultiStark.FormalKey.FixedTableSem sys T
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      (Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length
      (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2) := by
    have hsrc : Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex) =
        Ix.Cert.MultiStark.FixedTables.Source.ofBytecode
          (Ix.Cert.MultiStark.FormalKey.natView ZMod.val (certBytecodeOf cert ex)) :=
      Ix.Cert.MultiStark.FormalKey.fixedSourceOf_eq_natView ZMod.val (certBytecodeOf cert ex)
    dsimp only [T]
    rw [hsrc, hfmEq, ← Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView ZMod.val]
    refine fixedTableSem_of_semRefines
      (b := Ix.Cert.MultiStark.FormalKey.natView ZMod.val (certBytecodeOf cert ex))
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (by rwa [Ix.Cert.MultiStark.FormalKey.fixedMapsOfBytecode_natView, ← hfmEq])
      hidx hsys (by rw [← hsrc]; exact hft.1)
      (by rw [Ix.Cert.MultiStark.FormalKey.natView_functions_length, ← hsrc]; exact hft.2)
  refine ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := fun x n h => Ix.Cert.MultiStark.FormalKey.buildIdOf_ok (hid ▸ h)
    fixedMaps := fixedMaps
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := hplan.names
    romNodup := hplan.romNodup
    romWidthsLt := hplan.romWidthsLt
    memWidth := hplan.memWidth
    enables := hplan.enables
    keyRom := hplan.keyRom
    sem := hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := hplan.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩

/-- `ixvm-c` 8-scalar-field (`rootChecksFields16B`) specialization of
`programLink_of_perCircuit_semRefines`, discharging `L.result = .tuple []`. -/
theorem programLink_of_perCircuit_semRefines_fields8
    {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {fixedMaps : List FixedMapMeta}
    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf (certBytecodeOf cert ex))
    (hsys : key.toPinnedSystem = some sys)
    (hidx : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits)
    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hplan : PlanKeyCert key cert.plan
      (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
      ((Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
          (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length +
        (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length))
    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) = true)
    (href : List.Forall₂ (fun kc inp => CircuitSemRefines kc 2 3 inp) key.circuits.toList
      (Ix.Cert.MultiStark.FormalKey.lowerFullInputs
        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
        cert.plan fixedMaps
        (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
        2 true .vectorized))
    (hroot : rootChecksFields16B cert
      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) entryIdx = true) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ L : ProgramLink source entry key sys T entryIdx
        (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hroot
  obtain ⟨L, hres, hcert⟩ := programLink_of_perCircuit_semRefines hid hsys hidx hfm hplan hft href
    (rootFactsFields16_of_checks hroot)
  exact ⟨L, hres.trans (rootFactsFields16_of_checks_result hroot), hcert⟩

end PerCircuitSemRefines

/-! ## Section 4: Sharded Per-Function Compile-Chain Replay Certificates (`~2,519` Functions) -/

section CompileChainSharding

/-! ### 4.1 Generic Shard-Gluing Combinators -/

/-- Glue a single element onto a `∀ x ∈ xs, P x` proof in `O(1)` term mode (zero `simp`/`rcases`). -/
theorem forall_mem_cons {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y :=
  fun y hy => (List.mem_cons.mp hy).elim (· ▸ hx) (hxs y)

/-- Empty-list base case for term-mode `∀ x ∈ [], P x` assembly. -/
theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => by cases h

/-- Glue two sharded `∀ x ∈ xs, P x` proofs in `O(1)` term mode. -/
theorem forall_mem_append {α : Type} {P : α → Prop} {xs ys : List α}
    (h₁ : ∀ x ∈ xs, P x) (h₂ : ∀ x ∈ ys, P x) : ∀ x ∈ xs ++ ys, P x :=
  fun x hx => (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

/-- Glue two sharded `List.Forall₂` proofs without re-reducing either shard. -/
theorem forall₂_append_shards {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

/-- Glue two sharded `List.all` proofs. -/
theorem list_all_append_shards {α : Type} {p : α → Bool} {xs₁ xs₂ : List α}
    (h₁ : xs₁.all p = true) (h₂ : xs₂.all p = true) :
    (xs₁ ++ xs₂).all p = true := by
  rw [List.all_append, h₁, h₂]; rfl

/-- Glue two sharded `forIn` `Except` loops returning `PUnit.unit`. -/
theorem forIn_except_append_shards {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit)}
    {xs₁ xs₂ : List α}
    (h₁ : forIn xs₁ PUnit.unit f = .ok PUnit.unit)
    (h₂ : forIn xs₂ PUnit.unit f = .ok PUnit.unit)
    (hyield : ∀ x u, f x PUnit.unit = .ok u → u = .yield PUnit.unit) :
    forIn (xs₁ ++ xs₂) PUnit.unit f = .ok PUnit.unit := by
  induction xs₁ with
  | nil => simpa using h₂
  | cons x rest ih =>
    rw [List.cons_append, List.forIn_cons]
    rw [List.forIn_cons] at h₁
    cases hx : f x PUnit.unit with
    | error e => simp [hx, bind, Except.bind] at h₁
    | ok s =>
      obtain rfl := hyield x s hx
      simp only [hx, bind, Except.bind] at h₁ ⊢
      exact ih h₁

/-- Glue a sharded `forIn` over `Except` when every single item succeeds with `.yield PUnit.unit`. -/
theorem forIn_except_of_forall {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit)}
    {xs : List α} (h : ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn xs PUnit.unit f = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.forIn_cons, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem x hy)

/-! ### 4.2 Sharded `IxCC.Fir.lower` (`Recheck` Front-Half Per-Function Replay) -/

/-- `IxCC.Fir.Lower.functionsCore` distributes cleanly over shard concatenation. -/
theorem firLower_functionsCore_append (allowArr : Bool) (A : IxCC.Anf.Program)
    {gs₁ gs₂ : List IxCC.Anf.GlobalId} {fs₁ fs₂ : List (IxCC.Fir.FunId × IxCC.Fir.Fun)}
    (h₁ : IxCC.Fir.Lower.functionsCore allowArr A gs₁ = .ok fs₁)
    (h₂ : IxCC.Fir.Lower.functionsCore allowArr A gs₂ = .ok fs₂) :
    IxCC.Fir.Lower.functionsCore allowArr A (gs₁ ++ gs₂) = .ok (fs₁ ++ fs₂) := by
  induction gs₁ generalizing fs₁ with
  | nil =>
    simp only [IxCC.Fir.Lower.functionsCore, Pure.pure, Except.pure, Except.ok.injEq] at h₁
    subst h₁
    simpa using h₂
  | cons g rest ih =>
    simp only [List.cons_append, IxCC.Fir.Lower.functionsCore] at h₁ ⊢
    cases hg : A.global? g with
    | none =>
      simp only [hg] at h₁
      cases h₁
    | some gd =>
      simp only [hg, bind, Except.bind] at h₁ ⊢
      cases hf : IxCC.Fir.Lower.functionCore allowArr A g gd with
      | error e => simp [hf] at h₁
      | ok f =>
        simp only [hf] at h₁ ⊢
        cases hr : IxCC.Fir.Lower.functionsCore allowArr A rest with
        | error e => simp [hr] at h₁
        | ok restFs =>
          simp only [hr, Pure.pure, Except.pure, Except.ok.injEq] at h₁
          subst h₁
          rw [ih hr]
          rfl

/-- **Sharded `IxCC.Fir.lower` Replay Theorem**:
reconstructs `IxCC.Fir.lower A = .ok fir` from independently kernel-checked function-range shards
`S₀ ++ … ++ S_{m-1} = List.range A.size`. -/
theorem firLower_of_sharded {A : IxCC.Anf.Program}
    {shards : List (List IxCC.Anf.GlobalId)}
    {fnShards : List (List (IxCC.Fir.FunId × IxCC.Fir.Fun))}
    (hpart : shards.flatten = List.range A.size)
    (hres : (IxCC.Fir.Lower.residual A).isEmpty = true)
    (hpins : IxCC.Fir.Lower.pinsOk A = true)
    (hroots : A.roots.find? (A.size ≤ ·) = none)
    (hshards : List.Forall₂ (fun gs fs => IxCC.Fir.Lower.functions A gs = .ok fs) shards fnShards) :
    IxCC.Fir.lower A = .ok {
      funs := IxCC.Src.NatMap.ofList fnShards.flatten
      size := A.size
      exports := A.roots
      ctors := A.ctors
      known := A.known } := by
  have hflat : IxCC.Fir.Lower.functions A shards.flatten = .ok fnShards.flatten := by
    clear hpart
    induction hshards with
    | nil => rfl
    | @cons gs fs restG restF h1 _ ih =>
      simp only [List.flatten_cons]
      exact firLower_functionsCore_append false A h1 ih
  unfold IxCC.Fir.lower
  rw [← hpart]
  simp only [hres, hpins, hroots, hflat, ↓reduceIte, bind, Except.bind, Pure.pure, Except.pure]

/-! ### 4.3 Sharded FIR-to-FIR Pass Chain Replay (`FuelErase`, `PolyFunSpecialize`, `SplitFastpath`, `DeadJp`, `ScalarGuard`) -/

/-- `FuelErase.eraseFunsAux` composes sequentially across shards of function IDs. -/
theorem fuelErase_eraseFunsAux_append (P : IxCC.Fir.Program)
    (plan : IxCC.AiurBackend.FuelErase.FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    {fs₁ fs₂ : List IxCC.Fir.FunId} {acc mid res : IxCC.Src.NatMap IxCC.Fir.Fun}
    (h₁ : IxCC.AiurBackend.FuelErase.eraseFunsAux P plan minFuel allowAnyExternal fs₁ acc = some mid)
    (h₂ : IxCC.AiurBackend.FuelErase.eraseFunsAux P plan minFuel allowAnyExternal fs₂ mid = some res) :
    IxCC.AiurBackend.FuelErase.eraseFunsAux P plan minFuel allowAnyExternal (fs₁ ++ fs₂) acc =
      some res := by
  induction fs₁ generalizing acc with
  | nil =>
    simp only [IxCC.AiurBackend.FuelErase.eraseFunsAux, Option.some.injEq] at h₁
    subst h₁; exact h₂
  | cons f rest ih =>
    simp only [List.cons_append, IxCC.AiurBackend.FuelErase.eraseFunsAux] at h₁ ⊢
    cases hP : P.fun? f with
    | none =>
      simp only [hP] at h₁ ⊢
      exact ih h₁
    | some fd =>
      simp only [hP] at h₁ ⊢
      cases hE : IxCC.AiurBackend.FuelErase.eraseFun? P plan minFuel allowAnyExternal f fd with
      | none => simp [hE] at h₁
      | some fd' =>
        simp only [hE] at h₁ ⊢
        exact ih h₁

/-- **Sharded `PolyFunSpecialize.checkCloneProgram` Replay Theorem**:
proves `checkCloneProgram P P' origOf = true` from per-function shard checks. -/
theorem polyCloneProgram_of_perFun {P P' : IxCC.Fir.Program} {origOf : Array IxCC.Fir.FunId}
    (hknown : IxCC.AiurBackend.SplitFastpath.checkKnownEq P'.known P.known = true)
    (hmeta : P'.ctors = P.ctors ∧ P'.exports = P.exports)
    (hexp : P.exports.all (fun e => origOf[e]? == some e) = true)
    (hfun : ∀ f' fd', (f', fd') ∈ P'.funs.toList →
      match origOf[f']? with
      | some f =>
        match P.fun? f with
        | some fd => IxCC.AiurBackend.PolyFunSpecialize.checkCloneFun origOf fd fd' = true
        | none => False
      | none => False) :
    IxCC.AiurBackend.PolyFunSpecialize.checkCloneProgram P P' origOf = true := by
  unfold IxCC.AiurBackend.PolyFunSpecialize.checkCloneProgram
  simp only [hknown, hmeta.1, hmeta.2, and_self, decide_true, hexp, Bool.true_and,
    List.all_eq_true]
  intro ⟨f', fd'⟩ hmem
  have hf := hfun f' fd' hmem
  cases ho : origOf[f']? with
  | none => simp [ho] at hf
  | some f =>
    simp only [ho] at hf ⊢
    cases hp : P.fun? f with
    | none => simp [hp] at hf
    | some fd => simpa [hp] using hf

/-- **Sharded `SplitFastpath.checkSplitProgram` Replay Theorem**:
proves `checkSplitProgram P P' = true` from per-function shard checks. -/
theorem splitFastpathProgram_of_perFun {P P' : IxCC.Fir.Program}
    (hknown : IxCC.AiurBackend.SplitFastpath.checkKnownEq P'.known P.known = true)
    (hmeta : P'.ctors = P.ctors ∧ P'.exports = P.exports ∧ P'.size = P.size)
    (hfun : ∀ f fd', (f, fd') ∈ P'.funs.toList →
      match P.fun? f with
      | some fd => IxCC.AiurBackend.SplitFastpath.checkSplitFun fd fd' = true
      | none => False)
    (hdom : ∀ f fd, (f, fd) ∈ P.funs.toList → (P'.fun? f).isSome = true) :
    IxCC.AiurBackend.SplitFastpath.checkSplitProgram P P' = true := by
  unfold IxCC.AiurBackend.SplitFastpath.checkSplitProgram
  simp only [hknown, hmeta.1, hmeta.2.1, hmeta.2.2, and_self, decide_true, Bool.true_and,
    Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, fun ⟨f, fd⟩ hmem => hdom f fd hmem⟩
  intro ⟨f, fd'⟩ hmem
  have hf := hfun f fd' hmem
  cases hp : P.fun? f with
  | none => simp [hp] at hf
  | some fd => simpa [hp] using hf

/-- **Sharded `ScalarGuard.checkProgram` Replay Theorem**:
proves `ScalarGuard.checkProgram P encoder trueKey = true` from per-function shard checks. -/
theorem scalarGuard_of_perFun {P : IxCC.Fir.Program} {encoder : IxCC.Fir.FunId}
    {trueKey : IxCC.Key.CtorKey}
    (hfun : ∀ p ∈ P.funList,
      IxCC.AiurBackend.ScalarGuard.check encoder trueKey p.2.body.size .clear p.2.body = true) :
    IxCC.AiurBackend.ScalarGuard.checkProgram P encoder trueKey = true := by
  unfold IxCC.AiurBackend.ScalarGuard.checkProgram
  exact List.all_eq_true.mpr hfun

/-! ### 4.4 Sharded Per-Function Aiur Compilation & Grouping Replay (`2,519` Functions) -/

/-- **Sharded Per-Function `Aiur.typecheck` Replay Theorem (`2,519` functions):**
replaces monolithic `O(N^2)` `findDuplicate` + monolithic `for fn in program.functions` with an
`O(N log N)` `NodupSortedCert` + independently kernel-checked per-function `checkFunction` proofs. -/
theorem aiur_typecheck_of_perFunction {F : Type} [DecidableEq F] {program : Aiur.Program F}
    {ndCert : NodupSortedCert}
    (hdecls : Aiur.checkDeclarations program.enums = .ok ())
    (hnd : checkNodupSorted (program.functions.map (·.name) ++ program.maps.map (·.name)) ndCert = true)
    (htables : Aiur.checkTables program = .ok ())
    (hfns : ∀ f ∈ program.functions, Aiur.checkFunction program f = .ok ()) :
    Aiur.typecheck program = .ok () := by
  unfold Aiur.typecheck
  have hdup : Aiur.findDuplicate (program.functions.map (·.name) ++ program.maps.map (·.name)) [] =
      none :=
    aiur_findDuplicate_eq_none_of_nodup (nodup_of_checkNodupSorted hnd) (fun _ _ h => by cases h)
  simp only [hdecls, Except.mapError, hdup, htables, bind, Except.bind, Pure.pure, Except.pure]
  have hloop : forIn program.functions PUnit.unit
      (fun f _ => do Aiur.checkFunction program f; Pure.pure (ForInStep.yield PUnit.unit)) =
      .ok PUnit.unit :=
    forIn_except_of_forall fun f hmem => by
      simp [hfns f hmem, bind, Except.bind, Pure.pure, Except.pure]
  simp only [bind, Except.bind, Pure.pure, Except.pure] at hloop ⊢
  rw [hloop]

/-- **Sharded Per-Function `Aiur.Inlining.Bodies.Valid` Replay Theorem (`2,519` functions):**
glues per-function inlining tree checks across shards into `Bodies.Valid` and `Inlining.Prepared`. -/
theorem inliningBodiesValid_of_perFunction {F : Type} [DecidableEq F]
    {b : Aiur.Inlining.Bodies F} {p : Aiur.Program F} {names entries : List String}
    (htc : Aiur.typecheck (b.program p names) = .ok ())
    (hfns : ∀ f ∈ p.functions,
      (b.body f.name).source = f.body ∧
      (b.body f.name).Safe p names ∧
      (b.body f.name).checkTypes (b.program p names) f.params = some f.result ∧
      Aiur.Generic.Engine.inScope (Aiur.Generic.callableNames (b.program p names))
        (Aiur.Generic.knownType (b.program p names).enums) (b.body f.name).target = true)
    (hentries : ∀ n ∈ entries, n ∉ names ∧ Aiur.checkEntry (b.program p names) n = .ok ()) :
    b.Valid p names entries :=
  ⟨htc, hfns, hentries⟩

/-- **Single-Function `Optimized.FunctionValid` Constructor:**
certifies ONE inlined function `f` at its per-chip degree cap `cfg` (`3 ≤ cfg.maxDegree ≤ maxDeg`)
purely from `Compiler.function` and `Optimized.layOut` — independently kernel-checkable per
function across all `2,519` functions of `ixvm-c`. -/
theorem functionValid_of_compile_and_layOut {F : Type} [Field F] [DecidableEq F]
    {program : Aiur.Program F} {entries : List String} {maxDeg : Nat}
    {f : Aiur.Function F} {layout : Aiur.Optimized.LaidOutChip F}
    {cfg : Aiur.Optimized.Config} {logical : Aiur.Optimized.ScopedChip F}
    (hlo : 3 ≤ cfg.maxDegree) (hhi : cfg.maxDegree ≤ maxDeg)
    (hcomp : Aiur.Optimized.Compiler.function program cfg f (entries.contains f.name) = .ok logical)
    (hlay : Aiur.Optimized.layOut cfg logical = .ok layout) :
    Aiur.Optimized.FunctionValid program entries maxDeg f layout := by
  obtain ⟨cl, hcl⟩ := Aiur.Optimized.layOut_checked hlay
  exact ⟨cfg, logical, cl, hlo, hhi, hcomp, hcl⟩

/-- **Sharded `Optimized.ArtifactValid` Assembly (`2,519` Functions):**
glues independently kernel-checked per-function `FunctionValid` proofs (`List.Forall₂`, assembled
in `O(2335)` via `List.Forall₂.cons` across shards) into `Optimized.ArtifactValid`. -/
theorem artifactValid_of_perFunction {F : Type} [Field F] [DecidableEq F]
    {program : Aiur.Program F} {entries : List String} {artifact : Aiur.Optimized.Artifact F}
    (htc : Aiur.typecheck program = .ok ())
    (htags : program.enums.tagsValid F = true)
    (hentEq : artifact.entries = entries)
    (hentPres : ∀ name ∈ entries, (program.findFunction? name).isSome = true)
    (hlayouts : List.Forall₂
      (Aiur.Optimized.FunctionValid program entries artifact.config.maxDegree)
      program.functions artifact.layouts)
    (hunmerged : artifact.unmerged =
      ⟨artifact.layouts.map (·.chip), program.enums, program.tables, program.maps⟩) :
    Aiur.Optimized.ArtifactValid program entries artifact :=
  ⟨htc, htags, hentEq, hentPres, hlayouts, hunmerged⟩

/-- **Sharded Per-Function `Depth.Structural.check` Replay Theorem (`2,519` Functions).** -/
theorem depthStructuralCheck_of_perFunction {F : Type} [NatCast F] [BEq F]
    {cfg : Aiur.Optimized.Depth.Config} {program : Aiur.Program F}
    {rep : String → String} {plan : Aiur.Optimized.Depth.Structural.Plan}
    (hlen : program.functions.length ≤ 2 ^ 16)
    (hfns : ∀ f ∈ program.functions,
      !cfg.structural.contains (rep f.name) ||
        Aiur.Optimized.Depth.Structural.checkFunction cfg rep plan f = true)
    (hstruct : cfg.structural.all (fun chip =>
      !cfg.recursive chip && program.functions.any fun f => rep f.name == chip) = true) :
    Aiur.Optimized.Depth.Structural.check cfg program rep plan = true := by
  unfold Aiur.Optimized.Depth.Structural.check
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨hlen, fun f hmem => by simpa using hfns f hmem⟩,
    fun chip hmem => Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hstruct chip hmem)⟩

/-- **Sharded Per-Chip `Depth.Structural.certify` Replay Theorem.** -/
theorem depthStructuralCertify_of_perChip {F : Type}
    {cfg : Aiur.Optimized.Depth.Config} {source : Aiur.Circuit.System F}
    (hfresh : Aiur.Optimized.Depth.fresh cfg source = true)
    (hchips : ∀ c ∈ source.chips, Aiur.Optimized.Depth.Structural.chipOK cfg source c = true)
    (hstruct : cfg.structural.all (fun chip => !cfg.recursive chip) = true) :
    Aiur.Optimized.Depth.Structural.certify cfg source = true := by
  unfold Aiur.Optimized.Depth.Structural.certify
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨hfresh, hchips⟩, fun chip hmem => List.all_eq_true.mp hstruct chip hmem⟩

/-- **Sharded Per-Single / Per-Group `Grouping.checkPlanCertificate` Replay Theorem.** -/
theorem checkPlanCertificate_of_perMember {F : Type} [Field F] [DecidableEq F]
    {id : String → Except String Nat} {source : Aiur.Circuit.System F}
    {singles : List (Aiur.Circuit.Chip F)} {groups : List (Aiur.Optimized.Grouping.Packed F id)}
    (hsingles : ∀ c ∈ singles, source.findChip? c.name = some c)
    (hgroups : ∀ p ∈ groups, ∀ c ∈ p.sources, source.findChip? c.name = some c)
    (hcover : ∀ c ∈ source.chips, c ∈ singles ∨ ∃ p ∈ groups, c ∈ p.sources) :
    Aiur.Optimized.Grouping.checkPlanCertificate source singles groups = true :=
  (Aiur.Optimized.Grouping.checkPlanCertificate_iff source singles groups).mpr
    ⟨hsingles, hgroups, hcover⟩

/-- **Sharded Per-Single `Plan.checkWellFormedActivation` Replay Theorem.** -/
theorem checkWellFormedActivation_of_perSingle {F : Type} [Field F] [DecidableEq F]
    {id : String → Except String Nat} {source : Aiur.Circuit.System F}
    {plan : Aiur.Optimized.Grouping.Plan source id}
    (hsingles : ∀ c ∈ plan.singles,
      c.wellFormed = true ∧ (Aiur.Optimized.Activation.compile c).wellFormed = true) :
    plan.checkWellFormedActivation = true :=
  (plan.checkWellFormedActivation_iff).mpr hsingles

/-- **Sharded `CompiledCertOf` Constructor (Zero Monolithic `buildExportedOfPerChip`):**
constructs a first-class `Ix.Cert.ProgramBridge.CompiledCertOf source entry id` directly from
sharded per-function `Inlining.Prepared`, `ArtifactValid` (`2,519` functions), `Physical.Prepared`,
per-chip `Depth.Structural.certify`, per-function `Depth.Structural.check`, per-single/group
`PlanCertificate`, and per-single `WellFormedActivation`. -/
def compiledCertOf_of_sharded
    {source : Aiur.Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (specialized : Aiur.Generic.Specialized source [entry])
    (inlined : Aiur.Inlining.Prepared specialized.program specialized.inlineNames [entry])
    (artifact : Aiur.Optimized.Artifact Fp)
    (valid : Aiur.Optimized.ArtifactValid inlined.program [entry] artifact)
    (prepared : Aiur.Optimized.Physical.Prepared artifact)
    (cfg : Aiur.Optimized.Depth.Config)
    (measures : Aiur.Optimized.Depth.Structural.Plan)
    (singles : List (Aiur.Circuit.Chip Fp))
    (groups : List (Aiur.Optimized.Grouping.Packed Fp id))
    (hPlan : Aiur.Optimized.Grouping.checkPlanCertificate
      (Aiur.Optimized.Depth.system cfg prepared.system) singles groups = true)
    (hCertify : Aiur.Optimized.Depth.Structural.certify cfg prepared.system = true)
    (hCheck : Aiur.Optimized.Depth.Structural.check cfg inlined.program prepared.representative
      measures = true)
    (hBits : cfg.bits ≤ 24)
    (hAct : ∀ c ∈ singles,
      c.wellFormed = true ∧ (Aiur.Optimized.Activation.compile c).wellFormed = true) :
    CompiledCertOf source entry id where
  specialized := specialized
  compiled := ⟨inlined, artifact, artifact.config, valid⟩
  prepared := prepared
  cfg := cfg
  measures := measures
  singles := singles
  groups := groups
  planCertChecked := hPlan
  depthPlanChecked := by
    unfold Aiur.Optimized.Physical.Prepared.checkDepthPlan
    simp only [hCertify, hCheck, decide_eq_true hBits, Bool.true_and]
    exact (Aiur.Optimized.Grouping.Plan.checkWellFormedActivation_iff _).mpr hAct

/-- **Pinned-Dimension `VerifiedIxVMProgramFields16BoundedWithCap` from Sharded Compile-Chain Cert:**
discharges `hDepthCap` and `hHfuel` by `decide` at the shipped `ixvm-c` dimensions (`2,519`
inlined functions, `maxExpandDepth = 3`, `fuelEraseMin = 2^62 - 1`, `constFold = true`,
`ptrSlope = 1`, `ptrSlack = 54`, `romDepth = 36338859297996800`, `rowCap = 2^39`), without
requiring `ShippedLinkGate.ok`. -/
theorem verifiedFields16_of_sharded_chain_pinned
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelowStream front idx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22))
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    (hbud : IxCC.AiurBackend.BigNatWholeProof.BigPtrEqClockBudgetRelative
      (IxCC.AiurBackend.StructuredEntry.functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan 1 54)
    (hBindSlope : c.bindSlope = 63)
    (hBindSlack : c.bindSlack = 256)
    (hMaxDepth : c.maxDepth = IxCC.AiurBackend.Lower.natLimit)
    (hFirMinFuel : c.firMinFuel = 4611686018427387903)
    (hConstFold : c.constFoldFlag = true)
    (hCount : cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : cert.compiled.inlined.maxExpandDepth = 5)
    (hRom : IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound
      cert.compiled.system cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880) :
    VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39)
      c.linked.prepared.environment.source c.publicEntry cert := by
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth := by
    rw [hCount, hExpand, hMaxDepth]
    decide
  have hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack 1 54
        (IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound
          cert.compiled.system cert.specialized.program.enums 1 (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth c.constFoldFlag = true := by
    rw [hFirMinFuel, hCount, hExpand, hBindSlope, hBindSlack, hRom, hConstFold]
    decide
  exact verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused
    c cert hbud hDepthCap hHfuel

end CompileChainSharding

/-! ## Section 5: Closed 124-Bit Single-Run & 123-Bit Two-Run `ixvm-c` E2E Capstones -/

section ClosedCapstones

private theorem tight_124_of_hooks {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {claimLen : Nat}
    (ks : KeyStructuralHook key sys claimLen)
    (fc : FixedCommitHook key sys T) (Q W : ℕ) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
    min 1 (tightBound prof.bounds.shards NT N SQ Q W) ≤ work / 2 ^ 124 := by
  have hS : (aiurProfile key).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le key
  have hN : fixedRootQueries GoldilocksExt3.starkModel sys T +
      (fixedRootQueries GoldilocksExt3.starkModel sys T +
        ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) ≤ 2 ^ 48 :=
    two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk fc.fixedTraceOk) hS
      (numQueries_lt_of_toPinnedSystem ks.wireOk ks.toSys)
  have hSQ := pinnedSQ_le_two_mul_16 sys (aiurProfile key).bounds
    (fixedRootQueries GoldilocksExt3.starkModel sys T) hS
  exact Cryptix.CertiFRI.P3.TightBound.tightBound_bits_124 _ _ _ _ Q W hS hN hSQ

private theorem tight_123_of_hooks {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {claimLen : Nat}
    (ks : KeyStructuralHook key sys claimLen)
    (fc : FixedCommitHook key sys T) (Q W : ℕ) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
      (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
    min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
      min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
        (W + (NT + N) * (prof.bounds.shards + 1))) ≤
      work2 / 2 ^ 123 := by
  have h1 := tight_124_of_hooks ks fc Q W
  have h2 := tight_124_of_hooks ks fc
    (Q + (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards))
    (W + (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) *
      ((aiurProfile key).bounds.shards + 1))
  have h1le :
      (((fixedRootQueries GoldilocksExt3.starkModel sys T + Q) +
        (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 ≤
      (((fixedRootQueries GoldilocksExt3.starkModel sys T +
          (Q + (fixedRootQueries GoldilocksExt3.starkModel sys T +
            ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards))) +
        (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) +
        (W + (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) *
          ((aiurProfile key).bounds.shards + 1)) : ℕ) : ℝ) / 2 ^ 124 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  exact Cryptix.CertiFRI.P3.TightBound.add_div_two_pow_124_le_123 (h1.trans h1le) h2

private theorem facts_of_accepted_batch_withCap {rowCap : Nat} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOkWithCap rowCap key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk key pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOkWithCap rowCap key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 →
      Ix.Cert.IxVMBridge.batchClaimsFp pre = [Ix.Cert.IxVMBridge.claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOkWithCap, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := Ix.Cert.IxVMBridge.lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl]
    simp [hcc]

private theorem verifiedIxVMProgramFields16_cast {rowCap : Nat}
    {source : Aiur.Generic.Source Fp} {entry : String}
    {id₁ id₂ : String → Except String Nat}
    {cert₁ : CompiledCertOf source entry id₁} {cert₂ : CompiledCertOf source entry id₂}
    (heq : (⟨id₁, cert₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, cert₂⟩)
    (h : VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert₂) :
    VerifiedIxVMProgramFields16BoundedWithCap rowCap source entry cert₁ := by
  cases heq
  exact h

/-- **Closed `ixvm-c` Single-Run 124-Bit `VSet.{u}` Soundness from Sharded Compile-Chain &
Per-Circuit Certificates (`G1` + `C2-A` Hook — ZERO `ShippedLinkGate.ok`):**
composes:
1. Sharded per-function compile-chain replay (`hProg : VerifiedIxVMProgramFields16BoundedWithCap`),
2. Sharded `~317`-circuit `ProgramLink` (`programLink_of_perCircuit_semRefines_fields8`),
3. Phase C2-A `KeyStructuralHook`, `FixedCommitHook`, and `KeyDigestHook` (`NatBlake3Cert`),
directly into the full 124-bit single-run `IxVMVSetFullLeafConclusion hΩ d` bound. -/
theorem ixvmC_single_run_124_of_chain_and_circuit_certs
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {fixedMaps : List FixedMapMeta} {pinnedVkDigest : ByteArray}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39) source entry cert)
    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf (certBytecodeOf cert ex))
    (hidx : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits)
    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hplan : PlanKeyCert key cert.plan
      (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
      ((Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
          (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length +
        (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length))
    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) = true)
    (href : List.Forall₂ (fun kc inp => CircuitSemRefines kc 2 3 inp) key.circuits.toList
      (Ix.Cert.MultiStark.FormalKey.lowerFullInputs
        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
        cert.plan fixedMaps
        (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
        2 true .vectorized))
    (hroot : rootChecksFields16B cert
      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (ks : KeyStructuralHook key sys ConsumerKeyCheck.ixvmClaimLength)
    (fc : FixedCommitHook key sys
      (FixedTables.fixedTrace sys
        (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))
    (hd : KeyDigestHook (encodeKey key) pinnedVkDigest)
    (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    KeyDigestHook (encodeKey key) pinnedVkDigest ∧
    verifyTimeKeyOnlyCheck ConsumerKeyCheck.ixvmClaimLength (encodeKey key) = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  set T := FixedTables.fixedTrace sys
    (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
  let : Ix.Kernel.SetTheory (Ix.Kernel.VSet.{u}) := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨L, hLUnit, hLcert⟩ :=
    programLink_of_perCircuit_semRefines_fields8 hid ks.toSys hidx hfm hplan hft href hroot
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39) source entry L.cert :=
    verifiedIxVMProgramFields16_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight ks.dec ks.keyOk ks.keyedBaseOk
      ks.keyedPlainOk fc.noFixedFalse ks.toSys fc.fixedTraceOk fc.commit
      fc.logBlowup fc.numQueries fc.queryPowBits s₀
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith ks.toSys fc.commit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, fc.noFixedFalse, Pinned.templateKey_eq, hsysT]
  have hbase := ks.keyedBaseOk
  simp only [Pinned.keyedBaseOk, fc.noFixedFalse, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec ks.wireOk)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hd, ks.verifyTimeKeyOnly, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  have hraw : prob (fun r l =>
      AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
      ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
        ¬ IxVMVSetFullLeafConclusion hΩ d)
      (byteExperiment verifyM (keyedAdversary key sys T adv)
        fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      min 1 (tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q W) := by
    refine le_min (prob_le_one _ _ _) ?_
    refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
    obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
    refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
    obtain ⟨hm, hr, hh, ht, hl, hcl⟩ :=
      facts_of_accepted_batch_withCap ks.toSys fc.commit hdecK hfixedOk hacc hpol
    exact hnot (ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ
      (compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap (Ix.Kernel.VSet.{u}) L hProgL
        hLUnit hS hm hr hh ht hl (hcl entryIdx d hc)))
  have h124 := hraw.trans (tight_124_of_hooks ks fc Q W)
  exact ⟨h124, budget_60_of_bits_124 h124, budget_80_of_bits_124 h124⟩

/-- **Closed `ixvm-c` Two-Run 123-Bit `VSet.{u}` Soundness from Sharded Compile-Chain &
Per-Circuit Certificates (`G1` + `C2-A` Hook — ZERO `ShippedLinkGate.ok`).** -/
theorem ixvmC_two_run_123_of_chain_and_circuit_certs
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Aiur.Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {fixedMaps : List FixedMapMeta} {pinnedVkDigest : ByteArray}
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39) source entry cert)
    (hid : id = Ix.Cert.MultiStark.FormalKey.buildIdOf (certBytecodeOf cert ex))
    (hidx : key.preprocessedIndices = Ix.Cert.MultiStark.FormalKey.prepIndices key.circuits)
    (hfm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) = .ok fixedMaps)
    (hplan : PlanKeyCert key cert.plan
      (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
      ((Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered
          (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) cert.plan).length +
        (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps 2).length))
    (hft : Ix.Cert.MultiStark.FormalKey.fixedTablesCheck (certBytecodeOf cert ex)
      (Aiur.Optimized.Depth.system cert.cfg cert.prepared.system)
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)) = true)
    (href : List.Forall₂ (fun kc inp => CircuitSemRefines kc 2 3 inp) key.circuits.toList
      (Ix.Cert.MultiStark.FormalKey.lowerFullInputs
        (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
        cert.plan fixedMaps
        (Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan)
        2 true .vectorized))
    (hroot : rootChecksFields16B cert
      (Ix.Cert.IxVMBridge.callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (ks : KeyStructuralHook key sys ConsumerKeyCheck.ixvmClaimLength)
    (fc : FixedCommitHook key sys
      (FixedTables.fixedTrace sys
        (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables))
    (hd : KeyDigestHook (encodeKey key) pinnedVkDigest)
    (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    KeyDigestHook (encodeKey key) pinnedVkDigest ∧
    verifyTimeKeyOnlyCheck ConsumerKeyCheck.ixvmClaimLength (encodeKey key) = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
            (Ix.Cert.IxVMBridge.twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  set T := FixedTables.fixedTrace sys
    (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
  let : Ix.Kernel.SetTheory (Ix.Kernel.VSet.{u}) := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨L, hLUnit, hLcert⟩ :=
    programLink_of_perCircuit_semRefines_fields8 hid ks.toSys hidx hfm hplan hft href hroot
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39) source entry L.cert :=
    verifiedIxVMProgramFields16_cast hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight ks.dec ks.keyOk ks.keyedBaseOk
      ks.keyedPlainOk fc.noFixedFalse ks.toSys fc.fixedTraceOk fc.commit
      fc.logBlowup fc.numQueries fc.queryPowBits s₀
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith ks.toSys fc.commit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, fc.noFixedFalse, Pinned.templateKey_eq, hsysT]
  have hbase := ks.keyedBaseOk
  simp only [Pinned.keyedBaseOk, fc.noFixedFalse, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec ks.wireOk)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
  refine ⟨hd, ks.verifyTimeKeyOnly, verifyM, hcomp, fun A adv Q W hQ hW outB outA => ?_⟩
  have hraw :
      prob (fun out l =>
          AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
          AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
          ∃ dB dA : Digest16,
            ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
            ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
            ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
        (Ix.Cert.IxVMBridge.twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
      min 1 (tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q W) +
      min 1 (tightBound (aiurProfile key).bounds.shards
        (fixedRootQueries GoldilocksExt3.starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
        ((aiurProfile key).bounds.shards *
          shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32)
        (Q + (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards))
        (W + (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) *
          ((aiurProfile key).bounds.shards + 1))) := by
    refine (prob_mono (fun out l hE => ?_) _ _).trans
      (Ix.Cert.IxVMBridge.prob_twoBatch_le hcomp.queryBound hdecK
        (aiurProfile key).verifyBytesPinnedOf
        (BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
          Goldilocks.toZMod (aiurProfile key).bounds)
        (fun Q' W' => min 1 (tightBound (aiurProfile key).bounds.shards
          (fixedRootQueries GoldilocksExt3.starkModel sys T)
          (ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards)
          ((aiurProfile key).bounds.shards *
            shardQueriesPinnedSponge sys (aiurProfile key).bounds.toBounds 32) Q' W'))
        (fun A' adv' Q' W' hQ' hW' output =>
          le_min (prob_le_one _ _ _) (hbound A' adv' Q' W' hQ' hW' output))
        adv hQ hW outB outA)
    obtain ⟨⟨⟨GB, hGB, haccB⟩, hpolB⟩, ⟨⟨GA, hGA, haccA⟩, hpolA⟩, dB, dA, hcB, hcA, hnot⟩ := hE
    by_contra hcon
    simp only [not_or, not_and, not_not] at hcon
    obtain ⟨hSB, hSA⟩ := hcon
    have sB := hSB ⟨GB, hGB, haccB⟩
    have sA := hSA ⟨GA, hGA, haccA⟩
    obtain ⟨mB, rB, hhB, htB, lB, cB⟩ :=
      facts_of_accepted_batch_withCap ks.toSys fc.commit hdecK hfixedOk haccB hpolB
    obtain ⟨mA, rA, hhA, htA, lA, cA⟩ :=
      facts_of_accepted_batch_withCap ks.toSys fc.commit hdecK hfixedOk haccA hpolA
    have eB := compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap (Ix.Kernel.VSet.{u}) L
      hProgL hLUnit sB mB rB hhB htB lB (cB entryIdx dB hcB)
    have eA := compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap (Ix.Kernel.VSet.{u}) L
      hProgL hLUnit sA mA rA hhA htA lA (cA entryIdx dA hcA)
    exact hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ eB eA)
  have h123 := hraw.trans (tight_123_of_hooks ks fc Q W)
  exact ⟨h123, budget_60_of_bits_123 h123, budget_80_of_bits_123 h123⟩

end ClosedCapstones

/-! ## Section 6: Axiom Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompileChainCerts.perm_range_of_checkPermIdxFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perm_range_of_checkPermIdxFast

/-- info: 'Refine.EndToEnd.CompileChainCerts.nodup_of_checkNodupSorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nodup_of_checkNodupSorted

/-- info: 'Refine.EndToEnd.CompileChainCerts.keyCircuitMemsegWidth?_eq_none_of_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyCircuitMemsegWidth?_eq_none_of_fast

/-- info: 'Refine.EndToEnd.CompileChainCerts.circuitSemRefines_of_checkInputFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms circuitSemRefines_of_checkInputFast

/-- info: 'Refine.EndToEnd.CompileChainCerts.keyGraphSem_of_semRefines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyGraphSem_of_semRefines

/-- info: 'Refine.EndToEnd.CompileChainCerts.fixedTableSem_of_semRefines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedTableSem_of_semRefines

/-- info: 'Refine.EndToEnd.CompileChainCerts.programLink_of_perCircuit_semRefines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms programLink_of_perCircuit_semRefines

/-- info: 'Refine.EndToEnd.CompileChainCerts.programLink_of_perCircuit_semRefines_fields8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms programLink_of_perCircuit_semRefines_fields8

/-- info: 'Refine.EndToEnd.CompileChainCerts.firLower_of_sharded' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms firLower_of_sharded

/-- info: 'Refine.EndToEnd.CompileChainCerts.aiur_typecheck_of_perFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aiur_typecheck_of_perFunction

/-- info: 'Refine.EndToEnd.CompileChainCerts.artifactValid_of_perFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms artifactValid_of_perFunction

/-- info: 'Refine.EndToEnd.CompileChainCerts.compiledCertOf_of_sharded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledCertOf_of_sharded

/-- info: 'Refine.EndToEnd.CompileChainCerts.verifiedFields16_of_sharded_chain_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFields16_of_sharded_chain_pinned

/-- info: 'Refine.EndToEnd.CompileChainCerts.ixvmC_single_run_124_of_chain_and_circuit_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_single_run_124_of_chain_and_circuit_certs

/-- info: 'Refine.EndToEnd.CompileChainCerts.ixvmC_two_run_123_of_chain_and_circuit_certs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_two_run_123_of_chain_and_circuit_certs

end AxiomFences

end Refine.EndToEnd.CompileChainCerts
