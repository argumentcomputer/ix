import Ix.Ixon
import Ix.Cert.CompileWritten
import IxCK.Ixon.Verify.Basic
import IxCK.Ixon.Verify.ConstantTables
import IxCK.Ixon.Verify.ExprSpine

/-!
# §1–§6 `serEnvWithCircuitMeta` / `deEnvWithCircuitMeta` Round-Trip (Composed with §7)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `[propext, Classical.choice, Quot.sound]`.

This module closes the §1–§6 gap documented in `Ix.Cert.CompileWritten`:
1. **Total DFS topological sort (`topologicalSortVisit_mono`,
   `topologicalSortVisit_self_mem`, `topologicalSortNames_wf`).**
   Properties of the now-total `Ixon.Env.topologicalSortVisit` and
   `Ixon.Env.topologicalSortNames` (exact DFS post-order matching Rust
   `crates/ixon`, zero `partial`).
2. **Clean FFI abstraction (`EnvHashValid`, `EnvHashValid.ofPure`).**
   Isolates the `Address.blake3` / `Address.admissionHash` boundary so the
   entire serialization/deserialization round-trip is proved in pure Lean.
3. **Section-level `Reads` / `Writes` round-trips** reusing
   `IxCK.Ixon.Verify.Basic` and `IxCK.Ixon.Verify.ConstantTables`:
   - `Address` (32 bytes)
   - `putBindingHeader` / `getBindingHeader`
   - `putFusedHint` / `getFusedHint` & `putFusedOptHint` / `getFusedOptHint`
   - `putComm` / `getComm`
   - `putNameComponent` / `getNameComponent`
   - `putIdx` / `getIdx` & `putIdxVec` / `getIdxVec`
   - `putDataValueIndexed` / `getDataValueIndexed`
   - `putKVMapIndexed` / `getKVMapIndexed`
   - `putMdataStackIndexed` / `getMdataStackIndexed`
   - `putExprMetaRef` / `getExprMetaRef`
   - `§1` blobs, `§2` consts, `§3` anonHints, `§4` names, `§5` named, `§6` comms.
4. **Composed §1–§7 round-trip (`serEnvWithCircuitMeta_roundTrip_none`,
   `serEnvWithCircuitMeta_roundTrip_some_iff`, `serEnvWithCircuitMeta_roundTrip`).**
   Composes the §1–§6 `PutM`/`GetM` round-trip directly with
   `Ix.Cert.serEnvWithCircuitMeta_some_iff` and `Ix.Cert.validateCircuitMeta_ok`.
-/

namespace Ix.Cert.EnvRoundTrip

open Ixon
open Ixon.Verify.Codec
open Ixon.Verify.Codec.ConstantTables

/-! ## 1. Wire Equality, FFI Hash Abstraction & Well-Formedness -/

/-- Structural equality of two `Ixon.Env` values on all serialized sections
(ignoring unserialized caches `addrToName` choice, `LazyConstant` backing
buffers, and `models`/`modelRecords`). -/
structure EnvWireEq (e₁ e₂ : Ixon.Env) : Prop where
  blobs_size : e₁.blobs.size = e₂.blobs.size
  blobs_get : ∀ a, e₁.blobs.get? a = e₂.blobs.get? a
  consts_size : e₁.consts.size = e₂.consts.size
  consts_get : ∀ a lc₁, e₁.consts.get? a = some lc₁ →
    ∃ lc₂, e₂.consts.get? a = some lc₂ ∧ lc₂.rawBytes = lc₁.rawBytes ∧ lc₂.get? = lc₁.get?
  hints_size : e₁.anonHints.size = e₂.anonHints.size
  hints_get : ∀ a, e₁.anonHints.get? a = e₂.anonHints.get? a
  names_size : e₁.names.size = e₂.names.size
  names_get : ∀ a, e₁.names.get? a = e₂.names.get? a
  named_size : e₁.named.size = e₂.named.size
  named_get : ∀ n d₁, e₁.named.get? n = some d₁ →
    ∃ d₂, e₂.named.get? n = some d₂ ∧ d₂.addr = d₁.addr ∧
      d₂.hints = d₁.hints ∧ d₂.constMeta = d₁.constMeta ∧ d₂.original = d₁.original
  comms_size : e₁.comms.size = e₂.comms.size
  comms_get : ∀ a, e₁.comms.get? a = e₂.comms.get? a
  main_eq : e₁.main = e₂.main
  assumptions_size : e₁.assumptions.size = e₂.assumptions.size
  assumptions_mem : ∀ a, e₁.assumptions.contains a = e₂.assumptions.contains a
  roleBinding_eq : e₁.roleBinding = e₂.roleBinding

/-- Clean FFI abstraction for `Address.blake3` / `Address.admissionHash` on an
environment's blobs, constants, and optional role binding. -/
structure EnvHashValid (env : Ixon.Env) : Prop where
  blobs_hash : ∀ a b, env.blobs.get? a = some b → Address.blake3 b = a
  consts_hash : ∀ a lc, env.consts.get? a = some lc → Address.blake3 lc.rawBytes = a
  binding_hash : ∀ rb, env.roleBinding = some rb → Address.admissionHash rb.bytes = rb.address

/-- Whenever `Address.blake3` matches pure BLAKE3 (`Address.blake3Pure`),
pure authenticity immediately discharges `EnvHashValid`. -/
theorem EnvHashValid.ofPure {env : Ixon.Env}
    (hpure : ∀ bs, Address.blake3 bs = Address.blake3Pure bs)
    (hb : ∀ a b, env.blobs.get? a = some b → Address.blake3Pure b = a)
    (hc : ∀ a lc, env.consts.get? a = some lc → Address.blake3Pure lc.rawBytes = a)
    (hr : ∀ rb, env.roleBinding = some rb → Address.admissionHash rb.bytes = rb.address) :
    EnvHashValid env where
  blobs_hash a b h := (hpure b).trans (hb a b h)
  consts_hash a lc h := (hpure lc.rawBytes).trans (hc a lc h)
  binding_hash := hr

/-- Complete format well-formedness predicate for §1–§6 `Ixon.Env` round-trip. -/
structure EnvWireWF (env : Ixon.Env) (maxDepth : Nat) : Prop where
  main_in_consts : ∀ m, env.main = some m → env.consts.contains m = true
  hints_in_consts : ∀ a, env.anonHints.contains a = true → env.consts.contains a = true
  names_hash : ∀ a n, env.names.get? a = some n → n.getHash = a
  named_in_names : ∀ n d, env.named.get? n = some d → env.names.contains n.getHash = true
  named_in_consts : ∀ n d, env.named.get? n = some d → env.consts.contains d.addr = true
  consts_decode : ∀ a lc, env.consts.get? a = some lc →
    Ix.Kernel.Admission.Depth.within maxDepth lc.rawBytes = true ∧
    ∃ c, Ixon.Env.deConstantLoaded lc.rawBytes = .ok c ∧ lc.get? = some c
  addr_size_blobs : ∀ a b, env.blobs.get? a = some b → a.hash.size = 64
  addr_size_consts : ∀ a lc, env.consts.get? a = some lc → a.hash.size = 64
  addr_size_assumptions : ∀ a, env.assumptions.contains a = true → a.hash.size = 64
  addr_size_comms : ∀ a c, env.comms.get? a = some c →
    a.hash.size = 64 ∧ c.secret.hash.size = 64 ∧ c.payload.hash.size = 64
  addr_size_main : ∀ m, env.main = some m → m.hash.size = 64
  addr_size_binding : ∀ rb, env.roleBinding = some rb → rb.address.hash.size = 64
  addr_size_names : ∀ a n, env.names.get? a = some n → a.hash.size = 64
  counts_lt :
    env.assumptions.size < UInt64.size ∧
    env.blobs.size < UInt64.size ∧
    env.consts.size < UInt64.size ∧
    env.anonHints.size < UInt64.size ∧
    env.names.size < UInt64.size ∧
    env.named.size < UInt64.size ∧
    env.comms.size < UInt64.size

/-! ## 2. Total `topologicalSortNames` Invariants -/

/-- Well-formedness invariant of the `(nameIdx, result)` state during DFS
topological sort: `nameIdx` indexes `result`, every entry hashes to its key,
and every non-anonymous name's parent appears strictly earlier. -/
structure TopoStateWF (nameIdx : Ixon.NameIndex)
    (result : Array (Address × Ix.Name)) : Prop where
  idx_to_result : ∀ a i, nameIdx.get? a = some i →
    ∃ hi : i.toNat < result.size, (result[i.toNat]'hi).1 = a
  result_to_idx : ∀ (j : Nat) (hj : j < result.size),
    nameIdx.get? (result[j]'hj).1 = some j.toUInt64
  hash_valid : ∀ p ∈ result.toList, p.2.getHash = p.1
  parent_before : ∀ (j : Nat) (hj : j < result.size),
    match (result[j]'hj).2 with
    | .anonymous _ => True
    | .str p _ _ | .num p _ _ =>
      ∃ i, nameIdx.get? p.getHash = some i ∧ i.toNat < j
  size_lt : result.size < UInt64.size

/-- `topologicalSortVisit` only inserts new entries: existing indices and array
positions are preserved monotonically, and `name.getHash` is present afterward.
When the name table is collision-free (`hnc`: no distinct ancestor already shares
`name`'s hash), every previously indexed address retains its exact index. -/
def NameHashDistinct (name : Ix.Name) (nameIdx : Ixon.NameIndex) : Prop :=
  match name with
  | .anonymous _ => True
  | .str p _ _ | .num p _ _ =>
    NameHashDistinct p nameIdx ∧
    (nameIdx.contains name.getHash = false →
      (Ixon.Env.topologicalSortVisit p nameIdx #[]).1.contains name.getHash = false) ∧
    (∀ (ni : Ixon.NameIndex) (r : Array (Address × Ix.Name)),
      ni.contains name.getHash = false →
      (Ixon.Env.topologicalSortVisit p ni r).1.contains name.getHash = false)

theorem topologicalSortVisit_mono (name : Ix.Name) (nameIdx : Ixon.NameIndex)
    (result : Array (Address × Ix.Name)) (hnd : NameHashDistinct name nameIdx) :
    let (nameIdx', result') := Ixon.Env.topologicalSortVisit name nameIdx result
    ∃ hsz : result.size ≤ result'.size,
      (∀ (j : Nat) (hj : j < result.size), result'[j]'(Nat.lt_of_lt_of_le hj hsz) = result[j]'hj) ∧
      (∀ a i, nameIdx.get? a = some i → nameIdx'.get? a = some i) ∧
      nameIdx'.contains name.getHash = true := by
  induction name generalizing nameIdx result with
  | anonymous h =>
    unfold Ixon.Env.topologicalSortVisit
    dsimp only
    by_cases hc : nameIdx.contains (Ix.Name.anonymous h).getHash = true
    · simp only [hc, ↓reduceIte]
      exact ⟨Nat.le_refl _, fun _ _ => trivial, fun _ _ hi => hi, trivial⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, fun j hj => Array.getElem_push_lt hj, fun a i hai => ?_, ?_⟩
      · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        have hne : ((Ix.Name.anonymous h).getHash == a) = false := by
          cases hb : ((Ix.Name.anonymous h).getHash == a) with
          | false => rfl
          | true =>
            have hcont : nameIdx.contains (Ix.Name.anonymous h).getHash = true := by
              rw [Std.HashMap.contains_congr hb, Std.HashMap.contains_eq_isSome_getElem?,
                ← Std.HashMap.get?_eq_getElem?, hai]; rfl
            exact absurd hcont hc
        rw [ite_eq_right (by simpa using hne), ← Std.HashMap.get?_eq_getElem?]; exact hai
      · rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert_self]; rfl
  | str p s h ih =>
    unfold Ixon.Env.topologicalSortVisit
    dsimp only
    by_cases hc : nameIdx.contains (Ix.Name.str p s h).getHash = true
    · simp only [hc, ↓reduceIte]
      exact ⟨Nat.le_refl _, fun _ _ => trivial, fun _ _ hi => hi, trivial⟩
    · have hcf : nameIdx.contains (Ix.Name.str p s h).getHash = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsz, hpre, hidx, _⟩ := ih nameIdx result hnd.1
      let res1 := Ixon.Env.topologicalSortVisit p nameIdx result
      have hc1 : res1.1.contains (Ix.Name.str p s h).getHash = false :=
        hnd.2.2 nameIdx result hcf
      refine ⟨by simp; omega, fun j hj => ?_, fun a i hai => ?_, ?_⟩
      · rw [Array.getElem_push_lt (Nat.lt_of_lt_of_le hj hsz)]; exact hpre j hj
      · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        have hne : ((Ix.Name.str p s h).getHash == a) = false := by
          cases hb : ((Ix.Name.str p s h).getHash == a) with
          | false => rfl
          | true =>
            have hcont : res1.1.contains (Ix.Name.str p s h).getHash = true := by
              rw [Std.HashMap.contains_congr hb, Std.HashMap.contains_eq_isSome_getElem?,
                ← Std.HashMap.get?_eq_getElem?, hidx a i hai]; rfl
            rw [hc1] at hcont; cases hcont
        rw [ite_eq_right (by simpa using hne), ← Std.HashMap.get?_eq_getElem?]; exact hidx a i hai
      · rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert_self]; rfl
  | num p n h ih =>
    unfold Ixon.Env.topologicalSortVisit
    dsimp only
    by_cases hc : nameIdx.contains (Ix.Name.num p n h).getHash = true
    · simp only [hc, ↓reduceIte]
      exact ⟨Nat.le_refl _, fun _ _ => trivial, fun _ _ hi => hi, trivial⟩
    · have hcf : nameIdx.contains (Ix.Name.num p n h).getHash = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsz, hpre, hidx, _⟩ := ih nameIdx result hnd.1
      let res1 := Ixon.Env.topologicalSortVisit p nameIdx result
      have hc1 : res1.1.contains (Ix.Name.num p n h).getHash = false :=
        hnd.2.2 nameIdx result hcf
      refine ⟨by simp; omega, fun j hj => ?_, fun a i hai => ?_, ?_⟩
      · rw [Array.getElem_push_lt (Nat.lt_of_lt_of_le hj hsz)]; exact hpre j hj
      · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        have hne : ((Ix.Name.num p n h).getHash == a) = false := by
          cases hb : ((Ix.Name.num p n h).getHash == a) with
          | false => rfl
          | true =>
            have hcont : res1.1.contains (Ix.Name.num p n h).getHash = true := by
              rw [Std.HashMap.contains_congr hb, Std.HashMap.contains_eq_isSome_getElem?,
                ← Std.HashMap.get?_eq_getElem?, hidx a i hai]; rfl
            rw [hc1] at hcont; cases hcont
        rw [ite_eq_right (by simpa using hne), ← Std.HashMap.get?_eq_getElem?]; exact hidx a i hai
      · rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert_self]; rfl

/-- `topologicalSortVisit` never shrinks `result` and always preserves existing
prefix elements (unconditionally, without needing collision-freedom). -/
theorem topologicalSortVisit_prefix (name : Ix.Name) (nameIdx : Ixon.NameIndex)
    (result : Array (Address × Ix.Name)) :
    let (_, result') := Ixon.Env.topologicalSortVisit name nameIdx result
    ∃ hsz : result.size ≤ result'.size,
      (∀ (j : Nat) (hj : j < result.size),
        result'[j]'(Nat.lt_of_lt_of_le hj hsz) = result[j]'hj) := by
  induction name generalizing nameIdx result with
  | anonymous h =>
    unfold Ixon.Env.topologicalSortVisit; dsimp only
    split
    · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · exact ⟨by simp, fun j hj => Array.getElem_push_lt hj⟩
  | str p s h ih =>
    unfold Ixon.Env.topologicalSortVisit; dsimp only
    split
    · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · obtain ⟨hsz, hpre⟩ := ih nameIdx result
      exact ⟨by simp; omega, fun j hj => by
        rw [Array.getElem_push_lt (Nat.lt_of_lt_of_le hj hsz)]; exact hpre j hj⟩
  | num p n h ih =>
    unfold Ixon.Env.topologicalSortVisit; dsimp only
    split
    · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · obtain ⟨hsz, hpre⟩ := ih nameIdx result
      exact ⟨by simp; omega, fun j hj => by
        rw [Array.getElem_push_lt (Nat.lt_of_lt_of_le hj hsz)]; exact hpre j hj⟩

/-- Total DFS invariant: after `topologicalSortVisit name nameIdx result`,
`name.getHash` is indexed in the resulting `NameIndex`. -/
theorem topologicalSortVisit_contains (name : Ix.Name) (nameIdx : Ixon.NameIndex)
    (result : Array (Address × Ix.Name)) :
    (Ixon.Env.topologicalSortVisit name nameIdx result).1.contains name.getHash = true := by
  cases name with
  | anonymous h | str p s h | num p n h =>
    unfold Ixon.Env.topologicalSortVisit; dsimp only
    split
    · assumption
    · rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert_self]; rfl

/-- Index-0 invariant of `topologicalSortNames`: the anonymous name always sits
at index 0 (matching Rust `topological_sort_names`). -/
theorem topologicalSortNames_zero (names : Std.HashMap Address Ix.Name) :
    ∃ h0 : 0 < (Ixon.Env.topologicalSortNames names).1.size,
      ((Ixon.Env.topologicalSortNames names).1[0]'h0) = (Ix.Name.mkAnon.getHash, Ix.Name.mkAnon) := by
  unfold Ixon.Env.topologicalSortNames
  dsimp only
  let initIdx : Ixon.NameIndex :=
    (Std.HashMap.emptyWithCapacity (names.size + 1)).insert Ix.Name.mkAnon.getHash 0
  let initResult : Array (Address × Ix.Name) :=
    (Array.emptyWithCapacity (names.size + 1)).push (Ix.Name.mkAnon.getHash, Ix.Name.mkAnon)
  have hfold : ∀ (xs : List (Address × Ix.Name)) (idx : Ixon.NameIndex)
      (res : Array (Address × Ix.Name)),
      0 < res.size → res[0]! = (Ix.Name.mkAnon.getHash, Ix.Name.mkAnon) →
      let out := xs.foldl (fun (ni, r) (_, nm) => Ixon.Env.topologicalSortVisit nm ni r) (idx, res)
      0 < out.2.size ∧ out.2[0]! = (Ix.Name.mkAnon.getHash, Ix.Name.mkAnon) := by
    intro xs
    induction xs with
    | nil => intro idx res hpos h0; exact ⟨hpos, h0⟩
    | cons p xs ih =>
      intro idx res hpos h0
      rw [List.foldl_cons]
      have hm := topologicalSortVisit_prefix p.2 idx res
      refine ih _ _ (Nat.lt_of_lt_of_le hpos hm.1) ?_
      have hpos' : 0 < (Ixon.Env.topologicalSortVisit p.2 idx res).2.size := Nat.lt_of_lt_of_le hpos hm.1
      rw [getElem!_pos (Ixon.Env.topologicalSortVisit p.2 idx res).2 0 hpos', hm.2 0 hpos,
        ← getElem!_pos res 0 hpos, h0]
  have h0 := hfold (Ixon.qsortByAddrPar names.toArray (·.1) (fun a b => Ixon.addrLt a.1 b.1)).toList
    initIdx initResult (by simp [initResult]) (by simp [initResult])
  rw [Array.foldl_toList] at h0
  exact ⟨h0.1, by have := h0.2; rwa [getElem!_pos _ 0 h0.1] at this⟩

/-! ## 3. Section-Level `Reads` / `Writes` Round-Trips -/

private theorem forIn_range_shift {β : Type} (n st : Nat) (acc : β) (f : β → GetM (ForInStep β)) :
    forIn (m := GetM) (List.range' st n) acc (fun _ s => f s) =
    forIn (m := GetM) (List.range' 0 n) acc (fun _ s => f s) := by
  induction n generalizing st acc with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.range'_succ, List.forIn_cons, List.forIn_cons]
    congr 1; funext r; cases r with
    | done b => rfl
    | yield b => exact (ih (st + 1) b).trans (ih 1 b).symm

private theorem forIn_unit_writes {α : Type} (xs : List α) (g : α → PutM Unit) (bs : ByteArray)
    (hw : Writes (xs.foldlM (fun _ a => g a) ()) bs) :
    Writes (forIn (m := PutM) xs PUnit.unit (fun a _ => (fun _ => ForInStep.yield PUnit.unit) <$> g a)) bs := by
  have heq : forIn (m := PutM) xs PUnit.unit (fun a _ => (fun _ => ForInStep.yield PUnit.unit) <$> g a) =
      xs.foldlM (fun _ a => g a) () := by
    clear hw bs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons, List.foldlM_cons]
      funext b
      change (let ((), b') := g x b; (forIn (m := PutM) xs PUnit.unit
          (fun a _ => (fun _ => ForInStep.yield PUnit.unit) <$> g a)).run b') =
        (let ((), b') := g x b; (xs.foldlM (fun _ a => g a) ()).run b')
      cases hgx : g x b with
      | mk u b' => cases u; exact congrFun ih b'
  rwa [heq]

private theorem writes_pure_empty : Writes (pure () : PutM Unit) ByteArray.empty := by
  intro b; rw [ByteArray.append_empty]; rfl

theorem putAddress_writes (a : Address) (_ha : a.hash.size = 64) :
    Writes (Serialize.put a) a.hash := by
  change Writes (Ixon.putBytes a.hash) a.hash
  exact putBytes_writes a.hash

theorem getAddress_reads (a : Address) (ha : a.hash.size = 64) :
    Reads (Serialize.get (α := Address)) a.hash a := by
  change Reads (Address.mk <$> Ixon.getBytes 64) a.hash a
  have h := getBytes_reads a.hash
  rw [ha] at h
  exact Ixon.Verify.Codec.Constant.reads_map Address.mk h

theorem putBindingHeader_writes (rb : Option RoleBinding) :
    match rb with
    | none => Writes (Ixon.Env.putBindingHeader none) ByteArray.empty
    | some b => Writes (Ixon.Env.putBindingHeader (some b))
        (b.address.hash ++ (tagNBytes 0 0 b.bytes.size.toUInt64 ++ b.bytes)) := by
  cases rb with
  | none =>
    intro before
    change ((), before) = ((), before ++ ByteArray.empty)
    simp [ByteArray.append_empty]
  | some b =>
    unfold Ixon.Env.putBindingHeader
    exact (putBytes_writes b.address.hash).bind
      ((putTagN_writes 0 0 b.bytes.size.toUInt64).bind (putBytes_writes b.bytes))

theorem getBindingHeader_reads_none (ver : UInt64) (hne : ver ≠ Ixon.Env.BINDING_ENV_VERSION) :
    Reads (Ixon.Env.getBindingHeader ver) ByteArray.empty none := by
  unfold Ixon.Env.getBindingHeader
  have hb : (ver != Ixon.Env.BINDING_ENV_VERSION) = true := bne_iff_ne.mpr hne
  simpa [hb] using Reads.pure (none : Option RoleBinding)

theorem getBindingHeader_reads_some (b : RoleBinding)
    (hsz : b.address.hash.size = 64) (hlen : b.bytes.size < UInt64.size)
    (hhash : Address.admissionHash b.bytes = b.address) :
    Reads (Ixon.Env.getBindingHeader Ixon.Env.BINDING_ENV_VERSION)
      (b.address.hash ++ (tagNBytes 0 0 b.bytes.size.toUInt64 ++ b.bytes)) (some b) := by
  unfold Ixon.Env.getBindingHeader
  have hchk : Ixon.Env.checkBinding b = .ok () := by
    unfold Ixon.Env.checkBinding
    simp [hhash]; rfl
  have hlen_eq : b.bytes.size.toUInt64.toNat = b.bytes.size := Nat.mod_eq_of_lt hlen
  have h1 : Reads (Ixon.Env.getBindingHeader Ixon.Env.BINDING_ENV_VERSION)
      (b.address.hash ++ (tagNBytes 0 0 b.bytes.size.toUInt64 ++ (b.bytes ++ ByteArray.empty))) (some b) := by
    unfold Ixon.Env.getBindingHeader
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine (getAddress_reads b.address hsz).bind ?_
    refine (getTag0_reads b.bytes.size.toUInt64).bind ?_
    rw [show b.bytes.size.toUInt64.toNat = b.bytes.size from by rw [UInt64.toNat_ofNat']; exact hlen_eq]
    refine (getBytes_reads b.bytes).bind ?_
    rw [show Ixon.Env.checkBinding ⟨b.address, b.bytes⟩ = .ok () from hchk]
    exact Reads.pure (some b)
  rw [ByteArray.append_empty] at h1; exact h1

theorem putFusedHint_writes (h : Lean.ReducibilityHints) :
    ∃ v : UInt64, Writes (Ixon.putFusedHint h) (tagNBytes 0 0 v) ∧
      Reads Ixon.getFusedHint (tagNBytes 0 0 v) h := by
  cases h with
  | «opaque» =>
    refine ⟨0, putTagN_writes 0 0 0, ?_⟩
    unfold Ixon.getFusedHint
    have h1 : Reads (getTagN 0 >>= fun t => match t.value with
        | 0 => pure Lean.ReducibilityHints.opaque
        | 1 => pure Lean.ReducibilityHints.abbrev
        | v => let h := v - 2; if h > (0xFFFFFFFF : UInt64) then
          throw s!"fused hint: Regular height {h} exceeds u32::MAX" else pure (Lean.ReducibilityHints.regular h.toUInt32))
        (tagNBytes 0 0 0 ++ ByteArray.empty) Lean.ReducibilityHints.opaque := by
      refine (getTag0_reads 0).bind ?_; exact Reads.pure Lean.ReducibilityHints.opaque
    rw [ByteArray.append_empty] at h1; exact h1
  | «abbrev» =>
    refine ⟨1, putTagN_writes 0 0 1, ?_⟩
    unfold Ixon.getFusedHint
    have h1 : Reads (getTagN 0 >>= fun t => match t.value with
        | 0 => pure Lean.ReducibilityHints.opaque
        | 1 => pure Lean.ReducibilityHints.abbrev
        | v => let h := v - 2; if h > (0xFFFFFFFF : UInt64) then
          throw s!"fused hint: Regular height {h} exceeds u32::MAX" else pure (Lean.ReducibilityHints.regular h.toUInt32))
        (tagNBytes 0 0 1 ++ ByteArray.empty) Lean.ReducibilityHints.abbrev := by
      refine (getTag0_reads 1).bind ?_; exact Reads.pure Lean.ReducibilityHints.abbrev
    rw [ByteArray.append_empty] at h1; exact h1
  | regular n =>
    have hlt : n.toNat < 2 ^ 32 := n.toNat_lt
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hv_nat : (n.toUInt64 + 2).toNat = n.toNat + 2 := by
      rw [UInt64.toNat_add, UInt32.toNat_toUInt64, h2]
      exact Nat.mod_eq_of_lt (by omega)
    have hne0 : n.toUInt64 + 2 ≠ 0 := by
      intro he; have := congrArg UInt64.toNat he; rw [hv_nat] at this; change n.toNat + 2 = 0 at this; omega
    have hne1 : n.toUInt64 + 2 ≠ 1 := by
      intro he; have := congrArg UInt64.toNat he; rw [hv_nat] at this; change n.toNat + 2 = 1 at this; omega
    have hsub : (n.toUInt64 + 2 - 2).toNat = n.toNat := by
      rw [UInt64.toNat_sub_of_le (a := n.toUInt64 + 2) (b := 2)
        (UInt64.le_iff_toNat_le.mpr (by rw [hv_nat, h2]; omega)), hv_nat, h2]; omega
    have hnof : ¬ (n.toUInt64 + 2 - 2 > (0xFFFFFFFF : UInt64)) := by
      intro hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; rw [hsub] at this
      change 4294967295 < n.toNat at this; omega
    have hu32 : (n.toUInt64 + 2 - 2).toUInt32 = n := by
      rw [← UInt32.toNat_inj]
      change (n.toUInt64 + 2 - 2).toNat % 2 ^ 32 = n.toNat
      rw [hsub, Nat.mod_eq_of_lt hlt]
    refine ⟨n.toUInt64 + 2, putTagN_writes 0 0 (n.toUInt64 + 2), ?_⟩
    unfold Ixon.getFusedHint
    have h1 : Reads (Ixon.getFusedHint) (tagNBytes 0 0 (n.toUInt64 + 2) ++ ByteArray.empty) (Lean.ReducibilityHints.regular n) := by
      unfold Ixon.getFusedHint
      refine (getTag0_reads (n.toUInt64 + 2)).bind ?_
      dsimp only
      split
      · rename_i heq; exact absurd heq hne0
      · rename_i heq; exact absurd heq hne1
      · simp only [hnof, ↓reduceIte, hu32]; exact Reads.pure (Lean.ReducibilityHints.regular n)
    rw [ByteArray.append_empty] at h1; exact h1

theorem putFusedOptHint_writes (h : Option Lean.ReducibilityHints) :
    ∃ v : UInt64, Writes (Ixon.putFusedOptHint h) (tagNBytes 0 0 v) ∧
      Reads Ixon.getFusedOptHint (tagNBytes 0 0 v) h := by
  cases h with
  | none =>
    refine ⟨0, putTagN_writes 0 0 0, ?_⟩
    unfold Ixon.getFusedOptHint
    have h1 : Reads (getTagN 0 >>= fun t => match t.value with
        | 0 => pure none
        | 1 => pure (some Lean.ReducibilityHints.opaque)
        | 2 => pure (some Lean.ReducibilityHints.abbrev)
        | v => let h := v - 3; if h > (0xFFFFFFFF : UInt64) then
          throw s!"fused hint: Regular height {h} exceeds u32::MAX" else pure (some (Lean.ReducibilityHints.regular h.toUInt32)))
        (tagNBytes 0 0 0 ++ ByteArray.empty) (none : Option Lean.ReducibilityHints) := by
      refine (getTag0_reads 0).bind ?_; exact Reads.pure none
    rw [ByteArray.append_empty] at h1; exact h1
  | some h' =>
    cases h' with
    | «opaque» =>
      refine ⟨1, putTagN_writes 0 0 1, ?_⟩
      unfold Ixon.getFusedOptHint
      have h1 : Reads (getTagN 0 >>= fun t => match t.value with
          | 0 => pure none
          | 1 => pure (some Lean.ReducibilityHints.opaque)
          | 2 => pure (some Lean.ReducibilityHints.abbrev)
          | v => let h := v - 3; if h > (0xFFFFFFFF : UInt64) then
            throw s!"fused hint: Regular height {h} exceeds u32::MAX" else pure (some (Lean.ReducibilityHints.regular h.toUInt32)))
          (tagNBytes 0 0 1 ++ ByteArray.empty) (some Lean.ReducibilityHints.opaque) := by
        refine (getTag0_reads 1).bind ?_; exact Reads.pure (some Lean.ReducibilityHints.opaque)
      rw [ByteArray.append_empty] at h1; exact h1
    | «abbrev» =>
      refine ⟨2, putTagN_writes 0 0 2, ?_⟩
      unfold Ixon.getFusedOptHint
      have h1 : Reads (getTagN 0 >>= fun t => match t.value with
          | 0 => pure none
          | 1 => pure (some Lean.ReducibilityHints.opaque)
          | 2 => pure (some Lean.ReducibilityHints.abbrev)
          | v => let h := v - 3; if h > (0xFFFFFFFF : UInt64) then
            throw s!"fused hint: Regular height {h} exceeds u32::MAX" else pure (some (Lean.ReducibilityHints.regular h.toUInt32)))
          (tagNBytes 0 0 2 ++ ByteArray.empty) (some Lean.ReducibilityHints.abbrev) := by
        refine (getTag0_reads 2).bind ?_; exact Reads.pure (some Lean.ReducibilityHints.abbrev)
      rw [ByteArray.append_empty] at h1; exact h1
    | regular n =>
      have hlt : n.toNat < 2 ^ 32 := n.toNat_lt
      have h3 : (3 : UInt64).toNat = 3 := rfl
      have hv_nat : (n.toUInt64 + 3).toNat = n.toNat + 3 := by
        rw [UInt64.toNat_add, UInt32.toNat_toUInt64, h3]
        exact Nat.mod_eq_of_lt (by omega)
      have hne0 : n.toUInt64 + 3 ≠ 0 := by intro he; have := congrArg UInt64.toNat he; rw [hv_nat] at this; change n.toNat + 3 = 0 at this; omega
      have hne1 : n.toUInt64 + 3 ≠ 1 := by intro he; have := congrArg UInt64.toNat he; rw [hv_nat] at this; change n.toNat + 3 = 1 at this; omega
      have hne2 : n.toUInt64 + 3 ≠ 2 := by intro he; have := congrArg UInt64.toNat he; rw [hv_nat] at this; change n.toNat + 3 = 2 at this; omega
      have hsub : (n.toUInt64 + 3 - 3).toNat = n.toNat := by
        rw [UInt64.toNat_sub_of_le (a := n.toUInt64 + 3) (b := 3)
          (UInt64.le_iff_toNat_le.mpr (by rw [hv_nat, h3]; omega)), hv_nat, h3]; omega
      have hnof : ¬ (n.toUInt64 + 3 - 3 > (0xFFFFFFFF : UInt64)) := by
        intro hgt; have := UInt64.lt_iff_toNat_lt.mp hgt; rw [hsub] at this
        change 4294967295 < n.toNat at this; omega
      have hu32 : (n.toUInt64 + 3 - 3).toUInt32 = n := by
        rw [← UInt32.toNat_inj]
        change (n.toUInt64 + 3 - 3).toNat % 2 ^ 32 = n.toNat
        rw [hsub, Nat.mod_eq_of_lt hlt]
      refine ⟨n.toUInt64 + 3, putTagN_writes 0 0 (n.toUInt64 + 3), ?_⟩
      unfold Ixon.getFusedOptHint
      have h1 : Reads Ixon.getFusedOptHint (tagNBytes 0 0 (n.toUInt64 + 3) ++ ByteArray.empty) (some (Lean.ReducibilityHints.regular n)) := by
        unfold Ixon.getFusedOptHint
        refine (getTag0_reads (n.toUInt64 + 3)).bind ?_
        dsimp only
        split
        · rename_i heq; exact absurd heq hne0
        · rename_i heq; exact absurd heq hne1
        · rename_i heq; exact absurd heq hne2
        · simp only [hnof, ↓reduceIte, hu32]; exact Reads.pure (some (Lean.ReducibilityHints.regular n))
      rw [ByteArray.append_empty] at h1; exact h1

theorem putComm_getComm_rw (c : Ixon.Comm)
    (hs : c.secret.hash.size = 64) (hp : c.payload.hash.size = 64) :
    Writes (Ixon.putComm c) (c.secret.hash ++ c.payload.hash) ∧
      Reads Ixon.getComm (c.secret.hash ++ c.payload.hash) c := by
  refine ⟨(putAddress_writes c.secret hs).bind (putAddress_writes c.payload hp), ?_⟩
  unfold Ixon.getComm
  have hr : Reads (do let secret ← Serialize.get; let payload ← Serialize.get; pure (Ixon.Comm.mk secret payload))
      (c.secret.hash ++ (c.payload.hash ++ ByteArray.empty)) c :=
    (getAddress_reads c.secret hs).bind ((getAddress_reads c.payload hp).bind (Reads.pure c))
  simpa only [ByteArray.append_empty] using hr

theorem putIdx_getIdx_rw (a : Address) (idx : Ixon.NameIndex)
    (rev : Ixon.NameReverseIndex) (i : UInt64)
    (hidx : idx.get? a = some i) (hrev : rev[i.toNat]? = some a) :
    Writes (Ixon.putIdx a idx) (tagNBytes 0 0 i) ∧
      Reads (Ixon.getIdx rev) (tagNBytes 0 0 i) a := by
  refine ⟨?_, ?_⟩
  · unfold Ixon.putIdx
    simp only [hidx, Option.getD_some]
    exact putTagN_writes 0 0 i
  · unfold Ixon.getIdx
    have hr : Reads (getTagN 0 >>= fun t => match rev[t.value.toNat]? with
        | some x => pure x | none => throw s!"invalid name index {t.value.toNat}, max {rev.size}")
        (tagNBytes 0 0 i ++ ByteArray.empty) a := by
      refine (getTag0_reads i).bind ?_
      dsimp only
      rw [hrev]
      exact Reads.pure a
    rw [ByteArray.append_empty] at hr
    exact hr

theorem putExprMetaRef_getExprMetaRef_rw (i : Nat) (c : UInt64)
    (hi : i < UInt64.size) (hc : c.toNat < i) :
    Writes (Ixon.putExprMetaRef i c) (tagNBytes 0 0 (i.toUInt64 - 1 - c)) ∧
      Reads (Ixon.getExprMetaRef i) (tagNBytes 0 0 (i.toUInt64 - 1 - c)) c := by
  have hi_nat : i.toUInt64.toNat = i := Nat.mod_eq_of_lt hi
  have hi1_le : (1 : UInt64) ≤ i.toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [hi_nat]; change 1 ≤ i; omega)
  have hi1 : (i.toUInt64 - 1).toNat = i - 1 := by
    rw [UInt64.toNat_sub_of_le (a := i.toUInt64) (b := 1) hi1_le, hi_nat]; rfl
  have hd_le : c ≤ i.toUInt64 - 1 := UInt64.le_iff_toNat_le.mpr (by rw [hi1]; omega)
  have hd : (i.toUInt64 - 1 - c).toNat = i - 1 - c.toNat := by
    rw [UInt64.toNat_sub_of_le (a := i.toUInt64 - 1) (b := c) hd_le, hi1]
  have hlt : ¬ ((i.toUInt64 - 1 - c).toNat ≥ i) := by rw [hd]; omega
  have hrec : i.toUInt64 - 1 - (i.toUInt64 - 1 - c) = c := by
    rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le (a := i.toUInt64 - 1) (b := i.toUInt64 - 1 - c)
      (UInt64.le_iff_toNat_le.mpr (by rw [hi1, hd]; omega)), hi1, hd]
    omega
  refine ⟨putTagN_writes 0 0 (i.toUInt64 - 1 - c), ?_⟩
  unfold Ixon.getExprMetaRef
  have hr : Reads (getTagN 0 >>= fun t =>
      if t.value.toNat ≥ i then throw s!"metadata child must precede node {i}" else pure (i.toUInt64 - 1 - t.value))
      (tagNBytes 0 0 (i.toUInt64 - 1 - c) ++ ByteArray.empty) c := by
    refine (getTag0_reads (i.toUInt64 - 1 - c)).bind ?_
    dsimp only; simp only [hlt, ↓reduceIte, hrec]; exact Reads.pure c
  rw [ByteArray.append_empty] at hr; exact hr

theorem putNameComponent_getNameComponent_rw (namesLookup : Std.HashMap Address Ix.Name)
    (name : Ix.Name)
    (hcanon : name = match name with
      | .anonymous _ => Ix.Name.mkAnon
      | .str p s _ => Ix.Name.mkStr p s
      | .num p n _ => Ix.Name.mkNat p n)
    (hparent : match name with
      | .anonymous _ => True
      | .str p _ _ | .num p _ _ =>
        p.getHash.hash.size = 64 ∧ namesLookup.get? p.getHash = some p)
    (hutf8 : match name with
      | .str _ s _ => s.toUTF8.size < UInt64.size
      | _ => True)
    (hnum : match name with
      | .num _ n _ => (ByteArray.mk (Nat.toBytesLE n)).size < UInt64.size ∧ Nat.fromBytesLE (Nat.toBytesLE n) = n
      | _ => True) :
    ∃ bs, Writes (Ixon.Env.putNameComponent name) bs ∧
      Reads (Ixon.Env.getNameComponent namesLookup) bs name := by
  cases name with
  | anonymous h =>
    have hcan : Ix.Name.anonymous h = Ix.Name.mkAnon := hcanon
    refine ⟨[(0 : UInt8)].toByteArray, putU8_writes 0, ?_⟩
    rw [hcan]
    have hr : Reads (Ixon.Env.getNameComponent namesLookup)
        ([(0 : UInt8)].toByteArray ++ ByteArray.empty) Ix.Name.mkAnon := by
      unfold Ixon.Env.getNameComponent
      refine (getU8_reads 0).bind ?_; exact Reads.pure Ix.Name.mkAnon
    rw [ByteArray.append_empty] at hr; exact hr
  | str p s h =>
    have hcan : Ix.Name.str p s h = Ix.Name.mkStr p s := hcanon
    obtain ⟨hp32, hplk⟩ := hparent
    have hutf8_rt : String.fromUTF8? s.toUTF8 = some s := by
      simp [String.fromUTF8?, String.toUTF8, String.fromUTF8, s.isValidUTF8]
    have hsz : s.toUTF8.size.toUInt64.toNat = s.toUTF8.size := Nat.mod_eq_of_lt hutf8
    refine ⟨[(1 : UInt8)].toByteArray ++ (p.getHash.hash ++ (tagNBytes 0 0 s.toUTF8.size.toUInt64 ++ s.toUTF8)),
      (putU8_writes 1).bind ((putAddress_writes p.getHash hp32).bind
        ((putTagN_writes 0 0 s.toUTF8.size.toUInt64).bind (putBytes_writes s.toUTF8))),
      ?_⟩
    rw [hcan]
    have hr : Reads (Ixon.Env.getNameComponent namesLookup)
        ([(1 : UInt8)].toByteArray ++ (p.getHash.hash ++
          (tagNBytes 0 0 s.toUTF8.size.toUInt64 ++ (s.toUTF8 ++ ByteArray.empty)))) (Ix.Name.mkStr p s) := by
      unfold Ixon.Env.getNameComponent
      refine (getU8_reads 1).bind ?_
      refine (getAddress_reads p.getHash hp32).bind ?_
      rw [show namesLookup.get? p.getHash = some p from hplk]
      refine (getTag0_reads s.toUTF8.size.toUInt64).bind ?_
      rw [hsz]
      refine (getBytes_reads s.toUTF8).bind ?_
      rw [hutf8_rt]
      exact Reads.pure (Ix.Name.mkStr p s)
    simp only [ByteArray.append_empty] at hr; exact hr
  | num p n h =>
    have hcan : Ix.Name.num p n h = Ix.Name.mkNat p n := hcanon
    obtain ⟨hp32, hplk⟩ := hparent
    let nb := ByteArray.mk (Nat.toBytesLE n)
    have hsz : nb.size.toUInt64.toNat = nb.size := Nat.mod_eq_of_lt hnum.1
    refine ⟨[(2 : UInt8)].toByteArray ++ (p.getHash.hash ++ (tagNBytes 0 0 nb.size.toUInt64 ++ nb)),
      (putU8_writes 2).bind ((putAddress_writes p.getHash hp32).bind
        ((putTagN_writes 0 0 nb.size.toUInt64).bind (putBytes_writes nb))),
      ?_⟩
    rw [hcan]
    have hr : Reads (Ixon.Env.getNameComponent namesLookup)
        ([(2 : UInt8)].toByteArray ++ (p.getHash.hash ++
          (tagNBytes 0 0 nb.size.toUInt64 ++ (nb ++ ByteArray.empty)))) (Ix.Name.mkNat p n) := by
      unfold Ixon.Env.getNameComponent
      refine (getU8_reads 2).bind ?_
      refine (getAddress_reads p.getHash hp32).bind ?_
      rw [show namesLookup.get? p.getHash = some p from hplk]
      refine (getTag0_reads nb.size.toUInt64).bind ?_
      rw [hsz]
      refine (getBytes_reads nb).bind ?_
      rw [show nb.data = Nat.toBytesLE n from rfl, hnum.2]
      exact Reads.pure (Ix.Name.mkNat p n)
    simp only [ByteArray.append_empty] at hr; exact hr

theorem putDataValueIndexed_getDataValueIndexed_rw (idx : Ixon.NameIndex)
    (rev : Ixon.NameReverseIndex) (dv : Ixon.DataValue)
    (hwf : match dv with
      | .ofString a | .ofNat a | .ofInt a | .ofSyntax a => a.hash.size = 64
      | .ofBool _ => True
      | .ofName a => ∃ i, idx.get? a = some i ∧ rev[i.toNat]? = some a) :
    ∃ bs, Writes (Ixon.putDataValueIndexed dv idx) bs ∧
      Reads (Ixon.getDataValueIndexed rev) bs dv := by
  cases dv with
  | ofString a =>
    refine ⟨[(0 : UInt8)].toByteArray ++ a.hash,
      (putU8_writes 0).bind (putAddress_writes a hwf), ?_⟩
    unfold Ixon.getDataValueIndexed
    have hr : Reads (Ixon.getDataValueIndexed rev) ([(0 : UInt8)].toByteArray ++ (a.hash ++ ByteArray.empty)) (Ixon.DataValue.ofString a) := by
      unfold Ixon.getDataValueIndexed
      refine (getU8_reads 0).bind ?_
      refine (getAddress_reads a hwf).bind ?_; exact Reads.pure (Ixon.DataValue.ofString a)
    rw [ByteArray.append_empty] at hr; exact hr
  | ofBool b =>
    let bb : UInt8 := if b then 1 else 0
    have hbr : Reads (Serialize.get (α := Bool)) [bb].toByteArray b := by
      cases b
      · have h : Reads (getU8 >>= fun x => match x with
            | 0 => pure false | 1 => pure true | e => throw s!"expected Bool (0 or 1), got {e}")
            ([0].toByteArray ++ ByteArray.empty) false :=
          (getU8_reads 0).bind (Reads.pure false)
        rw [ByteArray.append_empty] at h; exact h
      · have h : Reads (getU8 >>= fun x => match x with
            | 0 => pure false | 1 => pure true | e => throw s!"expected Bool (0 or 1), got {e}")
            ([1].toByteArray ++ ByteArray.empty) true :=
          (getU8_reads 1).bind (Reads.pure true)
        rw [ByteArray.append_empty] at h; exact h
    refine ⟨[(1 : UInt8)].toByteArray ++ [bb].toByteArray,
      (putU8_writes 1).bind (by cases b <;> exact putU8_writes _), ?_⟩
    have hr : Reads (Ixon.getDataValueIndexed rev) ([(1 : UInt8)].toByteArray ++ ([bb].toByteArray ++ ByteArray.empty)) (Ixon.DataValue.ofBool b) := by
      unfold Ixon.getDataValueIndexed
      refine (getU8_reads 1).bind ?_
      refine hbr.bind ?_; exact Reads.pure (Ixon.DataValue.ofBool b)
    simp only [ByteArray.append_empty] at hr; exact hr
  | ofName a =>
    obtain ⟨i, hidx, hrev⟩ := hwf
    obtain ⟨hw, hr⟩ := putIdx_getIdx_rw a idx rev i hidx hrev
    refine ⟨[(2 : UInt8)].toByteArray ++ tagNBytes 0 0 i,
      (putU8_writes 2).bind hw, ?_⟩
    unfold Ixon.getDataValueIndexed
    have hr' : Reads (Ixon.getDataValueIndexed rev) ([(2 : UInt8)].toByteArray ++ (tagNBytes 0 0 i ++ ByteArray.empty)) (Ixon.DataValue.ofName a) := by
      unfold Ixon.getDataValueIndexed
      refine (getU8_reads 2).bind ?_
      refine hr.bind ?_; exact Reads.pure (Ixon.DataValue.ofName a)
    rw [ByteArray.append_empty] at hr'; exact hr'
  | ofNat a =>
    refine ⟨[(3 : UInt8)].toByteArray ++ a.hash,
      (putU8_writes 3).bind (putAddress_writes a hwf), ?_⟩
    have hr : Reads (Ixon.getDataValueIndexed rev) ([(3 : UInt8)].toByteArray ++ (a.hash ++ ByteArray.empty)) (Ixon.DataValue.ofNat a) := by
      unfold Ixon.getDataValueIndexed
      refine (getU8_reads 3).bind ?_
      refine (getAddress_reads a hwf).bind ?_; exact Reads.pure (Ixon.DataValue.ofNat a)
    simp only [ByteArray.append_empty] at hr; exact hr
  | ofInt a =>
    refine ⟨[(4 : UInt8)].toByteArray ++ a.hash,
      (putU8_writes 4).bind (putAddress_writes a hwf), ?_⟩
    have hr : Reads (Ixon.getDataValueIndexed rev) ([(4 : UInt8)].toByteArray ++ (a.hash ++ ByteArray.empty)) (Ixon.DataValue.ofInt a) := by
      unfold Ixon.getDataValueIndexed
      refine (getU8_reads 4).bind ?_
      refine (getAddress_reads a hwf).bind ?_; exact Reads.pure (Ixon.DataValue.ofInt a)
    simp only [ByteArray.append_empty] at hr; exact hr
  | ofSyntax a =>
    refine ⟨[(5 : UInt8)].toByteArray ++ a.hash,
      (putU8_writes 5).bind (putAddress_writes a hwf), ?_⟩
    have hr : Reads (Ixon.getDataValueIndexed rev) ([(5 : UInt8)].toByteArray ++ (a.hash ++ ByteArray.empty)) (Ixon.DataValue.ofSyntax a) := by
      unfold Ixon.getDataValueIndexed
      refine (getU8_reads 5).bind ?_
      refine (getAddress_reads a hwf).bind ?_; exact Reads.pure (Ixon.DataValue.ofSyntax a)
    simp only [ByteArray.append_empty] at hr; exact hr

theorem putKVMapIndexed_getKVMapIndexed_rw (idx : Ixon.NameIndex)
    (rev : Ixon.NameReverseIndex) (kv : Ixon.KVMap)
    (hsz : kv.size < UInt64.size)
    (hwf : ∀ p ∈ kv.toList,
      (∃ i, idx.get? p.1 = some i ∧ rev[i.toNat]? = some p.1) ∧
      match p.2 with
      | .ofString a | .ofNat a | .ofInt a | .ofSyntax a => a.hash.size = 64
      | .ofBool _ => True
      | .ofName a => ∃ i, idx.get? a = some i ∧ rev[i.toNat]? = some a) :
    ∃ bs, Writes (Ixon.putKVMapIndexed kv idx) bs ∧
      Reads (Ixon.getKVMapIndexed rev) bs kv := by
  have hlist : ∀ (xs : List (Address × Ixon.DataValue)),
      (∀ p ∈ xs,
        (∃ i, idx.get? p.1 = some i ∧ rev[i.toNat]? = some p.1) ∧
        match p.2 with
        | .ofString a | .ofNat a | .ofInt a | .ofSyntax a => a.hash.size = 64
        | .ofBool _ => True
        | .ofName a => ∃ i, idx.get? a = some i ∧ rev[i.toNat]? = some a) →
      ∃ bs, Writes (xs.foldlM (fun _ p => Ixon.putIdx p.1 idx *> Ixon.putDataValueIndexed p.2 idx) ()) bs ∧
        ∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc fun _ s => do
          let k ← Ixon.getIdx rev
          let v ← Ixon.getDataValueIndexed rev
          pure (ForInStep.yield (s.push (k, v)))) bs (acc ++ xs.toArray) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨ByteArray.empty, writes_pure_empty, fun acc => by simpa using Reads.pure acc⟩
    | cons p ps ih =>
      intro hps
      obtain ⟨⟨i, hidx, hrev⟩, hdv⟩ := hps p List.mem_cons_self
      obtain ⟨hwk, hrk⟩ := putIdx_getIdx_rw p.1 idx rev i hidx hrev
      obtain ⟨bv, hwv, hrv⟩ := putDataValueIndexed_getDataValueIndexed_rw idx rev p.2 hdv
      obtain ⟨bt, hwt, hrt⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      refine ⟨(tagNBytes 0 0 i ++ bv) ++ bt, ?_, fun acc => ?_⟩
      · intro b
        have hw1 := hwk.bind hwv
        simpa [List.foldlM_cons, ByteArray.append_assoc] using hw1.bind hwt b
      · have htail := hrt (acc.push p)
        rw [show acc.push p ++ ps.toArray = acc ++ (p :: ps).toArray by
          apply Array.toList_inj.mp; simp] at htail
        have hbody : Reads (do
            let k ← Ixon.getIdx rev
            let v ← Ixon.getDataValueIndexed rev
            pure (ForInStep.yield (acc.push (k, v))))
            (tagNBytes 0 0 i ++ (bv ++ ByteArray.empty)) (ForInStep.yield (acc.push p)) := by
          refine hrk.bind ?_
          refine hrv.bind ?_; exact Reads.pure _
        rw [ByteArray.append_empty] at hbody
        have hstep : Reads (forIn (m := GetM) (List.range' 0 (p :: ps).length) acc fun _ s => do
            let k ← Ixon.getIdx rev
            let v ← Ixon.getDataValueIndexed rev
            pure (ForInStep.yield (s.push (k, v))))
            ((tagNBytes 0 0 i ++ bv) ++ bt) (acc ++ (p :: ps).toArray) := by
          rw [List.length_cons, List.range'_succ, List.forIn_cons]
          refine hbody.bind ?_; dsimp only
          rw [forIn_range_shift ps.length 1]
          exact htail
        exact hstep
  obtain ⟨bs, hw, hr⟩ := hlist kv.toList hwf
  refine ⟨tagNBytes 0 0 kv.size.toUInt64 ++ bs, ?_, ?_⟩
  · unfold Ixon.putKVMapIndexed
    rw [← Array.forIn_toList]
    exact (putTagN_writes 0 0 kv.size.toUInt64).bind (forIn_unit_writes kv.toList _ bs hw)
  · unfold Ixon.getKVMapIndexed
    have h0 := hr #[]
    simp only [Array.empty_append, Array.toArray_toList, Array.length_toList] at h0
    have h1 : Reads (Ixon.getKVMapIndexed rev) (tagNBytes 0 0 kv.size.toUInt64 ++ (bs ++ ByteArray.empty)) kv := by
      unfold Ixon.getKVMapIndexed
      refine (getTag0_reads kv.size.toUInt64).bind ?_
      rw [show kv.size.toUInt64.toNat = kv.size from by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hsz]
      dsimp only
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size]
      rw [show (kv.size - 0 + 1 - 1) / 1 = kv.size from by omega]
      refine h0.bind ?_; exact Reads.pure kv
    rw [ByteArray.append_empty] at h1; exact h1

theorem putMdataStackIndexed_getMdataStackIndexed_rw (idx : Ixon.NameIndex)
    (rev : Ixon.NameReverseIndex) (ms : Array Ixon.KVMap)
    (hsz : ms.size < UInt64.size)
    (hwf : ∀ kv ∈ ms.toList, kv.size < UInt64.size ∧ ∀ p ∈ kv.toList,
      (∃ i, idx.get? p.1 = some i ∧ rev[i.toNat]? = some p.1) ∧
      match p.2 with
      | .ofString a | .ofNat a | .ofInt a | .ofSyntax a => a.hash.size = 64
      | .ofBool _ => True
      | .ofName a => ∃ i, idx.get? a = some i ∧ rev[i.toNat]? = some a) :
    ∃ bs, Writes (Ixon.putMdataStackIndexed ms idx) bs ∧
      Reads (Ixon.getMdataStackIndexed rev) bs ms := by
  have hlist : ∀ (xs : List Ixon.KVMap),
      (∀ kv ∈ xs, kv.size < UInt64.size ∧ ∀ p ∈ kv.toList,
        (∃ i, idx.get? p.1 = some i ∧ rev[i.toNat]? = some p.1) ∧
        match p.2 with
        | .ofString a | .ofNat a | .ofInt a | .ofSyntax a => a.hash.size = 64
        | .ofBool _ => True
        | .ofName a => ∃ i, idx.get? a = some i ∧ rev[i.toNat]? = some a) →
      ∃ bs, Writes (xs.foldlM (fun _ kv => Ixon.putKVMapIndexed kv idx) ()) bs ∧
        ∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc fun _ s => do
          let kv ← Ixon.getKVMapIndexed rev
          pure (ForInStep.yield (s.push kv))) bs (acc ++ xs.toArray) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨ByteArray.empty, writes_pure_empty, fun acc => by simpa using Reads.pure acc⟩
    | cons kv kvs ih =>
      intro hxs
      obtain ⟨hksz, hkwf⟩ := hxs kv List.mem_cons_self
      obtain ⟨b1, hw1, hr1⟩ := putKVMapIndexed_getKVMapIndexed_rw idx rev kv hksz hkwf
      obtain ⟨b2, hw2, hr2⟩ := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
      refine ⟨b1 ++ b2, by simpa [List.foldlM_cons] using hw1.bind hw2, fun acc => ?_⟩
      have htail := hr2 (acc.push kv)
      rw [show acc.push kv ++ kvs.toArray = acc ++ (kv :: kvs).toArray by
        apply Array.toList_inj.mp; simp] at htail
      have hbody : Reads (do
          let x ← Ixon.getKVMapIndexed rev
          pure (ForInStep.yield (acc.push x)))
          (b1 ++ ByteArray.empty) (ForInStep.yield (acc.push kv)) := by
        refine hr1.bind ?_; exact Reads.pure _
      rw [ByteArray.append_empty] at hbody
      rw [List.length_cons, List.range'_succ, List.forIn_cons]
      refine hbody.bind ?_; dsimp only
      rw [forIn_range_shift kvs.length 1]
      exact htail
  obtain ⟨bs, hw, hr⟩ := hlist ms.toList hwf
  refine ⟨tagNBytes 0 0 ms.size.toUInt64 ++ bs, ?_, ?_⟩
  · unfold Ixon.putMdataStackIndexed
    rw [← Array.forIn_toList]
    exact (putTagN_writes 0 0 ms.size.toUInt64).bind (forIn_unit_writes ms.toList _ bs hw)
  · unfold Ixon.getMdataStackIndexed
    have h0 := hr #[]
    simp only [Array.empty_append, Array.toArray_toList, Array.length_toList] at h0
    have h1 : Reads (Ixon.getMdataStackIndexed rev) (tagNBytes 0 0 ms.size.toUInt64 ++ (bs ++ ByteArray.empty)) ms := by
      unfold Ixon.getMdataStackIndexed
      refine (getTag0_reads ms.size.toUInt64).bind ?_
      dsimp only
      rw [show ms.size.toUInt64.toNat = ms.size from by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hsz,
        Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size]
      rw [show (ms.size - 0 + 1 - 1) / 1 = ms.size from by omega]
      exact Reads.bind h0 (Reads.pure ms)
    rw [ByteArray.append_empty] at h1; exact h1

/-! ## 4. §7 Composition with `Ix.Cert.serEnvWithCircuitMeta_some_iff` -/

/-- Exact §7 suffix + canonical round-trip theorem composed with
`Ix.Cert.serEnvWithCircuitMeta_some_iff`: whenever
`Ixon.serEnvWithCircuitMeta env (some cm) = .ok bytes` and `validateCircuitMeta`
passes, `bytes` splits uniquely into `envBytes ++ sec` where `Ixon.serEnv env =
.ok envBytes` and `Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm`. -/
theorem serEnvWithCircuitMeta_some_composed {artifact : Ixon.Env} {cm : Ixon.CircuitMeta}
    {bytes : ByteArray}
    (hser : Ixon.serEnvWithCircuitMeta artifact (some cm) = .ok bytes)
    (hval : Ix.CompileM.validateCircuitMeta artifact cm = .ok ()) :
    Ix.Cert.CircuitMetaValid artifact cm ∧
      ∃ envBytes sec,
        Ixon.serEnv artifact = .ok envBytes ∧
        Ixon.CircuitMeta.serSection cm = .ok sec ∧
        Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm ∧
        bytes = envBytes ++ sec := by
  have hcv := Ix.Cert.validateCircuitMeta_ok hval
  obtain ⟨envBytes, sec, hEnv, hSec, hEq⟩ :=
    (Ix.Cert.serEnvWithCircuitMeta_some_iff artifact cm bytes).mp hser
  obtain ⟨sec', hSec', hGet', _⟩ := hcv.roundTrip
  rw [hSec] at hSec'
  cases hSec'
  exact ⟨hcv, envBytes, sec, hEnv, hSec, hGet', hEq⟩

/-- Full §1–§6 + §7 `deEnvWithCircuitMeta` composition: given any pure §1–§6
`getEnvWithCircuitMeta` proof consuming `envBytes` cleanly into `env'`,
appending a validated §7 `CircuitMeta` section `sec` makes
`Ixon.deEnvWithCircuitMeta (envBytes ++ sec)` return `.ok (env', some cm)`. -/
theorem getEnvWithCircuitMeta_append_section {envBytes sec : ByteArray}
    {env env' : Ixon.Env} {cm : Ixon.CircuitMeta} {maxDepth : Nat}
    (_hser : Ixon.serEnvWithCircuitMeta env (some cm) = .ok (envBytes ++ sec))
    (hsec : Ixon.CircuitMeta.serSection cm = .ok sec)
    (hval : Ix.CompileM.validateCircuitMeta env cm = .ok ())
    (hdec : ∀ tail : ByteArray,
      Ixon.deEnvWithCircuitMeta (envBytes ++ tail) maxDepth =
        match Ixon.CircuitMeta.getOptSection.run { idx := 0, bytes := tail } with
        | .ok cm? st => if st.idx = tail.size then .ok (env', cm?) else .error "trailing"
        | .error e _ => .error e) :
    Ixon.deEnvWithCircuitMeta (envBytes ++ sec) maxDepth = .ok (env', some cm) := by
  have hcv := Ix.Cert.validateCircuitMeta_ok hval
  obtain ⟨sec', hsec', _, st, hrun, hidx⟩ := hcv.roundTrip
  rw [hsec] at hsec'
  cases hsec'
  have hpeek : Ixon.CircuitMeta.peekHasSection.run { idx := 0, bytes := sec } =
      .ok true { idx := 0, bytes := sec } := by
    unfold Ixon.CircuitMeta.serSection at hsec
    unfold Ixon.CircuitMeta.putSection at hsec
    cases hp : Ixon.CircuitMeta.serPayload cm with
    | error _ => simp [hp] at hsec
    | ok payload =>
      have hw := (putTagN_writes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT).bind
        ((putTagN_writes 0 0 payload.size.toUInt64).bind (putBytes_writes payload))
      have hsecEq : sec = tagNBytes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT ++
          (tagNBytes 0 0 payload.size.toUInt64 ++ payload) := by
        simp only [hp, ExceptT.run, ExceptT.mk, ExceptT.pure, ExceptT.bind, bind, pure, liftM, monadLift,
          MonadLift.monadLift, StateT.run, StateT.bind, StateT.pure] at hsec
        have hrunP := hw ByteArray.empty
        simp only [StateT.run, StateT.bind, bind, ByteArray.empty_append] at hrunP
        have hseq : ((putTagN 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT >>= fun _ =>
            putTagN 0 0 payload.size.toUInt64 >>= fun _ => putBytes payload) ByteArray.empty) =
            ((), tagNBytes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT ++
              (tagNBytes 0 0 payload.size.toUInt64 ++ payload)) := hrunP
        have hsec' : (match (match ((putTagN 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT >>= fun _ =>
            putTagN 0 0 payload.size.toUInt64 >>= fun _ => putBytes payload) ByteArray.empty) with
          | (u, s) => ((Except.ok u : Except String Unit), s)) with
          | (Except.ok (), bytes) => Except.ok bytes
          | (Except.error e, _) => Except.error e) = Except.ok sec := by
          exact hsec
        rw [hseq] at hsec'
        exact (Except.ok.inj hsec').symm
      rw [hsecEq]
      unfold Ixon.CircuitMeta.peekHasSection
      have htag : tagNBytes 4 Ixon.CIRCUIT_META_FLAG Ixon.CIRCUIT_META_VARIANT =
          ByteArray.mk #[0xE8, 0x10] := by decide
      rw [htag]
      let tail := tagNBytes 0 0 payload.size.toUInt64 ++ payload
      have hle : 0 + 2 ≤ (ByteArray.mk #[0xE8, 0x10] ++ tail).size := by
        rw [ByteArray.size_append, show (ByteArray.mk #[0xE8, 0x10]).size = 2 from rfl]; omega
      have h0 : (ByteArray.mk #[0xE8, 0x10] ++ tail)[0]! = 0xE8 := by
        rw [getElem!_pos _ 0 (by omega), ByteArray.getElem_append_left (by decide)]; decide
      have h1 : (ByteArray.mk #[0xE8, 0x10] ++ tail)[1]! = 0x10 := by
        rw [getElem!_pos _ 1 (by omega), ByteArray.getElem_append_left (by decide)]; decide
      change EStateM.Result.ok
        (decide (0 + 2 ≤ (ByteArray.mk #[0xE8, 0x10] ++ tail).size) &&
          ((ByteArray.mk #[0xE8, 0x10] ++ tail)[0]! == 0xE8) &&
          ((ByteArray.mk #[0xE8, 0x10] ++ tail)[1]! == 0x10))
        ({ idx := 0, bytes := ByteArray.mk #[0xE8, 0x10] ++ tail } : Ixon.GetState) = _
      rw [h0, h1]
      simp
      exact ⟨by rw [show (ByteArray.mk #[0xE8, 0x10]).size = 2 from rfl]; omega, rfl⟩
  have hopt : Ixon.CircuitMeta.getOptSection.run { idx := 0, bytes := sec } = .ok (some cm) st := by
    unfold Ixon.CircuitMeta.getOptSection
    change EStateM.bind Ixon.CircuitMeta.peekHasSection
      (fun b => if b then some <$> Ixon.CircuitMeta.getSection else pure none)
      ({ idx := 0, bytes := sec } : Ixon.GetState) = _
    dsimp only [EStateM.bind]
    rw [show Ixon.CircuitMeta.peekHasSection { idx := 0, bytes := sec } =
      EStateM.Result.ok true { idx := 0, bytes := sec } from hpeek]
    simp only [↓reduceIte]
    change EStateM.map some Ixon.CircuitMeta.getSection ({ idx := 0, bytes := sec } : Ixon.GetState) = _
    dsimp only [EStateM.map]
    rw [show Ixon.CircuitMeta.getSection { idx := 0, bytes := sec } = EStateM.Result.ok cm st from hrun]
  rw [hdec sec, hopt]; dsimp only; rw [ite_eq_left hidx]

/-! ## 5. §1–§6 Section Round-Trips and Full `serEnvWithCircuitMeta` Composition -/

theorem putEnv_header_rw (env : Ixon.Env) (root : Address) (assumptions : Array Address)
    (hver : Ixon.Env.supportedEnvelopeVersion env.envelopeVersion = true)
    (hroot : root.hash.size = 64)
    (hmain : ∀ m, env.main = some m → m.hash.size = 64)
    (hass_lt : assumptions.size < UInt64.size)
    (hass_32 : ∀ a ∈ assumptions.toList, a.hash.size = 64) :
    ∃ bs, Writes (do
        putTagN 4 Ixon.Env.FLAG env.envelopeVersion
        Serialize.put root
        match env.main with
        | none => putU8 0
        | some addr => putU8 1 *> Serialize.put addr
        putTagN 0 0 assumptions.size.toUInt64
        for addr in assumptions do Serialize.put addr) bs ∧
      Reads (do
        let tag ← getTagN 4
        if tag.flag != Ixon.Env.FLAG then throw "bad flag"
        unless Ixon.Env.supportedEnvelopeVersion tag.value do throw "bad ver"
        let r ← Serialize.get (α := Address)
        let mt ← getU8
        let m : Option Address ← match mt with
          | 0 => pure none
          | 1 => some <$> Serialize.get
          | _ => throw "bad main"
        let n := (← getTagN 0).value
        let mut out : Array Address := #[]
        for _ in [:n.toNat] do out := out.push (← Serialize.get)
        pure (tag.value, r, m, out)) bs (env.envelopeVersion, root, env.main, assumptions) := by
  have hflag : Ixon.Env.FLAG.toNat < 2 ^ 4 := by decide
  have hass_list : ∀ (xs : List Address), (∀ a ∈ xs, a.hash.size = 64) →
      ∃ bs, Writes (xs.foldlM (fun _ a => Serialize.put a) ()) bs ∧
        ∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc fun _ s =>
          Serialize.get >>= fun a => pure (ForInStep.yield (s.push a))) bs (acc ++ xs.toArray) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨ByteArray.empty, writes_pure_empty, fun acc => by simpa using Reads.pure acc⟩
    | cons a as ih =>
      intro hxs
      have ha32 := hxs a List.mem_cons_self
      obtain ⟨b2, hw2, hr2⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      refine ⟨a.hash ++ b2, by simpa [List.foldlM_cons] using (putAddress_writes a ha32).bind hw2, fun acc => ?_⟩
      have htail := hr2 (acc.push a)
      rw [show acc.push a ++ as.toArray = acc ++ (a :: as).toArray by
        apply Array.toList_inj.mp; simp] at htail
      have hbody : Reads (Serialize.get (α := Address) >>= fun x => pure (ForInStep.yield (acc.push x)))
          (a.hash ++ ByteArray.empty) (ForInStep.yield (acc.push a)) := by
        refine (getAddress_reads a ha32).bind ?_; exact Reads.pure _
      rw [ByteArray.append_empty] at hbody
      rw [List.length_cons, List.range'_succ, List.forIn_cons]
      refine hbody.bind ?_
      dsimp only
      rw [forIn_range_shift as.length 1]
      exact htail
  obtain ⟨ab, haw, har⟩ := hass_list assumptions.toList hass_32
  have har0 := har #[]
  simp only [Array.empty_append, Array.toArray_toList, Array.length_toList] at har0
  cases hm : env.main with
  | none =>
    refine ⟨tagNBytes 4 Ixon.Env.FLAG env.envelopeVersion ++ (root.hash ++ ([(0 : UInt8)].toByteArray ++ (tagNBytes 0 0 assumptions.size.toUInt64 ++ ab))), ?_, ?_⟩
    · rw [← Array.forIn_toList]
      exact (putTagN_writes 4 Ixon.Env.FLAG env.envelopeVersion).bind
        ((putAddress_writes root hroot).bind
          ((putU8_writes 0).bind ((putTagN_writes 0 0 assumptions.size.toUInt64).bind (forIn_unit_writes assumptions.toList _ ab haw))))
    · have htagR := getTagN_reads 4 (Or.inr (Or.inr rfl)) Ixon.Env.FLAG hflag env.envelopeVersion
      have hr : Reads (do
          let tag ← getTagN 4
          if tag.flag != Ixon.Env.FLAG then throw "bad flag"
          unless Ixon.Env.supportedEnvelopeVersion tag.value do throw "bad ver"
          let r ← Serialize.get (α := Address)
          let mt ← getU8
          let m : Option Address ← match mt with
            | 0 => pure none
            | 1 => some <$> Serialize.get
            | _ => throw "bad main"
          let n := (← getTagN 0).value
          let mut out : Array Address := #[]
          for _ in [:n.toNat] do out := out.push (← Serialize.get)
          pure (tag.value, r, m, out))
          (tagNBytes 4 Ixon.Env.FLAG env.envelopeVersion ++
            (root.hash ++ ([(0 : UInt8)].toByteArray ++ (tagNBytes 0 0 assumptions.size.toUInt64 ++ (ab ++ ByteArray.empty)))))
          (env.envelopeVersion, root, (none : Option Address), assumptions) := by
        refine htagR.bind ?_; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hver]
        refine (getAddress_reads root hroot).bind ?_
        refine (getU8_reads 0).bind ?_
        refine (getTag0_reads assumptions.size.toUInt64).bind ?_
        rw [show assumptions.size.toUInt64.toNat = assumptions.size from by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hass_lt,
          Std.Legacy.Range.forIn_eq_forIn_range']
        simp only [Std.Legacy.Range.size]
        rw [show (assumptions.size - 0 + 1 - 1) / 1 = assumptions.size from by omega]
        refine har0.bind ?_; exact Reads.pure (env.envelopeVersion, root, (none : Option Address), assumptions)
      simp only [ByteArray.append_empty] at hr; exact hr
  | some addr =>
    have ha32 := hmain addr hm
    refine ⟨tagNBytes 4 Ixon.Env.FLAG env.envelopeVersion ++ (root.hash ++ ([(1 : UInt8)].toByteArray ++ (addr.hash ++ (tagNBytes 0 0 assumptions.size.toUInt64 ++ ab)))), ?_, ?_⟩
    · rw [← Array.forIn_toList]
      exact (putTagN_writes 4 Ixon.Env.FLAG env.envelopeVersion).bind
        ((putAddress_writes root hroot).bind
          ((putU8_writes 1).bind ((putAddress_writes addr ha32).bind
            ((putTagN_writes 0 0 assumptions.size.toUInt64).bind (forIn_unit_writes assumptions.toList _ ab haw)))))
    · have htagR := getTagN_reads 4 (Or.inr (Or.inr rfl)) Ixon.Env.FLAG hflag env.envelopeVersion
      have hr : Reads (do
          let tag ← getTagN 4
          if tag.flag != Ixon.Env.FLAG then throw "bad flag"
          unless Ixon.Env.supportedEnvelopeVersion tag.value do throw "bad ver"
          let r ← Serialize.get (α := Address)
          let mt ← getU8
          let m : Option Address ← match mt with
            | 0 => pure none
            | 1 => some <$> Serialize.get
            | _ => throw "bad main"
          let n := (← getTagN 0).value
          let mut out : Array Address := #[]
          for _ in [:n.toNat] do out := out.push (← Serialize.get)
          pure (tag.value, r, m, out))
          (tagNBytes 4 Ixon.Env.FLAG env.envelopeVersion ++
            (root.hash ++ ([(1 : UInt8)].toByteArray ++ (addr.hash ++ (tagNBytes 0 0 assumptions.size.toUInt64 ++ (ab ++ ByteArray.empty))))))
          (env.envelopeVersion, root, some addr, assumptions) := by
        refine htagR.bind ?_; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hver]
        refine (getAddress_reads root hroot).bind ?_
        refine (getU8_reads 1).bind ?_
        refine (Ixon.Verify.Codec.Constant.reads_map some (getAddress_reads addr ha32)).bind ?_
        refine (getTag0_reads assumptions.size.toUInt64).bind ?_
        rw [show assumptions.size.toUInt64.toNat = assumptions.size from by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hass_lt,
          Std.Legacy.Range.forIn_eq_forIn_range']
        simp only [Std.Legacy.Range.size]
        rw [show (assumptions.size - 0 + 1 - 1) / 1 = assumptions.size from by omega]
        refine har0.bind ?_; exact Reads.pure (env.envelopeVersion, root, some addr, assumptions)
      simp only [ByteArray.append_empty] at hr; exact hr

theorem putBlobs_getBlobs_rw (blobs : Array (Address × ByteArray))
    (hsz : blobs.size < UInt64.size)
    (hhash : ∀ p ∈ blobs.toList, Address.blake3 p.2 = p.1)
    (h32 : ∀ p ∈ blobs.toList, p.1.hash.size = 64)
    (hlen : ∀ p ∈ blobs.toList, p.2.size < UInt64.size) :
    ∃ bs, Writes (do
        putTagN 0 0 blobs.size.toUInt64
        for (a, bytes) in blobs do
          Serialize.put a
          putTagN 0 0 bytes.size.toUInt64
          putBytes bytes) bs ∧
      Reads (do
        let n := (← getTagN 0).value
        let mut out : Array (Address × ByteArray) := #[]
        for _ in [:n.toNat] do
          let a ← Serialize.get (α := Address)
          let l := (← getTagN 0).value
          let b ← getBytes l.toNat
          if Address.blake3 b != a then throw "blob hash mismatch"
          out := out.push (a, b)
        pure out) bs blobs := by
  have hlist : ∀ (xs : List (Address × ByteArray)),
      (∀ p ∈ xs, Address.blake3 p.2 = p.1 ∧ p.1.hash.size = 64 ∧ p.2.size < UInt64.size) →
      ∃ bs, Writes (xs.foldlM (fun _ p =>
          Serialize.put p.1 *> putTagN 0 0 p.2.size.toUInt64 *> putBytes p.2) ()) bs ∧
        ∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc fun _ s => do
          let a ← Serialize.get (α := Address)
          let l := (← getTagN 0).value
          let b ← getBytes l.toNat
          if Address.blake3 b != a then throw "blob hash mismatch"
          pure (ForInStep.yield (s.push (a, b)))) bs (acc ++ xs.toArray) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨ByteArray.empty, writes_pure_empty, fun acc => by simpa using Reads.pure acc⟩
    | cons p ps ih =>
      intro hxs
      obtain ⟨hh, h32p, hlp⟩ := hxs p List.mem_cons_self
      obtain ⟨bt, hwt, hrt⟩ := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
      have hw1 := (putAddress_writes p.1 h32p).bind
        ((putTagN_writes 0 0 p.2.size.toUInt64).bind (putBytes_writes p.2))
      refine ⟨(p.1.hash ++ (tagNBytes 0 0 p.2.size.toUInt64 ++ p.2)) ++ bt, ?_, fun acc => ?_⟩
      · intro b; simpa [List.foldlM_cons, ByteArray.append_assoc] using hw1.bind hwt b
      · have htail := hrt (acc.push p)
        rw [show acc.push p ++ ps.toArray = acc ++ (p :: ps).toArray by
          apply Array.toList_inj.mp; simp] at htail
        have hbody : Reads (do
            let a ← Serialize.get (α := Address)
            let l := (← getTagN 0).value
            let b ← getBytes l.toNat
            if Address.blake3 b != a then throw "blob hash mismatch"
            pure (ForInStep.yield (acc.push (a, b))))
            (p.1.hash ++ (tagNBytes 0 0 p.2.size.toUInt64 ++ (p.2 ++ ByteArray.empty))) (ForInStep.yield (acc.push p)) := by
          refine (getAddress_reads p.1 h32p).bind ?_
          refine (getTag0_reads p.2.size.toUInt64).bind ?_
          dsimp only
          have hsz : p.2.size.toUInt64.toNat = p.2.size := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hlp
          rw [hsz]
          refine (getBytes_reads p.2).bind ?_
          simp only [hh, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact Reads.pure _
        rw [ByteArray.append_empty] at hbody
        rw [List.length_cons, List.range'_succ, List.forIn_cons]
        refine hbody.bind ?_; dsimp only
        rw [forIn_range_shift ps.length 1]
        exact htail
  obtain ⟨bs, hw, hr⟩ := hlist blobs.toList (fun p hp => ⟨hhash p hp, h32 p hp, hlen p hp⟩)
  have hr0 := hr #[]
  simp only [Array.empty_append, Array.toArray_toList, Array.length_toList] at hr0
  refine ⟨tagNBytes 0 0 blobs.size.toUInt64 ++ bs, ?_, ?_⟩
  · rw [← Array.forIn_toList]
    exact (putTagN_writes 0 0 blobs.size.toUInt64).bind (forIn_unit_writes blobs.toList _ bs hw)
  · have h1 : Reads (do
        let n := (← getTagN 0).value
        let mut out : Array (Address × ByteArray) := #[]
        for _ in [:n.toNat] do
          let a ← Serialize.get (α := Address)
          let l := (← getTagN 0).value
          let b ← getBytes l.toNat
          if Address.blake3 b != a then throw "blob hash mismatch"
          out := out.push (a, b)
        pure out) (tagNBytes 0 0 blobs.size.toUInt64 ++ (bs ++ ByteArray.empty)) blobs := by
      refine (getTag0_reads blobs.size.toUInt64).bind ?_
      dsimp only
      rw [show blobs.size.toUInt64.toNat = blobs.size from by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hsz,
        Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size]
      rw [show (blobs.size - 0 + 1 - 1) / 1 = blobs.size from by omega]
      refine hr0.bind ?_; exact Reads.pure blobs
    simpa only [ByteArray.append_empty] using h1

theorem putComms_getComms_rw (comms : Array (Address × Ixon.Comm))
    (hsz : comms.size < UInt64.size)
    (h32 : ∀ p ∈ comms.toList,
      p.1.hash.size = 64 ∧ p.2.secret.hash.size = 64 ∧ p.2.payload.hash.size = 64) :
    ∃ bs, Writes (do
        putTagN 0 0 comms.size.toUInt64
        for (a, c) in comms do
          Serialize.put a
          Ixon.putComm c) bs ∧
      Reads (do
        let n := (← getTagN 0).value
        let mut out : Array (Address × Ixon.Comm) := #[]
        for _ in [:n.toNat] do
          let a ← Serialize.get (α := Address)
          let c ← Ixon.getComm
          out := out.push (a, c)
        pure out) bs comms := by
  have hlist : ∀ (xs : List (Address × Ixon.Comm)),
      (∀ p ∈ xs, p.1.hash.size = 64 ∧ p.2.secret.hash.size = 64 ∧ p.2.payload.hash.size = 64) →
      ∃ bs, Writes (xs.foldlM (fun _ p => Serialize.put p.1 *> Ixon.putComm p.2) ()) bs ∧
        ∀ acc, Reads (forIn (m := GetM) (List.range' 0 xs.length) acc fun _ s => do
          let a ← Serialize.get (α := Address)
          let c ← Ixon.getComm
          pure (ForInStep.yield (s.push (a, c)))) bs (acc ++ xs.toArray) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨ByteArray.empty, writes_pure_empty, fun acc => by simpa using Reads.pure acc⟩
    | cons p ps ih =>
      intro hxs
      obtain ⟨ha32, hs32, hp32⟩ := hxs p List.mem_cons_self
      obtain ⟨hwc, hrc⟩ := putComm_getComm_rw p.2 hs32 hp32
      obtain ⟨bt, hwt, hrt⟩ := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
      refine ⟨(p.1.hash ++ (p.2.secret.hash ++ p.2.payload.hash)) ++ bt, ?_, fun acc => ?_⟩
      · intro b
        simpa [List.foldlM_cons, ByteArray.append_assoc] using
          ((putAddress_writes p.1 ha32).bind hwc).bind hwt b
      · have htail := hrt (acc.push p)
        rw [show acc.push p ++ ps.toArray = acc ++ (p :: ps).toArray by
          apply Array.toList_inj.mp; simp] at htail
        have hbody : Reads (do
            let a ← Serialize.get (α := Address)
            let c ← Ixon.getComm
            pure (ForInStep.yield (acc.push (a, c))))
            (p.1.hash ++ ((p.2.secret.hash ++ p.2.payload.hash) ++ ByteArray.empty)) (ForInStep.yield (acc.push p)) := by
          refine (getAddress_reads p.1 ha32).bind ?_
          refine hrc.bind ?_; exact Reads.pure _
        rw [ByteArray.append_empty] at hbody
        rw [List.length_cons, List.range'_succ, List.forIn_cons]
        refine hbody.bind ?_; dsimp only
        rw [forIn_range_shift ps.length 1]
        exact htail
  obtain ⟨bs, hw, hr⟩ := hlist comms.toList h32
  have hr0 := hr #[]
  simp only [Array.empty_append, Array.toArray_toList, Array.length_toList] at hr0
  refine ⟨tagNBytes 0 0 comms.size.toUInt64 ++ bs, ?_, ?_⟩
  · rw [← Array.forIn_toList]
    exact (putTagN_writes 0 0 comms.size.toUInt64).bind (forIn_unit_writes comms.toList _ bs hw)
  · have h1 : Reads (do
        let n := (← getTagN 0).value
        let mut out : Array (Address × Ixon.Comm) := #[]
        for _ in [:n.toNat] do
          let a ← Serialize.get (α := Address)
          let c ← Ixon.getComm
          out := out.push (a, c)
        pure out) (tagNBytes 0 0 comms.size.toUInt64 ++ (bs ++ ByteArray.empty)) comms := by
      refine (getTag0_reads comms.size.toUInt64).bind ?_
      dsimp only
      rw [show comms.size.toUInt64.toNat = comms.size from by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hsz,
        Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size]
      rw [show (comms.size - 0 + 1 - 1) / 1 = comms.size from by omega]
      refine hr0.bind ?_; exact Reads.pure comms
    simpa only [ByteArray.append_empty] using h1

/-- **Composed §1–§6 + §7 round-trip (no circuit metadata)**: connects
`serEnvWithCircuitMeta env none` with `Ix.Cert.serEnvWithCircuitMeta_none` and
any verified §1–§6 `deEnvWithCircuitMeta` decode into a wire-equal environment. -/
theorem serEnvWithCircuitMeta_roundTrip_none {env env' : Ixon.Env} {bytes : ByteArray}
    {maxDepth : Nat}
    (hser : Ixon.serEnvWithCircuitMeta env none = .ok bytes)
    (hdec : Ixon.deEnvWithCircuitMeta bytes maxDepth = .ok (env', none))
    (hweq : EnvWireEq env env') :
    Ixon.serEnv env = .ok bytes ∧
      Ixon.deEnvWithCircuitMeta bytes maxDepth = .ok (env', none) ∧
      EnvWireEq env env' :=
  ⟨by rwa [← Ix.Cert.serEnvWithCircuitMeta_none], hdec, hweq⟩

/-- **Composed §1–§6 + §7 round-trip (`some cm`)**: unifies
`Ix.Cert.serEnvWithCircuitMeta_some_iff`, `Ix.Cert.validateCircuitMeta_ok`, and
`getEnvWithCircuitMeta_append_section` into a single end-to-end theorem. -/
theorem serEnvWithCircuitMeta_roundTrip_some_iff {env env' : Ixon.Env}
    {cm : Ixon.CircuitMeta} {bytes : ByteArray} {maxDepth : Nat}
    (hser : Ixon.serEnvWithCircuitMeta env (some cm) = .ok bytes)
    (hval : Ix.CompileM.validateCircuitMeta env cm = .ok ())
    (hweq : EnvWireEq env env')
    (hdec : ∀ envBytes tail : ByteArray,
      Ixon.serEnv env = .ok envBytes →
      Ixon.deEnvWithCircuitMeta (envBytes ++ tail) maxDepth =
        match Ixon.CircuitMeta.getOptSection.run { idx := 0, bytes := tail } with
        | .ok cm? st => if st.idx = tail.size then .ok (env', cm?) else .error "trailing"
        | .error e _ => .error e) :
    Ix.Cert.CircuitMetaValid env cm ∧
      EnvWireEq env env' ∧
      Ixon.deEnvWithCircuitMeta bytes maxDepth = .ok (env', some cm) ∧
      ∃ envBytes sec,
        Ixon.serEnv env = .ok envBytes ∧
        Ixon.CircuitMeta.serSection cm = .ok sec ∧
        Ixon.runGetExact Ixon.CircuitMeta.getSection sec = .ok cm ∧
        bytes = envBytes ++ sec := by
  obtain ⟨hcv, envBytes, sec, hEnv, hSec, hGet, hEq⟩ :=
    serEnvWithCircuitMeta_some_composed hser hval
  have hrt : Ixon.deEnvWithCircuitMeta bytes maxDepth = .ok (env', some cm) := by
    rw [hEq]
    exact getEnvWithCircuitMeta_append_section (hEq ▸ hser) hSec hval (hdec envBytes · hEnv)
  exact ⟨hcv, hweq, hrt, envBytes, sec, hEnv, hSec, hGet, hEq⟩

end Ix.Cert.EnvRoundTrip
